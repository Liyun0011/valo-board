"""VALO 戰術板伺服器

網頁（GitHub Pages）→ 這個伺服器（Render）→ GitHub 私人資料儲存庫。

- 用 Discord 登入，只限指定 DC 伺服器裡、有指定身分組的成員。
- 資料一律存在 GitHub 私人儲存庫；伺服器只在記憶體快取，閒置幾秒後才寫回。
- 秘密（GitHub 權杖、Discord 金鑰）全部從環境變數讀取，程式碼裡沒有任何秘密。
- 只用 Python 標準函式庫。
"""
import base64
import hashlib
import hmac
import json
import os
import re
import secrets
import signal
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

# ---------------------------------------------------------------- 設定
ENV = os.environ.get
PORT = int(ENV("PORT", "8080"))
SITE_URL = ENV("SITE_URL", "https://liyun0011.github.io/valo-board/")
PUBLIC_URL = (ENV("PUBLIC_URL") or ENV("RENDER_EXTERNAL_URL") or f"http://localhost:{PORT}").rstrip("/")
SESSION_SECRET = (ENV("SESSION_SECRET") or "").encode()
ADMIN_ID = ENV("ADMIN_DISCORD_ID", "")
GUILD_ID = ENV("DISCORD_GUILD_ID", "")
ROLE_ID = ENV("DISCORD_ROLE_ID", "")
CLIENT_ID = ENV("DISCORD_CLIENT_ID", "")
CLIENT_SECRET = ENV("DISCORD_CLIENT_SECRET", "")
BOT_TOKEN = ENV("DISCORD_BOT_TOKEN", "")
GITHUB_TOKEN = ENV("GITHUB_TOKEN", "")
DATA_REPO = ENV("DATA_REPO", "")            # 例如 Liyun0011/valo-strats-data
DATA_BRANCH = ENV("DATA_BRANCH", "main")
LOCAL_STORE = ENV("LOCAL_STORE", "")        # 測試用：改存在本機資料夾
MOCK = ENV("DISCORD_MOCK", "") == "1"       # 測試用：不連 Discord
DEV = ENV("ALLOW_DEV", "") == "1"           # 測試用：允許 localhost / file:// 呼叫

DAY = 86400
SESSION_DAYS = 90          # 登入記住多久（有在用就延長）
RECHECK_SECS = DAY         # 多久重新確認一次身分組
TRASH_DAYS = 30            # 垃圾桶保留天數
LIMIT_PERSONAL = 60        # 每人私人戰術上限
LIMIT_TEAM = 150           # 隊伍共用戰術上限
LIMIT_NEW_PER_MIN = 15     # 每人每分鐘最多新增幾套
MAX_STRAT_BYTES = 300_000  # 單套戰術大小上限
MAX_DOC_BYTES = 4_000_000  # 單一檔案大小上限
MAX_IMG_BYTES = 2_500_000  # 自訂小地圖圖片上限
LINK_TTL = 300             # 其他裝置登入：5 分鐘
UA = "DiscordBot (https://github.com/Liyun0011/valo-board, 1.0) valo-board-server"

SITE_ORIGIN = "{0.scheme}://{0.netloc}".format(urllib.parse.urlsplit(SITE_URL))


def log(*a):
    print(time.strftime("%H:%M:%S"), *a, flush=True)


def now():
    return time.time()


def b64u(b):
    return base64.urlsafe_b64encode(b).rstrip(b"=").decode()


def b64u_dec(s):
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))


def jdump(o):
    return json.dumps(o, ensure_ascii=False, separators=(",", ":"))


# ---------------------------------------------------------------- 儲存（GitHub 或本機）
class StoreError(Exception):
    pass


class Conflict(StoreError):
    pass


class GitHubStore:
    def __init__(self, repo, token, branch):
        self.repo, self.token, self.branch = repo, token, branch
        self.token_expires = None   # GitHub 回傳的權杖到期時間（字串）

    def _req(self, method, url, body=None):
        h = {"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
             "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "valo-board-server"}
        data = None
        if body is not None:
            data = json.dumps(body).encode()
            h["Content-Type"] = "application/json"
        req = urllib.request.Request(url, data=data, method=method, headers=h)
        try:
            with urllib.request.urlopen(req, timeout=20) as r:
                exp = r.headers.get("github-authentication-token-expiration")
                if exp:
                    self.token_expires = exp
                return r.status, json.loads(r.read() or b"null")
        except urllib.error.HTTPError as e:
            exp = e.headers.get("github-authentication-token-expiration") if e.headers else None
            if exp:
                self.token_expires = exp
            txt = e.read()[:300]
            return e.code, {"_error": txt.decode("utf8", "replace")}

    def _url(self, path):
        return f"https://api.github.com/repos/{self.repo}/contents/{urllib.parse.quote(path)}"

    def get(self, path):
        st, j = self._req("GET", self._url(path) + "?ref=" + urllib.parse.quote(self.branch))
        if st == 404:
            return None, None
        if st != 200:
            raise StoreError(f"GitHub 讀取失敗 {st} {j}")
        if j.get("content"):
            return base64.b64decode(j["content"]), j["sha"]
        # 超過 1MB 的檔案要改用 blob API
        st, b = self._req("GET", f"https://api.github.com/repos/{self.repo}/git/blobs/{j['sha']}")
        if st != 200:
            raise StoreError(f"GitHub 讀取失敗 {st}")
        return base64.b64decode(b["content"]), j["sha"]

    def put(self, path, data, sha, message):
        body = {"message": message, "content": base64.b64encode(data).decode(), "branch": self.branch}
        if sha:
            body["sha"] = sha
        st, j = self._req("PUT", self._url(path), body)
        if st in (409, 422):
            raise Conflict(path)
        if st not in (200, 201):
            raise StoreError(f"GitHub 寫入失敗 {st} {j}")
        return j["content"]["sha"]

    def delete(self, path, sha, message):
        st, j = self._req("DELETE", self._url(path), {"message": message, "sha": sha, "branch": self.branch})
        if st not in (200, 404):
            raise StoreError(f"GitHub 刪除失敗 {st}")


class LocalStore:
    """測試用：存在本機資料夾，行為模仿 GitHub（sha 衝突檢查）。"""
    token_expires = None

    def __init__(self, root):
        self.root = root
        os.makedirs(root, exist_ok=True)

    def _p(self, path):
        return os.path.join(self.root, path.replace("/", os.sep))

    def get(self, path):
        try:
            with open(self._p(path), "rb") as f:
                d = f.read()
            return d, hashlib.sha1(d).hexdigest()
        except FileNotFoundError:
            return None, None

    def put(self, path, data, sha, message):
        cur, csha = self.get(path)
        if csha != sha:
            raise Conflict(path)
        os.makedirs(os.path.dirname(self._p(path)), exist_ok=True)
        with open(self._p(path), "wb") as f:
            f.write(data)
        return hashlib.sha1(data).hexdigest()

    def delete(self, path, sha, message):
        try:
            os.remove(self._p(path))
        except FileNotFoundError:
            pass


STORE = LocalStore(LOCAL_STORE) if LOCAL_STORE else GitHubStore(DATA_REPO, GITHUB_TOKEN, DATA_BRANCH)


# ---------------------------------------------------------------- 合併規則（和網頁相同：updatedAt 新者勝）
def merge_maps(a, b):
    a, b = a or {}, b or {}
    out = {}
    for k in set(a) | set(b):
        x, y = a.get(k), b.get(k)
        out[k] = y if not x else x if not y else (y if (y.get("updatedAt") or 0) > (x.get("updatedAt") or 0) else x)
    return out


SETTINGS_KEYS = ("calib", "mapRot", "calloutPos", "mapImg")


def merge_doc(kind, a, b):
    if kind == "settings":
        return {"version": 1, **{k: merge_maps(a.get(k), b.get(k)) for k in SETTINGS_KEYS}}
    if kind == "members":
        return b
    return {"version": 1, "strats": merge_maps(a.get("strats"), b.get("strats"))}


def purge_trash(doc):
    """刪除超過 30 天的戰術永久清掉。"""
    cut = (now() - TRASH_DAYS * DAY) * 1000
    st = doc.get("strats") or {}
    for k in [k for k, s in st.items() if s and s.get("deleted") and (s.get("updatedAt") or 0) < cut]:
        del st[k]
    return doc


# ---------------------------------------------------------------- 文件快取
class Doc:
    def __init__(self, path, kind):
        self.path, self.kind = path, kind
        self.data, self.sha, self.version = None, None, 0
        self.loaded = False
        self.dirty_since = 0.0
        self.last_change = 0.0
        self.message = ""
        self.lock = threading.RLock()

    def load(self, seed=None):
        with self.lock:
            if self.loaded:
                return
            raw, sha = STORE.get(self.path)
            if raw is None:
                self.data = seed() if seed else empty(self.kind)
                self.sha = None
                if seed:
                    self.mark("建立 " + self.path)
            else:
                self.data, self.sha = json.loads(raw.decode("utf8")), sha
            if self.kind in ("personal", "team"):
                purge_trash(self.data)
            self.version = int(now() * 1000)
            self.loaded = True

    def mark(self, message):
        t = now()
        if not self.dirty_since:
            self.dirty_since = t
        self.last_change = t
        self.message = message
        self.version = max(self.version + 1, int(t * 1000))

    def flush(self, force=False):
        with self.lock:
            if not self.dirty_since:
                return
            t = now()
            if not force and t - self.last_change < 4 and t - self.dirty_since < 20:
                return
            body = json.dumps(self.data, ensure_ascii=False, indent=1).encode("utf8")
            for attempt in range(3):
                try:
                    self.sha = STORE.put(self.path, body, self.sha, self.message or "更新")
                    self.dirty_since = 0.0
                    log("已寫回", self.path)
                    return
                except Conflict:
                    # 有人直接改了 GitHub 上的檔案：讀回來合併再寫
                    raw, sha = STORE.get(self.path)
                    if raw is not None:
                        self.data = merge_doc(self.kind, json.loads(raw.decode("utf8")), self.data)
                    self.sha = sha
                    body = json.dumps(self.data, ensure_ascii=False, indent=1).encode("utf8")
            log("寫回失敗（衝突）", self.path)


def empty(kind):
    if kind == "settings":
        return {"version": 1, **{k: {} for k in SETTINGS_KEYS}}
    if kind == "members":
        return {"members": {}}
    return {"version": 1, "strats": {}}


DOCS = {}
DOCS_LOCK = threading.Lock()


def doc(path, kind, seed=None):
    with DOCS_LOCK:
        d = DOCS.get(path)
        if not d:
            d = DOCS[path] = Doc(path, kind)
    d.load(seed)
    return d


def legacy_seed():
    """舊版只有 strats.json（管理員自己的私人戰術＋設定），第一次啟動時拿來當種子。"""
    raw, _ = STORE.get("strats.json")
    return json.loads(raw.decode("utf8")) if raw else {}


def personal_doc(uid):
    def seed():
        if uid == ADMIN_ID:
            old = legacy_seed()
            return {"version": 1, "strats": old.get("strats") or {}}
        return empty("personal")
    return doc(f"users/{uid}.json", "personal", seed if uid == ADMIN_ID else None)


def team_doc():
    return doc("team/strats.json", "team")


def settings_doc():
    def seed():
        old = legacy_seed()
        return {"version": 1, **{k: old.get(k) or {} for k in SETTINGS_KEYS}}
    return doc("team/settings.json", "settings", seed)


def members_doc():
    return doc("server/members.json", "members")


def flusher():
    while True:
        time.sleep(1)
        for d in list(DOCS.values()):
            try:
                d.flush()
            except Exception as e:  # noqa
                log("寫回錯誤", d.path, e)


def flush_all():
    for d in list(DOCS.values()):
        try:
            d.flush(force=True)
        except Exception as e:  # noqa
            log("寫回錯誤", d.path, e)


# ---------------------------------------------------------------- 登入憑證（簽章，伺服器重啟也有效）
def sign(payload):
    body = b64u(jdump(payload).encode())
    mac = b64u(hmac.new(SESSION_SECRET, body.encode(), hashlib.sha256).digest()[:24])
    return body + "." + mac


def unsign(tok):
    try:
        body, mac = tok.split(".", 1)
        good = b64u(hmac.new(SESSION_SECRET, body.encode(), hashlib.sha256).digest()[:24])
        if not hmac.compare_digest(mac, good):
            return None
        return json.loads(b64u_dec(body))
    except Exception:  # noqa
        return None


def new_session(uid):
    m = members_doc().data["members"].get(uid, {})
    t = int(now())
    return sign({"u": uid, "g": m.get("gen", 0), "i": t, "c": t})


# ---------------------------------------------------------------- Discord
def http_json(method, url, headers=None, form=None):
    data = urllib.parse.urlencode(form).encode() if form else None
    h = {"User-Agent": UA, **(headers or {})}
    if form:
        h["Content-Type"] = "application/x-www-form-urlencoded"
    req = urllib.request.Request(url, data=data, method=method, headers=h)
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            return r.status, json.loads(r.read() or b"null")
    except urllib.error.HTTPError as e:
        try:
            return e.code, json.loads(e.read() or b"null")
        except Exception:  # noqa
            return e.code, None


MOCK_MEMBERS = {}   # 測試用：{uid: {"name":..., "role":True}}


def fetch_member(uid):
    """用機器人查這個人：在不在伺服器、有沒有身分組、伺服器暱稱和頭像。回傳 (狀態, 資料)。"""
    if MOCK:
        m = MOCK_MEMBERS.get(uid)
        if not m:
            return "notmember", None
        if not m.get("role", True):
            return "norole", None
        return "ok", {"name": m["name"], "av": f"https://cdn.discordapp.com/embed/avatars/{int(uid) % 6}.png"}
    st, j = http_json("GET", f"https://discord.com/api/v10/guilds/{GUILD_ID}/members/{uid}",
                      {"Authorization": "Bot " + BOT_TOKEN})
    if st == 404:
        return "notmember", None
    if st != 200 or not j:
        log("查詢成員失敗", st, j)
        return "error", None
    if ROLE_ID and ROLE_ID not in (j.get("roles") or []):
        return "norole", None
    u = j.get("user") or {}
    name = j.get("nick") or u.get("global_name") or u.get("username") or "隊友"
    if j.get("avatar"):
        av = f"https://cdn.discordapp.com/guilds/{GUILD_ID}/users/{uid}/avatars/{j['avatar']}.png?size=64"
    elif u.get("avatar"):
        av = f"https://cdn.discordapp.com/avatars/{uid}/{u['avatar']}.png?size=64"
    else:
        av = f"https://cdn.discordapp.com/embed/avatars/{(int(uid) >> 22) % 6}.png"
    return "ok", {"name": name, "av": av}


def remember_member(uid, info):
    md = members_doc()
    with md.lock:
        ms = md.data["members"]
        m = ms.get(uid) or {"joined": int(now()), "gen": 0}
        today = time.strftime("%Y-%m-%d")
        changed = m.get("name") != info["name"] or m.get("av") != info["av"] or m.get("lastSeen") != today
        m.update(name=info["name"], av=info["av"], lastSeen=today)
        ms[uid] = m
        if changed:
            md.mark("更新成員 " + info["name"])
        return m


# ---------------------------------------------------------------- 小工具：限制次數
class Rate:
    def __init__(self):
        self.hits = {}
        self.lock = threading.Lock()

    def ok(self, key, limit, per):
        t = now()
        with self.lock:
            arr = [x for x in self.hits.get(key, []) if t - x < per]
            if len(arr) >= limit:
                self.hits[key] = arr
                return False
            arr.append(t)
            self.hits[key] = arr
            return True


RATE = Rate()

# 其他裝置登入（像 LINE）：只放記憶體
LINKS = {}           # id -> {code, exp, status, token, uid}
LINKS_LOCK = threading.Lock()

# 誰在看／誰在編輯：只放記憶體
PRESENCE = {}        # stratId -> {uid: {"t": seen, "e": editTime}}
PRES_LOCK = threading.Lock()
ROOMS = {"1": None, "2": None, "3": None}   # 經濟板：三個房間，各放一場比賽（只放記憶體，比賽結束就丟掉）
ROOM_LOCK = threading.Lock()
ROOM_IDLE = 3 * 3600  # 3 小時沒人動就當作結束

OAUTH_STATES = {}    # state -> (return_url, exp)


class HttpError(Exception):
    def __init__(self, code, msg, extra=None):
        super().__init__(msg)
        self.code, self.msg, self.extra = code, msg, extra or {}


def strat_size(s):
    return len(jdump(s).encode("utf8"))


def strat_body(s):
    """比較內容時忽略的欄位。"""
    return jdump({k: v for k, v in (s or {}).items() if k not in ("updatedAt", "editedBy", "editedById", "createdBy")})


# ---------------------------------------------------------------- HTTP
class Handler(BaseHTTPRequestHandler):
    server_version = "valo-board/1.0"
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        if not self.path.startswith(("/api/doc/team", "/api/presence", "/health", "/api/link/poll")):
            log(self.command, self.path.split("?")[0], *args[1:2])

    # ---------- 回應
    def cors(self):
        o = self.headers.get("Origin")
        if o and (o == SITE_ORIGIN or (DEV and (o == "null" or o.startswith("http://localhost") or o.startswith("http://127.0.0.1")))):
            self.send_header("Access-Control-Allow-Origin", o)
            self.send_header("Vary", "Origin")
            self.send_header("Access-Control-Allow-Headers", "Authorization, Content-Type")
            self.send_header("Access-Control-Allow-Methods", "GET, POST, PUT, OPTIONS")
            self.send_header("Access-Control-Expose-Headers", "X-Session")
            self.send_header("Access-Control-Max-Age", "600")

    def send_json(self, code, obj, session=None):
        b = jdump(obj).encode("utf8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(b)))
        self.send_header("Cache-Control", "no-store")
        if session:
            self.send_header("X-Session", session)
        self.cors()
        self.end_headers()
        self.wfile.write(b)

    def redirect(self, url):
        self.send_response(302)
        self.send_header("Location", url)
        self.send_header("Content-Length", "0")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()

    def body_json(self):
        n = int(self.headers.get("Content-Length") or 0)
        if n > MAX_DOC_BYTES + 100_000:
            raise HttpError(413, "資料太大")
        raw = self.rfile.read(n) if n else b""
        try:
            return json.loads(raw or b"{}")
        except Exception:  # noqa
            raise HttpError(400, "資料格式不正確")

    def do_OPTIONS(self):
        self.send_response(204)
        self.send_header("Content-Length", "0")
        self.cors()
        self.end_headers()

    def do_GET(self):
        self.route("GET")

    def do_HEAD(self):   # Render 的健康檢查會用 HEAD
        self.send_response(200)
        self.send_header("Content-Length", "0")
        self.end_headers()

    def do_POST(self):
        self.route("POST")

    def do_PUT(self):
        self.route("PUT")

    # ---------- 登入驗證
    def auth(self):
        """驗證登入憑證；需要時重新確認身分組並發新憑證。回傳 (uid, member, 新憑證或 None)。"""
        h = self.headers.get("Authorization") or ""
        p = unsign(h[7:]) if h.startswith("Bearer ") else None
        if not p:
            raise HttpError(401, "請先登入", {"login": True})
        uid, t = p["u"], int(now())
        if t - p["i"] > SESSION_DAYS * DAY:
            raise HttpError(401, "登入已過期，請重新登入", {"login": True})
        md = members_doc()
        m = md.data["members"].get(uid)
        if not m or m.get("kicked") or m.get("gen", 0) != p.get("g", 0):
            raise HttpError(401, "你已經被移出，請找管理員", {"login": True, "kicked": True})
        renew = None
        if t - p["c"] > RECHECK_SECS:
            st, info = fetch_member(uid)
            if st == "ok":
                m = remember_member(uid, info)
                p["c"] = t
                renew = True
            elif st == "error":
                pass   # Discord 暫時有問題，不要因此把人登出
            else:
                raise HttpError(401, "你已經不在隊伍身分組裡了" if st == "norole" else "你已經不在 DC 伺服器裡了",
                                {"login": True, "kicked": True})
        if t - p["i"] > DAY:      # 有在用就延長
            p["i"] = t
            renew = True
        return uid, m, (sign(p) if renew else None)

    def is_admin(self, uid):
        return bool(ADMIN_ID) and uid == ADMIN_ID

    # ---------- 路由
    def route(self, method):
        u = urllib.parse.urlsplit(self.path)
        path, q = u.path, dict(urllib.parse.parse_qsl(u.query))
        session = None
        try:
            if path == "/health" or path == "/":
                return self.send_json(200, {"ok": True, "name": "valo-board-server"})
            if path == "/auth/login":
                return self.auth_login(q)
            if path == "/auth/callback":
                return self.auth_callback(q)
            if path == "/auth/mock" and MOCK:
                return self.auth_mock(q)
            if path == "/api/link/start" and method == "POST":
                return self.link_start()
            if path == "/api/link/poll":
                return self.link_poll(q)
            if path == "/api/link/claim" and method == "POST":
                return self.link_claim(self.body_json())

            uid, me, session = self.auth()
            admin = self.is_admin(uid)
            if path == "/api/me":
                exp = STORE.token_expires if admin else None
                return self.send_json(200, {"id": uid, "name": me["name"], "av": me["av"], "admin": admin,
                                            "tokenExpires": exp}, session)
            m = re.fullmatch(r"/api/doc/(personal|team|settings)", path)
            if m:
                kind = m.group(1)
                d = personal_doc(uid) if kind == "personal" else team_doc() if kind == "team" else settings_doc()
                if method == "GET":
                    with d.lock:
                        if q.get("v") and q["v"] == str(d.version):
                            return self.send_json(200, {"same": True, "version": d.version}, session)
                        return self.send_json(200, {"version": d.version, "data": d.data}, session)
                if method == "PUT":
                    return self.send_json(200, self.put_doc(kind, d, uid, me, admin, self.body_json()), session)
            m = re.fullmatch(r"/api/maps/([A-Za-z0-9_\-]+\.(?:webp|jpg|png))", path)
            if m:
                return self.map_image(m.group(1), method, admin, session)
            if path == "/api/members":
                ms = members_doc().data["members"]
                return self.send_json(200, {"members": {k: {"name": v.get("name"), "av": v.get("av")}
                                                         for k, v in ms.items() if not v.get("kicked")}}, session)
            if path == "/api/presence" and method == "POST":
                return self.send_json(200, self.presence(uid, self.body_json()), session)
            if path == "/api/rooms":
                return self.send_json(200, self.rooms_summary(), session)
            m = re.fullmatch(r"/api/room(?:/(start|me|shared|leave))?", path)
            if m:
                return self.send_json(200, self.room(m.group(1), method, uid, me, q,
                                                     self.body_json() if method == "POST" else {}), session)
            if path == "/api/link/info":
                return self.send_json(200, self.link_info(q), session)
            if path == "/api/link/offer" and method == "POST":
                return self.send_json(200, self.link_offer(uid), session)
            if path == "/api/link/offerstatus":
                return self.send_json(200, self.link_offerstatus(uid, q), session)
            if path == "/api/link/approve" and method == "POST":
                return self.send_json(200, self.link_approve(uid, self.body_json()), session)
            if path.startswith("/api/admin/"):
                if not admin:
                    raise HttpError(403, "只有管理員可以這樣做")
                return self.send_json(200, self.admin_action(path[11:], method, self.body_json() if method == "POST" else {}), session)
            raise HttpError(404, "找不到")
        except HttpError as e:
            self.send_json(e.code, {"error": e.msg, **e.extra}, session)
        except StoreError as e:
            log("儲存錯誤", e)
            self.send_json(502, {"error": "伺服器連不到資料儲存庫，請稍後再試"}, session)
        except Exception as e:  # noqa
            log("錯誤", repr(e))
            import traceback
            traceback.print_exc()
            self.send_json(500, {"error": "伺服器發生錯誤"}, session)

    # ---------- Discord 登入
    def safe_return(self, r):
        if r and (r.startswith(SITE_URL) or (DEV and (r.startswith("http://localhost") or r.startswith("http://127.0.0.1") or r.startswith("file://")))):
            return r.split("#")[0]
        return SITE_URL

    def auth_login(self, q):
        ret = self.safe_return(q.get("return"))
        if MOCK:
            raise HttpError(400, "測試模式請用 /auth/mock")
        state = secrets.token_urlsafe(18)
        OAUTH_STATES[state] = (ret, now() + 600)
        for k in [k for k, v in OAUTH_STATES.items() if v[1] < now()]:
            OAUTH_STATES.pop(k, None)
        params = {"client_id": CLIENT_ID, "response_type": "code", "redirect_uri": PUBLIC_URL + "/auth/callback",
                  "scope": "identify", "state": state, "prompt": "none"}
        self.redirect("https://discord.com/oauth2/authorize?" + urllib.parse.urlencode(params))

    def finish_login(self, ret, uid):
        st, info = fetch_member(uid)
        if st != "ok":
            return self.redirect(ret + "#loginerr=" + st)
        md = members_doc()
        m = md.data["members"].get(uid)
        if m and m.get("kicked"):
            return self.redirect(ret + "#loginerr=kicked")
        remember_member(uid, info)
        self.redirect(ret + "#login=" + new_session(uid))

    def auth_callback(self, q):
        st_ = OAUTH_STATES.pop(q.get("state", ""), None)
        if not st_ or st_[1] < now():
            return self.redirect(SITE_URL + "#loginerr=expired")
        ret = st_[0]
        if q.get("error") or not q.get("code"):
            return self.redirect(ret + "#loginerr=cancel")
        st, tok = http_json("POST", "https://discord.com/api/v10/oauth2/token", form={
            "client_id": CLIENT_ID, "client_secret": CLIENT_SECRET, "grant_type": "authorization_code",
            "code": q["code"], "redirect_uri": PUBLIC_URL + "/auth/callback"})
        if st != 200 or not tok or not tok.get("access_token"):
            log("Discord 換取權杖失敗", st, tok)
            return self.redirect(ret + "#loginerr=discord")
        st, me = http_json("GET", "https://discord.com/api/v10/users/@me", {"Authorization": "Bearer " + tok["access_token"]})
        if st != 200 or not me or not me.get("id"):
            return self.redirect(ret + "#loginerr=discord")
        self.finish_login(ret, me["id"])

    def auth_mock(self, q):
        uid = q.get("uid", "")
        if not re.fullmatch(r"\d{5,20}", uid):
            raise HttpError(400, "uid")
        self.finish_login(self.safe_return(q.get("return")), uid)

    # ---------- 文件寫入（含防亂規則）
    def put_doc(self, kind, d, uid, me, admin, body):
        if kind == "settings" and not admin:
            raise HttpError(403, "只有管理員可以改全隊設定")
        data = body.get("data")
        if not isinstance(data, dict):
            raise HttpError(400, "資料格式不正確")
        if len(jdump(data).encode("utf8")) > MAX_DOC_BYTES:
            raise HttpError(413, "資料太大")
        with d.lock:
            if str(body.get("base")) != str(d.version):
                return {"conflict": True, "version": d.version, "data": d.data}
            if kind == "settings":
                new = {"version": 1, **{k: data.get(k) if isinstance(data.get(k), dict) else {} for k in SETTINGS_KEYS}}
                d.data = new
                d.mark("更新全隊設定（" + me["name"] + "）")
                return {"version": d.version, "data": d.data}

            old = d.data.get("strats") or {}
            new = data.get("strats")
            if not isinstance(new, dict):
                raise HttpError(400, "資料格式不正確")
            new = {k: v for k, v in new.items() if isinstance(v, dict)}
            t_ms = int(now() * 1000)
            created = [k for k, v in new.items() if k not in old and not v.get("deleted")]
            for k, s in new.items():
                if strat_size(s) > MAX_STRAT_BYTES:
                    raise HttpError(413, f"「{s.get('name', '')}」太大了，請刪掉一些物件")
            live = sum(1 for v in new.values() if not v.get("deleted"))
            live_old = sum(1 for v in old.values() if not v.get("deleted"))
            limit = LIMIT_TEAM if kind == "team" else LIMIT_PERSONAL
            if live > limit and live > live_old:
                raise HttpError(409, f"{'隊伍共用' if kind == 'team' else '私人'}戰術最多 {limit} 套，請先刪掉一些舊的",
                                {"limit": True})
            if created and not RATE.ok("new:" + uid, LIMIT_NEW_PER_MIN, 60):
                raise HttpError(429, "新增得太快了，請等一分鐘", {"rate": True})
            if created:
                for _ in created[1:]:
                    RATE.ok("new:" + uid, LIMIT_NEW_PER_MIN, 60)
            if kind == "team":
                for k, s in new.items():
                    o = old.get(k)
                    if not o:
                        s.setdefault("createdBy", uid)
                        if not s.get("deleted"):
                            s["editedBy"], s["editedById"] = me["name"], uid
                        continue
                    # 隊伍戰術：只有建立的人或管理員可以刪除（舊資料沒有建立者，任何人都可以）
                    if s.get("deleted") and not o.get("deleted") and o.get("createdBy") and o["createdBy"] != uid and not admin:
                        new[k] = dict(o, updatedAt=t_ms)   # 拒絕刪除；時間更新，讓對方的網頁採用這個版本
                        continue
                    if strat_body(s) != strat_body(o):
                        s["editedBy"], s["editedById"] = me["name"], uid
                        if o.get("createdBy"):
                            s["createdBy"] = o["createdBy"]
            d.data = purge_trash({"version": 1, "strats": new})
            changed = jdump(d.data.get("strats")) != jdump(old)
            if changed:
                d.mark(("更新隊伍戰術" if kind == "team" else "更新私人戰術") + "（" + me["name"] + "）")
            return {"version": d.version, "data": d.data}

    # ---------- 自訂小地圖（全隊共用，只有管理員能上傳）
    MAP_CACHE = {}

    def map_image(self, name, method, admin, session):
        path = "maps/" + name
        if method == "GET":
            c = Handler.MAP_CACHE.get(path)
            if c is None:
                raw, sha = STORE.get(path)
                if raw is None:
                    raise HttpError(404, "找不到圖片")
                c = Handler.MAP_CACHE[path] = (raw, sha)
            return self.send_json(200, {"content": base64.b64encode(c[0]).decode()}, session)
        if method == "PUT":
            if not admin:
                raise HttpError(403, "只有管理員可以上傳地圖")
            b = self.body_json()
            try:
                raw = base64.b64decode(b.get("content") or "")
            except Exception:  # noqa
                raise HttpError(400, "圖片格式不正確")
            if not raw or len(raw) > MAX_IMG_BYTES:
                raise HttpError(413, "圖片太大")
            _, sha = STORE.get(path)
            sha = STORE.put(path, raw, sha, "上傳自訂小地圖")
            Handler.MAP_CACHE[path] = (raw, sha)
            return self.send_json(200, {"ok": True}, session)
        raise HttpError(405, "不支援")

    # ---------- 誰在看／誰在編輯
    def presence(self, uid, b):
        sid = str(b.get("strat") or "")[:40]
        t = now()
        with PRES_LOCK:
            for k in list(PRESENCE):
                PRESENCE[k] = {u: v for u, v in PRESENCE[k].items() if t - v["t"] < 75}
                if not PRESENCE[k]:
                    del PRESENCE[k]
            for k, v in PRESENCE.items():      # 一個人同時只在一套
                if k != sid:
                    v.pop(uid, None)
            if sid and not b.get("leave"):
                e = PRESENCE.setdefault(sid, {}).setdefault(uid, {"t": t, "e": 0})
                e["t"] = t
                if b.get("editing"):
                    e["e"] = t
            elif sid:
                PRESENCE.get(sid, {}).pop(uid, None)
            ms = members_doc().data["members"]
            lst = [{"id": u, "name": ms.get(u, {}).get("name", "隊友"), "av": ms.get(u, {}).get("av"),
                    "editing": t - v["e"] < 30}
                   for u, v in PRESENCE.get(sid, {}).items() if u != uid and t - v["t"] < 60]
        return {"list": lst}

    # ---------- 經濟板：比賽房間
    def room_clean(self, t):
        for n, r in ROOMS.items():
            if r and (t - r["t"] > ROOM_IDLE or not r["members"]):
                ROOMS[n] = None
                continue
            for u in list(r["members"]) if r else []:          # 關掉網頁很久的人移出
                if t - r["members"][u]["t"] > 600:
                    del r["members"][u]
                    r["v"] += 1

    def rooms_summary(self):
        with ROOM_LOCK:
            self.room_clean(now())
            return {"rooms": {n: ({"members": [{"id": u, "name": m["name"], "av": m.get("av")} for u, m in r["members"].items()],
                                   "round": len(r["ev"]) + 1} if r else None) for n, r in ROOMS.items()}}

    def room(self, act, method, uid, me, q, b):
        t = now()
        rn = str(b.get("room") or q.get("room") or "1")
        if rn not in ROOMS:
            raise HttpError(400, "沒有這個房間")
        with ROOM_LOCK:
            self.room_clean(t)
            r = ROOMS[rn]
            if act is None:
                if r and q.get("v") == str(r["v"]) and q.get("id") == r["id"]:
                    return {"same": True}
                return {"room": r}
            if method != "POST":
                raise HttpError(405, "要用 POST")

            def member():
                e = r["members"].get(uid)
                if not e:
                    e = r["members"][uid] = {"agent": None, "round": 1, "start": 800, "left": 800, "p": None, "a": None}
                e.update({"name": me.get("name") or "隊友", "av": me.get("av"), "t": t})
                return e
            if act == "start":
                if b.get("new") or not r:
                    old = str(b.get("id") or "")[:20]
                    restore = (not b.get("new")) and old and isinstance(b.get("ev"), dict)   # 伺服器重開過：用手機上那份接回來
                    ev = b["ev"] if restore else {}
                    r = ROOMS[rn] = {"id": old if restore else secrets.token_hex(4), "v": 1, "by": uid, "startedAt": t, "t": t,
                                "side0": b.get("side0") if restore and b.get("side0") in ("atk", "def") else None,
                                "ev": {str(int(k)): {"win": bool(v.get("win")), "plant": bool(v.get("plant")), "by": uid}
                                       for k, v in list(ev.items())[:60] if str(k).isdigit() and isinstance(v, dict)},
                                "members": {}}
                for n2, r2 in ROOMS.items():          # 一個人同時只在一個房間
                    if n2 != rn and r2 and r2["members"].pop(uid, None) is not None:
                        r2["v"] += 1
                member()
                r["t"] = t
                r["v"] += 1
                return {"room": r}
            if not r or str(b.get("id") or "") != r["id"]:
                return {"room": r, "gone": True}
            if act == "leave":
                if r["members"].pop(uid, None) is not None:
                    r["v"] += 1
                if not r["members"]:
                    ROOMS[rn] = None
                    return {"room": None}
                return {"room": r}
            e = member()
            r["t"] = t
            if act == "me":
                for k in ("agent", "p", "a", "ph"):
                    if k in b:
                        e[k] = str(b[k])[:40] if b[k] else None
                for k in ("round", "start", "left"):
                    if k in b:
                        try:
                            e[k] = max(-9000, min(9000, int(b[k])))
                        except (TypeError, ValueError):
                            pass
                r["v"] += 1
            elif act == "shared":
                if b.get("side0") in ("atk", "def"):
                    r["side0"] = b["side0"]
                if "round" in b:
                    k = str(int(b["round"]))
                    if b.get("clear"):
                        r["ev"].pop(k, None)
                    elif 1 <= int(k) <= 60:
                        old = r["ev"].get(k) or {}
                        r["ev"][k] = {"win": bool(b.get("win", old.get("win"))),
                                      "plant": bool(b.get("plant", old.get("plant"))), "by": uid}
                r["v"] += 1
            return {"room": r}

    # ---------- 其他裝置登入
    def new_code(self):
        used = {v["code"] for v in LINKS.values()}
        code = None
        while not code or code in used:
            code = f"{secrets.randbelow(1_000_000):06d}"
        return code

    def link_offer(self, uid):
        """已登入的裝置顯示 QR／數字，給新裝置掃或輸入（5 分鐘、只能用一次）。"""
        if not RATE.ok("offer:" + uid, 10, 60):
            raise HttpError(429, "太頻繁了，請等一下")
        with LINKS_LOCK:
            t = now()
            for k in [k for k, v in LINKS.items() if v["exp"] < t - 60]:
                del LINKS[k]
            lid = secrets.token_urlsafe(18)
            LINKS[lid] = {"code": self.new_code(), "exp": t + LINK_TTL, "status": "offer", "uid": uid}
            return {"id": lid, "code": LINKS[lid]["code"], "expires": LINK_TTL}

    def link_offerstatus(self, uid, q):
        with LINKS_LOCK:
            v = LINKS.get(q.get("id", ""))
            if not v or v.get("uid") != uid:
                return {"status": "expired"}
            if v["status"] == "claimed":
                return {"status": "claimed"}
            return {"status": "offer" if v["exp"] > now() else "expired"}

    def link_claim(self, b):
        ip = self.headers.get("X-Forwarded-For", self.client_address[0]).split(",")[0].strip()
        if not RATE.ok("claim:" + ip, 8, 60):
            raise HttpError(429, "試太多次了，請等一分鐘")
        t = now()
        with LINKS_LOCK:
            hit = None
            if b.get("id"):
                v = LINKS.get(str(b["id"]))
                if v and v["status"] == "offer" and v["exp"] > t:
                    hit = v
            else:
                code = re.sub(r"\D", "", str(b.get("code") or ""))
                for v in LINKS.values():
                    if v["status"] == "offer" and v["code"] == code and v["exp"] > t:
                        hit = v
                        break
            if not hit:
                raise HttpError(404, "這組 QR code／數字已經過期或用過了，請在已登入的裝置重新產生")
            hit["status"] = "claimed"
            uid = hit["uid"]
        ms = members_doc().data["members"].get(uid)
        if not ms or ms.get("kicked"):
            raise HttpError(401, "這個帳號不能登入")
        return self.send_json(200, {"token": new_session(uid)})

    def link_start(self):
        ip = self.headers.get("X-Forwarded-For", self.client_address[0]).split(",")[0].strip()
        if not RATE.ok("link:" + ip, 10, 60):
            raise HttpError(429, "太頻繁了，請等一下")
        with LINKS_LOCK:
            t = now()
            for k in [k for k, v in LINKS.items() if v["exp"] < t - 60]:
                del LINKS[k]
            code = self.new_code()
            lid = secrets.token_urlsafe(18)
            LINKS[lid] = {"code": code, "exp": t + LINK_TTL, "status": "pending"}
        return self.send_json(200, {"id": lid, "code": code, "expires": LINK_TTL})

    def link_poll(self, q):
        with LINKS_LOCK:
            v = LINKS.get(q.get("id", ""))
            if not v or (v["exp"] < now() and v["status"] == "pending"):
                return self.send_json(200, {"status": "expired"})
            if v["status"] == "ok":
                LINKS.pop(q["id"], None)        # 只能拿一次
                return self.send_json(200, {"status": "ok", "token": v["token"]})
            return self.send_json(200, {"status": v["status"]})

    def find_link(self, b):
        t = now()
        with LINKS_LOCK:
            if b.get("id"):
                v = LINKS.get(b["id"])
                return (b["id"], v) if v and v["exp"] > t and v["status"] == "pending" else (None, None)
            code = re.sub(r"\D", "", str(b.get("code") or ""))
            for k, v in LINKS.items():
                if v["code"] == code and v["exp"] > t and v["status"] == "pending":
                    return k, v
        return None, None

    def link_info(self, q):
        _, v = self.find_link(q)
        return {"ok": bool(v)}

    def link_approve(self, uid, b):
        if not b.get("id") and not RATE.ok("code:" + uid, 6, 60):
            raise HttpError(429, "試太多次了，請等一分鐘")
        k, v = self.find_link(b)
        if not v:
            raise HttpError(404, "找不到這組登入碼，可能已經過期了")
        with LINKS_LOCK:
            v["status"], v["token"], v["uid"] = "ok", new_session(uid), uid
        return {"ok": True}

    # ---------- 管理員
    def admin_action(self, act, method, b):
        md = members_doc()
        ms = md.data["members"]
        if act == "status":
            return {"members": ms, "tokenExpires": STORE.token_expires, "adminId": ADMIN_ID,
                    "limits": {"personal": LIMIT_PERSONAL, "team": LIMIT_TEAM}}
        uid = str(b.get("id") or "")
        if uid not in ms:
            raise HttpError(404, "找不到這個人")
        if uid == ADMIN_ID:
            raise HttpError(400, "不能對管理員自己這樣做")
        with md.lock:
            if act == "kick":
                ms[uid]["kicked"] = True
                ms[uid]["gen"] = ms[uid].get("gen", 0) + 1
                md.mark("踢出 " + ms[uid].get("name", uid))
            elif act == "unkick":
                ms[uid]["kicked"] = False
                md.mark("解除踢出 " + ms[uid].get("name", uid))
            elif act == "delete-data":
                path = f"users/{uid}.json"
                raw, sha = STORE.get(path)
                if raw is not None:
                    STORE.delete(path, sha, "刪除 " + ms[uid].get("name", uid) + " 的私人戰術")
                with DOCS_LOCK:
                    DOCS.pop(path, None)
                ms[uid]["dataDeleted"] = int(now())
                md.mark("刪除資料 " + ms[uid].get("name", uid))
            else:
                raise HttpError(404, "找不到")
        return {"ok": True, "members": ms}


def main():
    missing = [k for k in ("SESSION_SECRET",) if not ENV(k)]
    if not LOCAL_STORE:
        missing += [k for k in ("GITHUB_TOKEN", "DATA_REPO") if not ENV(k)]
    if not MOCK:
        missing += [k for k in ("DISCORD_CLIENT_ID", "DISCORD_CLIENT_SECRET", "DISCORD_BOT_TOKEN",
                                "DISCORD_GUILD_ID", "DISCORD_ROLE_ID", "ADMIN_DISCORD_ID") if not ENV(k)]
    if missing:
        log("⚠ 缺少環境變數：", ", ".join(missing))
    if MOCK and ENV("MOCK_MEMBERS"):
        MOCK_MEMBERS.update(json.loads(ENV("MOCK_MEMBERS")))
    threading.Thread(target=flusher, daemon=True).start()

    def stop(*_):
        log("收到關機訊號，寫回資料…")
        flush_all()
        sys.exit(0)

    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    srv = ThreadingHTTPServer(("0.0.0.0", PORT), Handler)
    srv.daemon_threads = True
    log(f"VALO 戰術板伺服器啟動：port {PORT}，網站 {SITE_URL}，公開網址 {PUBLIC_URL}")
    srv.serve_forever()


if __name__ == "__main__":
    main()
