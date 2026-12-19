# -*- coding: utf-8 -*-
"""SEEP - 4 player WiFi game.  Pydroid 3 (Android) ya PC par Run karein."""
import base64, copy, itertools, json, os, random, re, secrets, socket, subprocess, threading, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs

PORT = int(os.environ.get("PORT", 8080))   # Render khud PORT deta hai, phone par 8080
HERE = os.path.dirname(os.path.abspath(__file__))
CARD_DIR = os.path.join(HERE, "seep_cards")
VOICE_FILE = os.path.join(HERE, "seep_voice.dat")
WINIMG_FILE = os.path.join(HERE, "seep_winimg.dat")     # baazi jeetne par dikhne wali image
SETTINGS_FILE = os.path.join(HERE, "seep_settings.json")   # paigham + awaaz ki qism
SAVE_FILE = os.path.join(HERE, "seep_save.json")           # chalti game (resume ke liye)
CODE_VERSION = 15         # rules badlein to ye number barha dein: purani save ki hui game khud ignore ho jati hai
SUITS = "SHDC"                       # Hukam, Paan, Eent, Chiri
RANKS = ["A", "2", "3", "4", "5", "6", "7", "8", "9", "10", "J", "Q", "K"]
DECK = [r + s for s in SUITS for r in RANKS]

# ---------------- RULES (yahan badal sakte hain) ----------------
WIN_LEAD = 50            # itni lead (farq) par team jeet jati hai
SPADE_POINTS = {"A": 1, "2": 5, "9": 9, "10": 12}   # Hukam ke 27 points (A=1, 2=5, 9=9, 10=12), baqi Hukam beqaar
SPADE_OTHER = 0
OTHER_ACE_POINTS = 1     # teeno ikke (Paan, Eent, Chiri) 1-1 = 3; Hukam ka ikka bhi 1 = kul 4 ikke; round ke kul 30
MAX_VOICE = 3_000_000    # awaaz file ki hadd (bytes)
MIN_HOUSE, MAX_HOUSE = 9, 13
BOT_DELAY = 10.0         # bot itne second soch kar chaal chalta hai
PRO_THINK = 7.0          # Pro bot zyada se zyada itne second sochta hai
SOUNDS = ("move", "point", "late")   # chaal, point/seep, der (har 25 sec)
SHOW_CARDS = ("9S", "10S")   # Hukam 9, 10: apne number ka ghar bana kar "dikhaye" jate hain
SUIT_NAME = {"S": "Hukam", "H": "Paan", "D": "Eent", "C": "Chiri"}
THROW_POINT_PENALTY = 70     # point wala patta bila majboori phenkne ki saza (bot)
BOT_DEADLINE = 0.0           # Pro bot ke sochne ki aakhri waqt (andruni)

def cname(c):
    """Patte ka naam, jaise '7 Paan'."""
    return "%s %s" % (c[:-1], SUIT_NAME[c[-1]])

def value(c):
    return RANKS.index(c[:-1]) + 1

def points(c):
    if c[-1] == "S":                 # Hukam
        return SPADE_POINTS.get(c[:-1], SPADE_OTHER)
    if c[:-1] == "A":
        return OTHER_ACE_POINTS      # baqi teen ikke
    return 0                         # baqi sab patte beqaar

def partition(nums, target):
    """Kya nums ko aise groups mein baant sakte hain jin ka jor target ho?"""
    if not nums or sum(nums) % target or max(nums) > target:
        return False
    nums = sorted(nums, reverse=True)
    groups = [0] * (sum(nums) // target)

    def place(i):
        if i == len(nums):
            return True
        tried = set()
        for g in range(len(groups)):
            if groups[g] + nums[i] <= target and groups[g] not in tried:
                tried.add(groups[g])
                groups[g] += nums[i]
                ok = place(i + 1)
                groups[g] -= nums[i]
                if ok:
                    return True
        return False
    return place(0)

def has_subset(nums, target):
    sums = {0}
    for n in nums:
        sums |= {s + n for s in sums if s + n <= target}
    return target in sums

def find_subset(nums, target):
    """nums mein se kuch patton ke index jin ka jor target ho, warna None."""
    def go(i, left):
        if left == 0:
            return []
        if i == len(nums) or left < 0:
            return None
        r = go(i + 1, left - nums[i])
        if r is not None:
            return [i] + r
        return go(i + 1, left)
    if target <= 0:
        return None
    return go(0, target)

def capture_ok(items, v):
    """Kya ye floor items patta v se uth sakte hain? Ghar sirf apne number ke patte se uthta hai
    (ghar ko doosre patte ke sath jor kar nahi uthaya ja sakta); khule patte jor se uth sakte hain."""
    if not items:
        return False
    if any(f["house"] and f["value"] != v for f in items):
        return False
    loose = [f["value"] for f in items if not f["house"]]
    return not loose or partition(loose, v)

def can_take(items, v):
    """Kya in floor items mein se kuch patta v se uthaya ja sakta hai?"""
    if any(f["house"] and f["value"] == v for f in items):
        return True
    return has_subset([f["value"] for f in items if not f["house"]], v)

class RuleError(Exception):
    pass

class Timeout(Exception):
    pass

def load_settings():
    try:
        with open(SETTINGS_FILE, encoding="utf-8") as f:
            return dict(json.load(f))
    except Exception:
        return {}

def save_settings(d):
    try:
        with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
            json.dump(d, f, ensure_ascii=False)
    except OSError:
        pass

class Game:
    def __init__(self):
        self.players = []            # {name, token}
        self.phase = "lobby"         # lobby, toss, play, over
        self.toss = []
        self.dealer = 0              # patte bantne wala
        self.starter = 0             # pehli chaal chalne wala
        self.total = [0, 0]
        self.games = 0               # kitni baazi khatam hui
        self.version = 0
        self.log = []
        self.ev = dict(n=0, type="move")      # aakhri chaal (sound ke liye)
        self.message = load_settings().get("message", "")
        self.alert = dict(n=0, seat=-1, text="")      # aakhri ghalat chaal (sab ko dikhane ke liye)
        self.clear_round()

    def to_dict(self):
        return {k: v for k, v in self.__dict__.items() if k != "message"}

    def load(self, d):
        self.__dict__.update({k: v for k, v in d.items() if k != "message"})

    def clear_round(self):
        self.hands = [[], [], [], []]
        self.floor = []              # {id, cards, value, house, pakka, owners}
        self.captured = [[], []]
        self.seeps = [0, 0]
        self.seep_pts = [0, 0]
        self.holder = {}             # Hukam 9, 10 kis ko mile
        self.shown = []              # kaun se dikhaye ja chuke
        self.turn = 0
        self.last_capture = None
        self.result = None
        self.next_id = 1

    def say(self, text):
        self.log = (self.log + [text])[-6:]

    def item(self, cards, val, house=False, pakka=False, owners=()):
        # point wale patte list ke aakhir mein: screen par sab se upar nazar ayenge
        cards = sorted(cards, key=points)
        it = dict(id=self.next_id, cards=list(cards), value=val, house=house,
                  pakka=pakka, owners=list(owners))
        self.next_id += 1
        return it

    # ---- lobby / toss / deal ----
    def join(self, name):
        name = name.strip()[:14]
        if not name:
            raise RuleError("Naam likhein")
        bot = next((i for i, p in enumerate(self.players) if p.get("bot")), None)
        if len(self.players) >= 4 and (bot is None or self.phase != "lobby"):
            raise RuleError("4 players poore ho chuke hain")
        if any(p["name"].lower() == name.lower() for p in self.players):
            raise RuleError("Yeh naam pehle se hai")
        token = secrets.token_hex(12)
        if len(self.players) >= 4:
            self.players[bot] = dict(name=name, token=token)
        else:
            self.players.append(dict(name=name, token=token))
        self.say(name + " aa gaya")
        return token

    # ---- bots ----
    def add_bot(self, pro=False, custom=""):
        """pro=True: Pro bot jo sab players ke patte dekh kar khelta hai. Warna simple bot (sirf apne patte)."""
        if self.phase != "lobby" or len(self.players) >= 4:
            raise RuleError("Ab bot add nahi ho sakta")
        used = {p["name"].lower() for p in self.players}
        base = "Pro Bot" if pro else "Bot"
        custom = str(custom).strip()[:14]
        if custom:
            if custom.lower() in used:
                raise RuleError("Yeh naam pehle se hai")
            name = custom
        else:
            name = next("%s %d" % (base, n) for n in range(1, 9) if ("%s %d" % (base, n)).lower() not in used)
        self.players.append(dict(name=name, token=secrets.token_hex(12), bot=True, pro=bool(pro)))
        self.say(name + " aa gaya")

    def set_bot(self, i, on, pro=False):
        """Lobby mein bot hatayein; game ke dauran kisi ki jagah bot bithayein ya hatayein."""
        if not 0 < i < len(self.players):
            raise RuleError("Ghalat player")
        if self.phase == "lobby":
            if on or not self.players[i].get("bot"):
                raise RuleError("Ghalat request")
            del self.players[i]
        else:
            self.players[i]["bot"] = bool(on)
            self.players[i]["pro"] = bool(on and pro)
            self.say(self.players[i]["name"] + ((" ki jagah ab %sbot khelega" % ("pro " if pro else "")) if on else " wapas aa gaya"))

    def trial(self):
        """Chaal aazmane ke liye halki copy; asal game nahi badalti."""
        g = copy.copy(self)
        g.hands, g.shown = list(self.hands), list(self.shown)
        g.captured = [list(x) for x in self.captured]
        g.seeps, g.seep_pts = list(self.seeps), list(self.seep_pts)
        return g

    def legal_moves(self, seat):
        ids = [f["id"] for f in self.floor]
        val = {f["id"]: f["value"] for f in self.floor}
        byid = {f["id"]: f for f in self.floor}
        subsets = [list(c) for n in range(len(ids) + 1) for c in itertools.combinations(ids, n)]
        for card in self.hands[seat]:
            v = value(card)
            options = [("throw", [], 0)]
            for sub in subsets:
                nums = [val[i] for i in sub]
                if sub and capture_ok([byid[i] for i in sub], v):
                    options.append(("capture", sub, 0))
                options += [("house", sub, H) for H in range(MIN_HOUSE, MAX_HOUSE + 1) if partition([v] + nums, H)]
            for kind, sub, H in options:
                g = self.trial()
                try:
                    g.move(seat, kind, card, sub, H)
                except RuleError:
                    continue
                yield (kind, card, sub, H), g

    # ================= BOT: insaan ki tarah sochne wala dimagh =================
    def bot_ctx(self, seat, pro=False):
        """Ek chaal ke liye ek baar hisab: kaun se patte nazar nahi aa rahe aur kis ke paas kya ho sakta hai."""
        seen = set(self.hands[seat]) | {c for f in self.floor for c in f["cards"]} | {c for t in self.captured for c in t}
        others = [i for i in range(4) if i != seat]
        total = sum(len(self.hands[i]) for i in others) or 1
        return dict(unseen=[c for c in DECK if c not in seen],
                    share={i: len(self.hands[i]) / total for i in others},
                    opps=((seat + 1) % 4, (seat + 3) % 4), partner=(seat + 2) % 4, cache={}, pro=pro)

    def chance(self, ctx, g, o, x):
        """Mukhalif o ke paas x number ka kam az kam ek patta hone ka imkaan (0 se 1)."""
        if ctx["pro"]:                       # Pro bot: asal patte dekh kar bilkul sahi jawab
            return 1.0 if any(value(c) == x for c in g.hands[o]) else 0.0
        cards = [c for c in ctx["unseen"] if value(c) == x]
        if not cards:
            return 0.0
        houses = [f for f in g.floor if f["house"] and f["value"] == x]
        if any(o in f["owners"] for f in houses):
            return 1.0                       # ghar ka malik us number ka patta rakhta hi hai
        unknown, partner_known = 0, False
        for c in cards:
            h = g.holder.get(c) if c in g.shown else None     # sirf dikhaye gaye Hukam ka malik maloom hai
            if h is None:
                unknown += 1
            elif h == o:
                return 1.0
            elif h == ctx["partner"]:
                partner_known = True
        if not partner_known and any(ctx["partner"] in f["owners"] for f in houses):
            unknown -= 1                     # partner ke paas ek patta pakka hai
        return 1 - (1 - ctx["share"][o]) ** max(unknown, 0)

    def opp_has(self, ctx, g, x):
        a, b = (self.chance(ctx, g, o, x) for o in ctx["opps"])
        return 1 - (1 - a) * (1 - 0.55 * b)      # doosra mukhalif partner ki chaal ke baad khelta hai

    def danger(self, seat, g, ctx):
        """Agli chaal mein mukhalif ke point/seep le jane ka andaaza-shuda nuksan (10 = 1 point)."""
        floor, n = g.floor, len(g.floor)
        if not n:
            return 0.0
        opp = 1 - seat % 2
        vals = [f["value"] for f in floor]
        pts = [sum(g.card_points(c, opp) for c in f["cards"]) for f in floor]
        key = (len(g.shown), tuple(sorted((f["value"], f["house"], p, len(f["cards"]), tuple(f["owners"]))
                                          for f, p in zip(floor, pts))))
        if key in ctx["cache"]:
            return ctx["cache"][key]
        cnt = [len(f["cards"]) for f in floor]
        full = (1 << n) - 1
        if n <= 12:
            S, M, P, C = ([0] * (full + 1) for _ in range(4))
            for m in range(1, full + 1):
                low = m & -m
                i, r = low.bit_length() - 1, m ^ low
                S[m], M[m] = S[r] + vals[i], max(M[r], vals[i])
                P[m], C[m] = P[r] + pts[i], C[r] + cnt[i]
            masks = range(1, full + 1)
        else:                                # bohot bara floor: aik aik item ya poora floor
            masks = [1 << i for i in range(n)] + [full]
            S, M, P, C = {}, {}, {}, {}
            for m in masks:
                idx = [i for i in range(n) if m >> i & 1]
                S[m], M[m] = sum(vals[i] for i in idx), max(vals[i] for i in idx)
                P[m], C[m] = sum(pts[i] for i in idx), sum(cnt[i] for i in idx)
        gains = []
        for x in range(1, 14):
            p = self.opp_has(ctx, g, x)
            if p < 0.01:
                continue
            cand = []
            bad = sum(1 << i for i in range(n) if floor[i]["house"] and vals[i] != x)   # ghar sirf apne number se uthta hai
            for m in masks:
                if m & bad:
                    continue
                if S[m] % x == 0 and M[m] <= x:
                    gain = 10 * P[m] + C[m]
                    if m == full:
                        gain += 10 * x + 40      # seep: sab se bara nuksan
                    cand.append((gain, m))
            cand.sort(reverse=True)
            for gain, m in cand:
                if partition([vals[i] for i in range(n) if m >> i & 1], x):
                    gains.append((gain, p))
                    break
        gains.sort(reverse=True)
        loss, free = 0.0, 1.0
        for gain, p in gains:                    # mukhalif sab se achhi chaal chalega
            loss += free * p * gain
            free *= 1 - p
        ctx["cache"][key] = loss
        return loss

    def rate(self, seat, move, g, ctx=None, light=False):
        """Chaal kitni achhi hai. Sirf apne patte, floor, uthaye gaye aur dikhaye gaye patte dekhta hai."""
        ctx = ctx or self.bot_ctx(seat)
        kind, card = move[0], move[1]
        team, opp, partner = seat % 2, 1 - seat % 2, (seat + 2) % 4
        v, hand = value(card), self.hands[seat]
        boost = 4 if ctx["pro"] else 1
        b, a = self.round_points(), g.round_points()
        score = 10 * ((a[team] - b[team]) - (a[opp] - b[opp]))        # point (seep samet) kamaye ya gawaye
        score += len(g.captured[team]) - len(self.captured[team])
        if g.seep_pts[team] > self.seep_pts[team]:
            score += 25
        # --- Hukam 9/10: pehle ghar bana kar dikhao, warna point zaya ---
        hidden = [c for c in SHOW_CARDS if c in hand and c not in self.shown]
        if len(g.shown) > len(self.shown):
            score += (500 if ctx["pro"] else 150) + 8 * (13 - len(hand))
        elif card in hidden:
            score -= 120
        if kind == "throw":
            # point wala patta niche (floor par khula) kabhi na phenko, jab tak majboori na ho.
            # Agar patta apni team ke ghar mein mil jaye to khula nahi rehta, is liye saza halki.
            in_house = any(f["house"] and card in f["cards"] for f in g.floor)
            if in_house:
                score -= 0.3 * v
            else:
                score -= THROW_POINT_PENALTY * points(card) + 0.3 * v
        # --- team ke paas Hukam 9/10 na ho to 9/10 ke faltu (1 se ziada) patte pehle phenko ---
        if v in (9, 10) and card[-1] != "S" and kind != "house":
            sp = "%dS" % v
            team_has = sp in hand or (sp in self.shown and self.holder.get(sp) == partner) \
                or (ctx["pro"] and sp in self.hands[partner])
            if not team_has and sum(1 for c in hand if value(c) == v) >= 2:
                score += 22 if kind == "throw" else 6
        # --- Hukam 9/10 abhi dikhaya nahi gaya: floor par us number ka khula patta ho to dikhana mumkin nahi ---
        # Apna ya (Pro ke liye) partner ka Hukam 9/10 chhupa ho to us number ka patta floor par na chhoro,
        # balkay pehle se pada ho to utha lo, taake hamari team Hukam dikha sake.
        def loose(fl, V):
            return any((not f["house"]) and f["value"] == V for f in fl)
        for sp in SHOW_CARDS:
            h = self.holder.get(sp)
            if sp in self.shown or h is None:
                continue
            V = value(sp)
            was, now = loose(self.floor, V), loose(g.floor, V)
            if h == seat or (h == partner and ctx["pro"]):
                w = 220 if (h == partner) else 120
                if now:
                    score -= w
                elif was:
                    score += w               # rukawat hata di: ab Hukam dikhaya ja sakta hai
            elif h % 2 == opp and ctx["pro"]:
                # mukhalif ka Hukam chhupa hai: floor par khula patta hoga to wo dikha nahi sakega
                if now and not was:
                    score += 35
                elif was and not now:
                    score -= 35
        # --- dikhaye gaye Hukam 9/10: partner ka ghar bar bar bana-o, mukhalif ka ghar tor-o ya utha-o ---
        for sp in SHOW_CARDS:
            h = self.holder.get(sp)
            if sp not in self.shown or h is None:
                continue
            bf = next((f for f in self.floor if sp in f["cards"]), None)
            if bf is None:
                continue
            af = next((f for f in g.floor if sp in f["cards"]), None)
            if h == partner:
                safe = self.opp_has(ctx, self, value(sp)) < 0.15
                if kind == "house" and af and af["house"] and len(af["cards"]) > len(bf["cards"]):
                    score += 90 + (40 if safe else 0)
                elif af is None and sp in g.captured[team] and safe and len(hand) > 2:
                    score -= 60                   # mehfooz ghar abhi na uthao, aur bada karo
            elif h % 2 == opp:
                if af is None and sp in g.captured[team]:
                    score += 80 * boost           # mukhalif ka Hukam utha liya
                elif af and af["house"] and af["id"] != bf["id"] and any(o % 2 == team for o in af["owners"]):
                    score += 70 * boost          # mukhalif ka ghar tor kar apna bana liya
        if g.phase != "play":
            return score
        # --- floor ki halat ---
        for f in g.floor:
            if not f["house"]:
                continue
            pts = sum(g.card_points(c, team) for c in f["cards"])
            if any(o % 2 == team for o in f["owners"]):
                score += 4.5 * pts + 1.5 * len(f["cards"])         # apna ghar: baad mein uthayenge
            else:
                score += (3 if any(value(c) == f["value"] for c in g.hands[seat]) else -3) * pts
        allv = [f["value"] for f in g.floor]
        if allv:                                # kya agli baari mein main seep laga sakta hoon?
            pts = sum(g.card_points(c, team) for f in g.floor for c in f["cards"])
            for x in sorted({value(c) for c in g.hands[seat]}, reverse=True):
                if capture_ok(g.floor, x):
                    score += 0.3 * (1 - self.opp_has(ctx, g, x)) * (10 * x + 10 * pts + 25)
                    break
        if not light:
            score -= self.danger(seat, g, ctx)    # mukhalif ke seep/point ka khatra
            if len(g.floor) == 1:
                score -= 12                       # akela ghar/patta floor par na chhoro
        return score

    def leaf(self, g, rt):
        """(Pro bot) search ke aakhir mein position ki qeemat, team rt ke nazariye se (10 = 1 point)."""
        a = g.round_points()
        v = 10 * (a[rt] - a[1 - rt]) + 25 * (g.seeps[rt] - g.seeps[1 - rt])
        mover_is_us = g.phase == "play" and g.turn % 2 == rt
        for sp in g.shown:                         # dikhaya hua Hukam 9/10 us team ka faida jis ke paas tha
            h = g.holder.get(sp)
            if h is not None:
                v += 90 * (1 if h % 2 == rt else -1)
        for f in g.floor:
            pts = sum(points(c) for c in f["cards"])
            if f["house"]:                         # ghar ke andar ke points: malik ki team ka faida
                v += 3 * pts * (1 if any(o % 2 == rt for o in f["owners"]) else -1)
            elif pts:                              # khule point wale patte: jis ki baari hai usay pehle mauqa
                v += 1.5 * pts * (1 if mover_is_us else -1)
        return v

    def lookahead(self, g, depth, rt, ply=0):
        """(Pro bot) asal patte dekh kar aage ki chaalen: jis ki baari ho wo apni team ke liye behtar chaal chunta hai.
        Waqt khatam ho to Timeout uthata hai, taake adhoore hisaab ka mawazna na ho."""
        if depth == 0 or g.phase != "play":
            return self.leaf(g, rt)
        if ply and time.time() > BOT_DEADLINE:
            raise Timeout()
        seat = g.turn
        ctx = g.bot_ctx(seat, True)
        moves = sorted(((g.rate(seat, m, t, ctx), m, t) for m, t in g.legal_moves(seat)),
                       key=lambda x: x[0], reverse=True)
        if not moves:
            return self.leaf(g, rt)
        width = (3, 2, 2, 2)[min(ply, 3)]
        vals = [self.lookahead(t, depth - 1, rt, ply + 1) for _, _, t in moves[:width]]
        return max(vals) if seat % 2 == rt else min(vals)

    def bot_move(self):
        global BOT_DEADLINE
        seat = self.turn
        pro = bool(self.players[seat].get("pro"))
        ctx = self.bot_ctx(seat, pro)
        if not pro:
            best = max(self.legal_moves(seat), key=lambda m: (self.rate(seat, m[0], m[1], ctx), random.random()), default=None)
        else:                                # Pro bot: sab ke patte dekh kar poore chakkar tak sochta hai
            BOT_DEADLINE = time.time() + PRO_THINK
            team, opp = seat % 2, 1 - seat % 2
            b = self.round_points()
            cand = sorted(((self.rate(seat, m, g, ctx), random.random(), m, g) for m, g in self.legal_moves(seat)),
                          key=lambda x: (x[0], x[1]), reverse=True)[:8]
            best, bonuses = None, []
            for _, _, m, g in cand:
                a = g.round_points()
                swing = 10 * ((a[team] - b[team]) - (a[opp] - b[opp])) + len(g.captured[team]) - len(self.captured[team])
                if g.seep_pts[team] > self.seep_pts[team]:
                    swing += 25
                bonuses.append(self.rate(seat, m, g, ctx, light=True) - swing)     # points ke ilawa baqi tarjeehat
            if cand:
                best = (cand[0][2], cand[0][3])
            # gehrai badhate jao (1, 2, 3, 4 chaalen): har gehrai sab patton ke liye poori ho tab hi maani jati hai
            for depth in (1, 2, 3, 4):
                try:
                    res = [bonuses[i] + self.lookahead(cand[i][3], depth, team) for i in range(len(cand))]
                except Timeout:
                    break
                k = max(range(len(res)), key=lambda i: (res[i], -i))
                best = (cand[k][2], cand[k][3])
        if best:
            kind, card, ids, H = best[0]
            self.move(seat, kind, card, ids, H)
            self.version += 1

    def hint(self, seat, card):
        """Chune hue patte ke number ke baqi patte kis kis ke paas hain. Misal: '8 Ali = 2 | Sara = 1'"""
        if self.phase != "play":
            raise RuleError("Game abhi chal nahi rahi")
        if card not in self.hands[seat]:
            raise RuleError("Pehle apne cards mein se koi patta chunein")
        v = value(card)
        icon = {"S": "\u2660", "H": "\u2665", "D": "\u2666", "C": "\u2663"}
        parts = []
        for i in ((seat + 2) % 4, (seat + 1) % 4, (seat + 3) % 4):
            have = [c for c in self.hands[i] if value(c) == v]
            if have:
                parts.append("(%s %s)" % (self.players[i]["name"], "".join(icon[c[-1]] for c in have)))
        return " ".join(parts) if parts else "No"

    def swap_seats(self, a, b):
        """Host ke alawa do players ki jagah badal dein (is se team-mate/team badal jati hai)."""
        if self.phase not in ("lobby", "toss", "over"):
            raise RuleError("Round ke dauran team nahi badal sakte")
        if len(self.players) != 4:
            raise RuleError("Pehle 4 players poore hon")
        if a == b or not (0 < a < 4 and 0 < b < 4):
            raise RuleError("Ghalat player")
        P = self.players
        P[a], P[b] = P[b], P[a]
        self.hands[a], self.hands[b] = self.hands[b], self.hands[a]
        if len(self.toss) == 4:
            self.toss[a], self.toss[b] = self.toss[b], self.toss[a]
        if self.phase == "toss":                  # toss jeetne wala wohi insaan rahe
            m = {a: b, b: a}
            self.dealer = m.get(self.dealer, self.dealer)
            self.starter = (self.dealer + 1) % 4
        self.say("Team badli: %s aur %s ki jagah badli" % (P[a]["name"], P[b]["name"]))

    def do_toss(self):
        if len(self.players) != 4:
            raise RuleError("Toss ke liye 4 players chahiye")
        if self.phase != "lobby":
            raise RuleError("Toss ho chuka hai")
        # har player ko aik patta; bara patta jeetta hai (barabar ho to Hukam > Paan > Eent > Chiri)
        self.toss = random.sample(DECK, 4)
        rank = lambda i: (14 if value(self.toss[i]) == 1 else value(self.toss[i]),
                          -SUITS.index(self.toss[i][-1]))
        self.dealer = max(range(4), key=rank)      # toss jeetne wala patte banta hai
        self.starter = (self.dealer + 1) % 4       # us ke agle player ki pehli chaal
        self.phase = "toss"
        self.say("Toss jeeta: " + self.players[self.dealer]["name"])

    def deal(self):
        if self.phase not in ("toss", "over"):
            raise RuleError("Pehle toss karein")
        if self.phase == "over" and self.result["winner"] is not None:
            self.total = [0, 0]                     # nayi baazi
        self.starter = (self.dealer + 1) % 4
        self.clear_round()
        deck = DECK[:]
        random.SystemRandom().shuffle(deck)
        self.hands = [sorted(deck[i * 13:i * 13 + 13],
                             key=lambda c: (SUITS.index(c[-1]), value(c))) for i in range(4)]
        for c in SHOW_CARDS:
            for i, h in enumerate(self.hands):
                if c in h:
                    self.holder[c] = i
        self.turn = self.starter
        self.phase = "play"
        self.say("Patte bant gaye")

    # ---- chaal ----
    def move(self, seat, kind, card, ids, house_value=0):
        if self.phase != "play":
            raise RuleError("Game abhi chal nahi rahi")
        if seat != self.turn:
            raise RuleError("Abhi aap ki baari nahi")
        if card not in self.hands[seat]:
            raise RuleError("Yeh patta aap ke paas nahi")

        # ---- ghar ka number khud nikalein ----
        if kind == "house" and not house_value:
            my_team = seat % 2
            nums = [value(card)] + [f["value"] for f in self.floor if f["id"] in ids]
            # agar chune hue patton mein apni team ka ghar hai to pehle usi ke number se koshish
            team_vals = [f["value"] for f in self.floor
                         if f["id"] in ids and f["house"] and any(o % 2 == my_team for o in f["owners"])]
            order = []
            for H in team_vals + list(range(MAX_HOUSE, MIN_HOUSE - 1, -1)):
                if MIN_HOUSE <= H <= MAX_HOUSE and H not in order:
                    order.append(H)
            error = None
            for H in order:
                if not partition(nums, H):
                    continue
                try:
                    return self.move(seat, kind, card, ids, H)    # ghalti ho to kuch nahi badalta
                except RuleError as e:
                    error = error or e
            raise error or RuleError("In patton se 9 se 13 tak ka koi ghar nahi banta")

        picked = [f for f in self.floor if f["id"] in ids]
        if len(picked) != len(set(ids)):
            raise RuleError("Floor badal gaya, dobara chunein")
        rest = [f for f in self.floor if f not in picked]
        hand = [c for c in self.hands[seat] if c != card]
        v, team, name = value(card), seat % 2, self.players[seat]["name"]
        captured, seep, shown_now = [], False, None

        if kind == "throw":
            if can_take(self.floor, v):
                raise RuleError("Is patte se uthaya ja sakta hai, is liye phenk nahi sakte")
            # bina dikhaya Hukam 9/10 sirf tab phenka ja sakta hai jab haath mein is ke siwa koi aur patta
            # na ho: yaani aakhri patta, ya aakhri do patte 9 aur 10 dono hon
            if card in SHOW_CARDS and card not in self.shown and \
                    any(c not in SHOW_CARDS or c in self.shown for c in self.hands[seat]):
                raise RuleError("Hukam %s abhi nahi phenk sakte: pehle ghar bana kar dikhayein, warna ye aakhri patta ho kar hi phenka ja sakta hai" % card[:-1])
            # apni ya partner ki team ka ghar floor par ho aur phenka hua patta + floor ke
            # single patte us ghar ke number ke barabar banein to khud ghar mein shamil
            new_floor, text = None, None
            for h in [f for f in self.floor if f["house"] and any(o % 2 == team for o in f["owners"])]:
                if h["value"] <= v:
                    continue
                singles = [f for f in self.floor if not f["house"]]
                idx = find_subset([f["value"] for f in singles], h["value"] - v)
                if idx is not None:
                    used = [singles[i] for i in idx]
                    used_ids = {f["id"] for f in used} | {h["id"]}
                    cards = h["cards"] + [c for f in used for c in f["cards"]] + [card]
                    new_floor = [f for f in self.floor if f["id"] not in used_ids]
                    new_floor.append(self.item(cards, h["value"], True, True, h["owners"]))
                    text = name + " ne %d ke ghar mein patte mila diye" % h["value"]
                    break
            if new_floor is None:
                new_floor = self.floor + [self.item([card], v)]
                text = name + " ne patta phenka"
        elif kind == "capture":
            if not capture_ok(picked, v):
                raise RuleError("Chune hue patton ka jor %d nahi banta (ghar sirf apne number ke patte se uthta hai)" % v)
            if can_take(rest, v):
                raise RuleError("%d ke aur patte bhi floor par hain, sab uthayein" % v)
            captured = [card] + [c for f in picked for c in f["cards"]]
            new_floor = rest
            seep = not rest                  # aakhri chaal par bhi seep
            # message: kaun sa patta chala aur kya uthaya (patte ya ghar)
            got = []
            for f in picked:
                if f["house"]:
                    got.append("%d ka ghar" % f["value"])
                else:
                    got.append(" + ".join(cname(c) for c in f["cards"]))
            text = "%s ne %s se %s uthaya" % (name, cname(card), ", ".join(got)) + (" - SEEP! +%d" % v if seep else "")
        elif kind == "house":
            H = house_value
            if not MIN_HOUSE <= H <= MAX_HOUSE:
                raise RuleError("Ghar 9 se 13 tak ka hota hai")
            same = [f for f in self.floor if f["house"] and f["value"] == H]
            if not picked and not same:
                raise RuleError("Ghar ke liye floor se patta ya ghar chunein")
            spade = "%dS" % H
            if H in (9, 10) and spade not in self.shown and any(spade in h for i, h in enumerate(self.hands) if i != seat):
                raise RuleError("Hukam %d abhi dikhaya nahi gaya: jis ke paas hai sirf wohi pehle %d ka ghar bana sakta hai" % (H, H))
            # Hukam 9/10 wala: agar floor par 9/10 ka khula patta pada hai to pehle use utha le,
            # us ke baad hi ghar bana kar Hukam dikha sakta hai
            if H in (9, 10) and spade in self.hands[seat] and spade not in self.shown \
                    and self.holder.get(spade) == seat \
                    and any((not f["house"]) and f["value"] == H for f in self.floor):
                raise RuleError("Floor par %d ka patta pada hai: pehle use utha lein, phir Hukam %d dikhane ke liye ghar banayein" % (H, H))
            if same and same[0] not in picked:
                picked.append(same[0])
                rest.remove(same[0])
            broken = [f for f in picked if f["house"] and f["value"] != H]
            for f in broken:
                if f["pakka"]:
                    raise RuleError("Pakka ghar toota nahi")
                if f["value"] > H:
                    raise RuleError("Ghar sirf bara ho sakta hai")
                # partner ka ghar bhi apna hi ghar hai: use tor nahi sakte, bas us mein shamil ho sakte hain
                if any(o % 2 == team for o in f["owners"]):
                    raise RuleError("Apni team ka ghar nahi tor sakte")
            nums = [v] + [f["value"] for f in picked]
            if not partition(nums, H):
                raise RuleError("In patton se %d ka ghar nahi banta" % H)
            holds = any(value(c) == H for c in hand)
            partner_has = bool(same) and any(o % 2 == team for o in same[0]["owners"])
            # team ka ghar pehle se ho to partner ko us number ka patta haath mein hona zaroori nahi:
            # partner ka ghar apna bhi ghar hai
            if not holds and not partner_has:
                raise RuleError("Ghar ke liye haath mein %d ka aur patta hona zaroori hai" % H)
            owners = set(same[0]["owners"]) if same else set()
            if holds:
                owners.add(seat)
            # floor par pade hue same number (H) ke single patte khud ghar mein shamil
            extras = [f for f in rest if not f["house"] and f["value"] == H]
            rest = [f for f in rest if f not in extras]
            pakka = bool(same and same[0]["pakka"]) or \
                (sum(nums) + sum(f["value"] for f in extras) >= 2 * H)
            cards = [c for f in picked for c in f["cards"]] + [c for f in extras for c in f["cards"]] + [card]
            new_floor = rest + [self.item(cards, H, True, pakka, sorted(owners))]
            text = name + " ne %d ka %sghar banaya" % (H, "pakka " if pakka else "")
            if H in (9, 10) and self.holder.get(spade) == seat and spade not in self.shown:
                shown_now = spade                         # ghar bana kar Hukam 9/10 dikha diya
                text += " (Hukam %d dikhaya)" % H
        else:
            raise RuleError("Ghalat chaal")

        for f in new_floor:
            if f["house"] and seat in f["owners"] and not any(value(c) == f["value"] for c in hand):
                raise RuleError("Aap ka %d ka ghar hai, %d ka patta sambhal kar rakhein" % (f["value"], f["value"]))

        if shown_now:
            self.shown.append(shown_now)
        self.hands[seat] = hand
        self.floor = new_floor
        if captured:
            self.captured[team] += captured
            self.last_capture = team
        if seep:
            self.seeps[team] += 1
            self.seep_pts[team] += v         # seep ke points = us patte ka number
        self.say(text)
        scored = seep or any(self.card_points(c, team) > 0 for c in captured)
        self.ev = dict(n=self.ev["n"] + 1, type="point" if scored else "move")
        self.turn = (seat + 1) % 4
        if not any(self.hands):
            self.finish()

    def finish(self):
        if self.last_capture is not None:
            self.captured[self.last_capture] += [c for f in self.floor for c in f["cards"]]
        self.floor = []
        pts = self.round_points()
        self.total = [self.total[t] + pts[t] for t in (0, 1)]
        diff = self.total[0] - self.total[1]
        winner = (0 if diff > 0 else 1) if abs(diff) >= WIN_LEAD else None
        nopoint = [t for t in (0, 1) if not any(self.card_points(c, t) > 0 for c in self.captured[t])]
        loser = nopoint[0] if len(nopoint) == 1 else None      # "without point" game
        if loser is not None:
            winner = 1 - loser
        self.result = dict(points=pts, winner=winner, nopoint=loser,
                           seep=list(self.seep_pts),
                           cards=[[c for c in self.captured[t] if self.card_points(c, t) > 0] for t in (0, 1)])
        if winner is not None:
            self.games += 1
        # agle round mein pichhe rehne wali team patte bantti hai (barabar ho to wohi team)
        if loser is not None:
            behind = loser
        elif diff == 0:
            behind = self.dealer % 2
        else:
            behind = 1 if diff > 0 else 0
        self.dealer = (self.dealer + 2) % 4 if behind == self.dealer % 2 else (self.dealer + 1) % 4
        self.phase = "over"

    def card_points(self, c, team):
        # Hukam 9/10 ka dikhaya na gaya ho aur apni hi team uthaye to point nahi; doosri team uthaye to pure point
        if c in SHOW_CARDS and c not in self.shown and c in self.holder and self.holder[c] % 2 == team:
            return 0
        return points(c)

    def round_points(self):
        return [sum(self.card_points(c, t) for c in self.captured[t]) + self.seep_pts[t] for t in (0, 1)]

    def view(self, seat):
        """Har player ko sirf apne patte bheje jate hain."""
        return dict(version=self.version, phase=self.phase, seat=seat,
                    names=[p["name"] for p in self.players], bots=[bool(p.get("bot")) for p in self.players], pros=[bool(p.get("pro")) for p in self.players], toss=self.toss,
                    dealer=self.dealer, starter=self.starter, turn=self.turn,
                    message=self.message, voice=voice_version(), winimg=winimg_version(), games=self.games,
                    hand=self.hands[seat], counts=[len(h) for h in self.hands],
                    floor=self.floor, seeps=self.seeps, total=self.total,
                    points=self.round_points(),
                    shown=[dict(card=c, seat=self.holder.get(c, -1)) for c in self.shown],
                    result=self.result, log=self.log, images=uploaded(),
                    ev=self.ev, sounds=sound_versions(),
                    alert=getattr(self, "alert", dict(n=0, seat=-1, text="")))

# ---------------- QR code (offline, bina kisi library ke) ----------------
_VERS = {  # version: (data codewords, ec per block, blocks)  -- ECC level M
    1: (16, 10, 1), 2: (28, 16, 1), 3: (44, 26, 1),
    4: (64, 18, 2), 5: (86, 24, 2), 6: (108, 16, 4)}
_ALIGN = {1: [], 2: [6, 18], 3: [6, 22], 4: [6, 26], 5: [6, 30], 6: [6, 34]}
_EXP, _LOG = [0] * 512, [0] * 256
_x = 1
for _i in range(255):
    _EXP[_i], _LOG[_x] = _x, _i
    _x <<= 1
    if _x & 256:
        _x ^= 0x11D
for _i in range(255, 512):
    _EXP[_i] = _EXP[_i - 255]

def _rs(data, n):
    gen = [1]
    for i in range(n):
        nxt = [0] * (len(gen) + 1)
        for j, g in enumerate(gen):
            nxt[j] ^= g
            nxt[j + 1] ^= _EXP[(_LOG[g] + i) % 255] if g else 0
        gen = nxt
    rem = [0] * n
    for b in data:
        f = b ^ rem[0]
        rem = rem[1:] + [0]
        if f:
            for k in range(n):
                rem[k] ^= _EXP[(_LOG[gen[k + 1]] + _LOG[f]) % 255] if gen[k + 1] else 0
    return rem

def _mask_fn(m, i, j):
    return [(i + j) % 2 == 0, i % 2 == 0, j % 3 == 0, (i + j) % 3 == 0,
            (i // 2 + j // 3) % 2 == 0, (i * j) % 2 + (i * j) % 3 == 0,
            ((i * j) % 2 + (i * j) % 3) % 2 == 0, ((i * j) % 3 + (i + j) % 2) % 2 == 0][m]

def _penalty(M):
    n, p = len(M), 0
    for g in (M, [list(r) for r in zip(*M)]):
        for row in g:
            run = 1
            for k in range(1, n):
                if row[k] == row[k - 1]:
                    run += 1
                else:
                    p += run - 2 if run >= 5 else 0
                    run = 1
            p += run - 2 if run >= 5 else 0
            s = "".join("1" if v else "0" for v in row)
            p += 40 * (s.count("10111010000") + s.count("00001011101"))
    for r in range(n - 1):
        for c in range(n - 1):
            if M[r][c] == M[r][c + 1] == M[r + 1][c] == M[r + 1][c + 1]:
                p += 3
    dark = sum(map(sum, M))
    return p + 10 * (abs(dark * 100 // (n * n) - 50) // 5)

def make_qr(text):
    data = text.encode("utf-8")
    ver = next((v for v, (dc, _, _) in _VERS.items() if len(data) <= dc - 2), None)
    if ver is None:
        raise ValueError("text bohot lamba")
    dc, ecn, nb = _VERS[ver]
    bits = "0100" + format(len(data), "08b") + "".join(format(b, "08b") for b in data)
    bits += "0" * min(4, dc * 8 - len(bits))
    bits += "0" * (-len(bits) % 8)
    cw = [int(bits[i:i + 8], 2) for i in range(0, len(bits), 8)]
    pad = [0xEC, 0x11]
    while len(cw) < dc:
        cw.append(pad[(len(cw) - len(bits) // 8) % 2])
    per = dc // nb
    blocks = [cw[i * per:(i + 1) * per] for i in range(nb)]
    ecs = [_rs(b, ecn) for b in blocks]
    final = [b[i] for i in range(per) for b in blocks] + [e[i] for i in range(ecn) for e in ecs]
    stream = "".join(format(b, "08b") for b in final) + "0" * (7 if ver > 1 else 0)

    n = 17 + 4 * ver
    M = [[None] * n for _ in range(n)]

    def put(r, c, v):
        if 0 <= r < n and 0 <= c < n:
            M[r][c] = v
    for r0, c0 in ((0, 0), (0, n - 7), (n - 7, 0)):
        for r in range(-1, 8):
            for c in range(-1, 8):
                inner = 0 <= r <= 6 and 0 <= c <= 6 and (r in (0, 6) or c in (0, 6) or (2 <= r <= 4 and 2 <= c <= 4))
                put(r0 + r, c0 + c, inner)
    for pr in _ALIGN[ver]:
        for pc in _ALIGN[ver]:
            if M[pr][pc] is not None:
                continue
            for r in range(-2, 3):
                for c in range(-2, 3):
                    put(pr + r, pc + c, max(abs(r), abs(c)) != 1)
    for i in range(8, n - 8):
        put(6, i, i % 2 == 0)
        put(i, 6, i % 2 == 0)
    for i in range(15):                     # format area ko reserve karein
        for r, c in ((i if i < 6 else i + 1 if i < 8 else n - 15 + i, 8),
                     (8, n - i - 1 if i < 8 else 15 - i if i < 9 else 14 - i)):
            M[r][c] = False
    M[n - 8][8] = True

    def build(mask):
        T = [row[:] for row in M]
        bi, row, inc = 0, n - 1, -1
        col = n - 1
        while col > 0:
            if col == 6:
                col -= 1
            while True:
                for c in (col, col - 1):
                    if T[row][c] is None:
                        d = bi < len(stream) and stream[bi] == "1"
                        bi += 1
                        T[row][c] = d != _mask_fn(mask, row, c)
                row += inc
                if row < 0 or row >= n:
                    row -= inc
                    inc = -inc
                    break
            col -= 2
        f = (0 << 3) | mask                  # ECC level M = 00
        v = f << 10
        for k in range(14, 9, -1):
            if (v >> k) & 1:
                v ^= 0x537 << (k - 10)
        fmt = ((f << 10) | v) ^ 0x5412
        for i in range(15):
            b = (fmt >> i) & 1 == 1
            T[i if i < 6 else i + 1 if i < 8 else n - 15 + i][8] = b
            T[8][n - i - 1 if i < 8 else 15 - i if i < 9 else 14 - i] = b
        T[n - 8][8] = True
        return T
    return min((build(m) for m in range(8)), key=_penalty)

def qr_svg(text):
    T = make_qr(text)
    n = len(T)
    rects = "".join("M%d %dh1v1h-1z" % (c + 4, r + 4) for r in range(n) for c in range(n) if T[r][c])
    return ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" shape-rendering="crispEdges">'
            '<rect width="100%%" height="100%%" fill="#fff"/><path d="%s" fill="#000"/></svg>' % (n + 8, n + 8, rects))

def voice_version():
    try:
        return int(os.path.getmtime(VOICE_FILE))
    except OSError:
        return 0

def winimg_version():
    try:
        return int(os.stat(WINIMG_FILE).st_mtime_ns // 1000000)
    except OSError:
        return 0

def sound_path(k):
    return os.path.join(HERE, "seep_sound_%s.dat" % k)

def sound_versions():
    out = {}
    for k in SOUNDS:
        try:
            out[k] = os.stat(sound_path(k)).st_mtime_ns // 1000000
        except OSError:
            pass
    return out

def read_audio(data):
    m = re.match(r"^data:([a-zA-Z0-9.+/-]*)(?:;[^,;]*)*;base64,([A-Za-z0-9+/=]+)$", str(data))
    if not m:
        raise RuleError("Awaaz ki file sahi nahi")
    raw = base64.b64decode(m.group(2))
    if len(raw) > MAX_VOICE:
        raise RuleError("Awaaz bohot lambi hai (3 MB se kam rakhein)")
    return raw, m.group(1)

def uploaded():
    out = {}
    if os.path.isdir(CARD_DIR):
        for f in os.listdir(CARD_DIR):
            c = f[:-4]
            if f.endswith(".jpg") and c in DECK:
                out[c] = int(os.path.getmtime(os.path.join(CARD_DIR, f)))
    return out

def save_game():
    try:
        tmp = SAVE_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(dict(GAME.to_dict(), _ver=CODE_VERSION), f, ensure_ascii=False)
        os.replace(tmp, SAVE_FILE)
    except OSError:
        pass

def delete_save():
    try:
        os.remove(SAVE_FILE)
    except OSError:
        pass

GAME = Game()
try:
    with open(SAVE_FILE, encoding="utf-8") as _f:
        _d = json.load(_f)
    if _d.pop("_ver", None) == CODE_VERSION:
        GAME.load(_d)
except Exception:
    pass
LOCK = threading.Lock()
VOICE = {}  # token -> mic wale player ka sid, inbox aur aakhri waqt


def voice_action(seat, d):
    token, now = d.get("token"), time.time()
    if d.get("off"):
        VOICE.pop(token, None)
        return dict(ok=True)
    me = VOICE.get(token)
    if not me or me["sid"] != str(d.get("sid")):
        me = VOICE[token] = dict(sid=str(d.get("sid")), inbox=[])
    me["seen"] = now
    live = {}
    for t, v in list(VOICE.items()):
        i = seat_of(t)
        if i is None or now - v["seen"] > 10:
            VOICE.pop(t)
        else:
            live[i] = v
    for m in list(d.get("send") or [])[:6]:
        to = live.get(m.get("to"))
        if to and to["sid"] == m.get("toSid"):
            to["inbox"] = to["inbox"][-10:] + [dict(seat=seat, sid=me["sid"], sdp=m.get("sdp"))]
    msgs, me["inbox"] = me["inbox"], []
    return dict(seat=seat, peers=[dict(seat=i, sid=v["sid"]) for i, v in live.items() if i != seat], msgs=msgs)


PAGE = r"""<!doctype html><html><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1">
<title>Seep</title><style>
*{box-sizing:border-box;margin:0;padding:0;font-family:sans-serif}
body{background:#14233f;color:#fff;min-height:100vh;padding:8px}
button{background:#f5b301;border:0;border-radius:8px;padding:11px 14px;font-weight:bold;font-size:15px;color:#222}
button:disabled,button.dis{opacity:.4}
.b-hint{background:#8b5e34;color:#fff;padding:11px 13px}
input,select{padding:11px;border-radius:8px;border:0;font-size:16px}
.box{background:#1e3359;border-radius:12px;padding:12px;margin-bottom:8px}
.row{display:flex;flex-wrap:wrap;gap:8px;align-items:center;justify-content:center}
.table{background:#17663f;border:6px solid #6b3f1d;border-radius:18px;min-height:210px;padding:10px;margin-bottom:8px}
.card{width:50px;height:74px;background:#fff;color:#111;border-radius:6px;display:inline-flex;flex-direction:column;align-items:center;justify-content:center;font-weight:bold;font-size:18px;border:2px solid #ccc;overflow:hidden;flex:none}
.card img{width:100%;height:100%;object-fit:cover}
.card.red{color:#c4161c}.card span{font-size:24px}
.mini .card{width:34px;height:50px;font-size:12px;border-radius:4px}.mini .card span{font-size:15px}
.item{display:inline-flex;flex-direction:column;align-items:center;gap:3px;padding:4px;border-radius:8px;border:3px solid transparent}
.item.sel{border-color:#ffe14d;background:#ffffff22}
.stack{display:flex}.stack .card+.card{margin-left:-32px}
.tag{background:#000a;border-radius:10px;padding:2px 8px;font-size:12px}
.hand{display:flex;flex-wrap:wrap;gap:4px;justify-content:center}
.hand .card.sel{border-color:#f5b301;transform:translateY(-8px);box-shadow:0 0 0 3px #f5b301}
.p{background:#0008;border-radius:10px;padding:5px 10px;font-size:13px;text-align:center;border:2px solid transparent}
.p.turn{border-color:#ffe14d}
.pro{background:#8e44ff;color:#fff}.simple{background:#1fa89a;color:#fff}
.b-up{background:#2ea44f;color:#fff}.b-throw{background:#e8590c;color:#fff}.b-house{background:#2b7de9;color:#fff}
small{opacity:.75}
.actbar{position:fixed;left:0;right:0;bottom:0;z-index:5;background:#14233ff2;padding:8px 8px calc(8px + env(safe-area-inset-bottom));box-shadow:0 -4px 12px #0008}
.hintslot{margin:8px 0 0;min-height:52px;font-size:16px}.hintslot.empty{background:transparent}
.tools{display:contents}.gear{display:none;background:#2b4a7d;color:#fff;padding:8px 12px}
@media (max-height:820px){.tools{display:none}.tools.open{display:contents}.gear{display:inline-block}.table{min-height:140px}}
.game{display:flex;flex-direction:column;height:calc(100vh - 16px);height:calc(100dvh - 16px);--cw:min(56px,calc((100vw - 58px) / 7),7.4vh);--ch:calc(var(--cw) * 1.45)}
body:has(.game){min-height:0}
.game>*{flex:none}
.game .box{margin-bottom:6px}
.game .players{flex-wrap:nowrap;gap:6px;margin-bottom:6px}
.game .players .p{flex:1;min-width:0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.game .table{flex:1 1 0;min-height:0;display:flex;flex-direction:column;justify-content:flex-end;position:relative;z-index:2;margin-bottom:4px;padding:4px}
.game .floor{margin:auto 0;flex:none}
.game .log small{line-height:17px}
.game .log{height:36px;overflow:hidden;line-height:17px;text-align:center;margin-bottom:4px}
.game .mycards{padding:8px}
.game .br{flex-basis:100%;height:0}
.game .mycards .hand{height:calc(var(--ch) * 2 + 18px);padding-top:8px;align-content:flex-start;max-width:calc(var(--cw) * 7 + 24px);margin:0 auto}
.game .mycards .card{width:var(--cw);height:var(--ch)}
.game .actbar{position:relative;margin:0 -8px -8px;box-shadow:none}
.game .actbar .row{flex-wrap:nowrap;gap:6px}
.game .actbar button{flex:1;min-width:0;height:46px;padding:0 4px;white-space:nowrap}
.game .actbar .b-hint{flex:0 0 46px}
.game .hintslot{position:absolute;left:8px;right:8px;bottom:100%}
.game .hintslot.empty{display:none}
#msg{position:fixed;left:8px;right:8px;top:8px;background:#c4161c;padding:12px;border-radius:8px;display:none;z-index:9}
/* khubsurat look */
body{background:radial-gradient(120% 80% at 50% 0%,#233b6e 0%,#111c36 55%,#0a1022 100%) fixed}
.box{background:linear-gradient(180deg,#26406d,#1a2b4d);border:1px solid rgba(255,215,130,.22);box-shadow:0 6px 16px rgba(0,0,0,.35),inset 0 1px 0 rgba(255,255,255,.08)}
.game .players .p{border-radius:14px;box-shadow:0 4px 10px rgba(0,0,0,.35),inset 0 1px 0 rgba(255,255,255,.07)}
.game .table{background:radial-gradient(ellipse at 50% 45%,#23915a 0%,#15683f 55%,#0b4329 100%);border:10px solid #6b3f1f;border-radius:28px;box-shadow:0 0 0 2px #d4a94f,0 10px 24px rgba(0,0,0,.5),inset 0 0 0 2px rgba(232,196,110,.55),inset 0 0 40px rgba(0,0,0,.45)}
.game .card{border-radius:8px;box-shadow:0 3px 7px rgba(0,0,0,.45);transition:transform .15s,box-shadow .15s}
.game .mycards .card:active{transform:translateY(-4px)}
.game .mycards b{color:#ffd66b;letter-spacing:.5px}
.game .log{color:#c9d6f2}
.game .actbar{background:transparent}
.game .actbar button{border-radius:14px;font-weight:700;border-top:1px solid rgba(255,255,255,.25);box-shadow:0 4px 0 rgba(0,0,0,.4),0 6px 12px rgba(0,0,0,.3)}
.game .actbar button:not(:disabled):active{transform:translateY(3px);box-shadow:0 1px 0 rgba(0,0,0,.4)}
.gear{box-shadow:0 3px 8px rgba(0,0,0,.35)}
</style></head><body><div id="msg"></div><div id="app"></div><input type="file" id="file" accept="image/*" hidden><input type="file" id="vf" accept="audio/*" hidden><input type="file" id="wf" accept="image/*" hidden><input type="file" id="sf" accept="audio/*" hidden>
<script>
let proUntil=0,tapT=null,proTm=null;
const WINLEAD=__WIN_LEAD__;
function proOn(){return Date.now()<proUntil}
function revealPro(){proUntil=Date.now()+30000;clearTimeout(proTm);proTm=setTimeout(()=>{proUntil=0;draw()},30000);
 if(st&&st.names&&st.seat===0&&st.phase!="lobby")botCfg=true;draw()}
function dtap(fn){if(tapT){clearTimeout(tapT);tapT=null;revealPro();return}tapT=setTimeout(()=>{tapT=null;fn()},320)}
let topOpen=false,aud=null,playedGame=-1,cfg=false,botCfg=false,boot=true,landKey="",urls=[],ui=0;
const R=["A","2","3","4","5","6","7","8","9","10","J","Q","K"],S={S:"♠",H:"♥",D:"♦",C:"♣"},
SN={S:"Hukam",H:"Paan",D:"Eent",C:"Chiri"},DECK=[];for(const s in S)for(const r of R)DECK.push(r+s);
let token="",st=null,card=null,sel=new Set(),upl=false,slot=null,last="";
try{token=localStorage.getItem("seep")||""}catch(e){}
const $=i=>document.getElementById(i);
// ---- sounds ----
let actx=null,bufs={},seen=null,since=0,turnKey="",sk="",alertSeen=null;
const AC=window.AudioContext||window.webkitAudioContext;
// mobile browser pehli tap ke baad hi awaaz bajane deta hai
function unlock(){try{if(!actx){actx=new AC();loadSounds()}if(actx.state!=="running")actx.resume()}catch(e){}try{Object.values(peers).forEach(p=>{if(spkOn)p.au.play().catch(()=>{})})}catch(e){}}
["pointerdown","touchend","click"].forEach(n=>document.addEventListener(n,unlock,true));
function loadSounds(){if(!actx||!st||!st.sounds)return;for(const k in st.sounds){const v=st.sounds[k];if(bufs[k]&&bufs[k].v===v)continue;const b=bufs[k]={v};
 fetch("/sound?k="+k+"&v="+v).then(r=>r.arrayBuffer()).then(a=>actx.decodeAudioData(a,x=>b.buf=x,()=>{})).catch(()=>{delete bufs[k]})}}
function ring(k){const b=bufs[k];if(!actx||!b||!b.buf||!st.sounds[k])return;const n=actx.createBufferSource();n.buffer=b.buf;n.connect(actx.destination);n.start()}
function events(){const al=st.alert;if(al){if(alertSeen!==null&&al.n!==alertSeen&&al.n>0&&al.seat!==st.seat)flash("\u26A0 "+al.text,7000);alertSeen=al.n}
 if(!st.ev){seen=null;turnKey="";return}loadSounds();
 if(seen!==null&&st.ev.n!==seen&&st.ev.n>0)ring(st.ev.type);seen=st.ev.n;
 const k=st.phase+" "+st.ev.n;if(k!==turnKey){turnKey=k;since=Date.now()}}
setInterval(()=>{if(st&&st.ev&&st.phase==="play"&&Date.now()-since>=25000){since=Date.now();ring("late")}},250);
const SNAMES={move:"Card chalne ki awaaz",point:"Point uthane / seep ki awaaz",late:"Der karne ki awaaz (har 25 sec)"};
function soundBoxes(){return Object.keys(SNAMES).map(k=>{const has=st.sounds[k];return `<div class="box"><p><b>${SNAMES[k]}</b>: ${has?"upload ho chuki hai":"abhi koi nahi"}</p><br><div class="row"><button onclick="sk='${k}';$('sf').value='';$('sf').click()">Upload karein</button>${has?`<button onclick="ring('${k}')">&#9654; Sunein</button><button onclick="api('nosound',{k:'${k}'}).then(poll)">Hatayein</button>`:""}</div></div>`}).join("")}
$("sf").onchange=e=>{const f=e.target.files[0];if(!f)return;if(f.size>3000000){flash("Awaaz bohot lambi hai (3 MB se kam)");return}
 const r=new FileReader();r.onload=async()=>{unlock();try{const a=await (await fetch(r.result)).arrayBuffer();await new Promise((ok,no)=>actx.decodeAudioData(a,ok,no))}catch(x){flash("Ye file nahi chalti. MP3 ya WAV upload karein");return}
 if(await api("sound",{k:sk,audio:r.result})){flash("Awaaz upload ho gayi");last="";poll()}};r.readAsDataURL(f)};
const esc=t=>String(t).replace(/[&<>"']/g,c=>"&#"+c.charCodeAt(0)+";");
function flash(t,ms){$("msg").textContent=t;$("msg").style.display="block";clearTimeout(window.ft);window.ft=setTimeout(()=>$("msg").style.display="none",ms||3500)}
async function api(a,d){try{const r=await fetch("/api",{method:"POST",body:JSON.stringify(Object.assign({action:a,token},d))});const j=await r.json();if(j.error){flash(j.error);return null}return j}catch(e){flash("Connection nahi ho raha");return null}}
async function poll(){try{const r=await fetch("/state?token="+token);const j=await r.json();const k=JSON.stringify(j);if(k!==last){last=k;st=j;events();if(!st.hand||!st.hand.includes(card))card=null;sel=new Set([...sel].filter(i=>(st.floor||[]).some(f=>f.id===i)));draw()}}catch(e){}}
function face(c,attr=""){const s=c.slice(-1),r=c.slice(0,-1);const v=st&&st.images&&st.images[c];
return `<div class="card ${s=="H"||s=="D"?"red":""} ${card===c?"sel":""}" ${attr}>${v?`<img src="/card/${c}?v=${v}" alt="${r}${S[s]}">`:`${r}<span>${S[s]}</span>`}</div>`}
function draw(){
 if(!st)return;const A=$("app");
 if(!st.names){boot=false;const k=JSON.stringify([st.players,st.phase]);if(landKey===k&&$("app").innerHTML)return;landKey=k;const ps=st.players||[],PH={lobby:"abhi shuru nahi hui",toss:"toss ho chuka",play:"khel jari hai",over:"round khatam"};
  A.innerHTML=`<div class="box row"><h2>♠ SEEP ♠</h2></div>${ps.length?`<div class="box"><p><b>Purani game mili</b> <small>(${PH[st.phase]||""})</small></p><br><p><small>Aap in mein se kaun hain? (Resume)</small></p><br><div class="row">${ps.map((n,i)=>`<button onclick="claim(${i})">${st.bots[i]?esc(n)+" ki jagah main":"Main "+esc(n)+" hoon"}</button>`).join("")}</div></div>`:""}${ps.length<4||(st.phase=="lobby"&&st.bots.some(b=>b))?`<div class="box row"><input id="nm" placeholder="Apna naam" maxlength="14"><button onclick="join()">Shamil hon</button></div>`:""}${ps.length?`<div class="box row"><button onclick="newGame()" style="background:#c4161c;color:#fff">Nayi game shuru karein</button></div>`:""}`;return}
 if(boot){drawBoot();return}
 const me=st.seat,host=me===0;
 if(upl)return drawUpload();
 if(cfg&&host)return drawCfg();
 if(botCfg&&host&&st.phase!="lobby")return drawBots();
 const upBtn=host?`<button onclick="upl=true;draw()">Card images (${Object.keys(st.images).length}/52)</button><button onclick="cfg=true;draw()">Haarne wali team ka paigham / awaaz</button><button onclick="cfg=true;draw()">Game sounds</button>`:"";
 const sndBtn=host?`<button onclick="cfg=true;draw()">&#128266; Sounds lagayein</button><button onclick="dtap(()=>{botCfg=true;draw()})">&#129302; Bots</button><button onclick="vpOpen()">&#127898; Awaaz settings</button>`:"";
 if(st.phase=="lobby"){A.innerHTML=`<div class="box"><h3>Players ${st.names.length}/4</h3>${st.names.map((n,i)=>`<p>${i+1}. ${esc(n)} <small>Team ${i%2?"B":"A"}${i===me?" (aap)":""}</small>${host&&st.bots[i]?` <button style="padding:3px 9px;font-size:12px" onclick="api('setbot',{seat:${i},on:false}).then(poll)">Bot hatayein</button>`:""}</p>`).join("")}<p><small>Team A: player 1 aur 3. Team B: player 2 aur 4. 50 ke farq par jeet.</small></p></div>
 ${partnerBox()}<div class="box row">${host?`<button ${st.names.length<4?"disabled":""} onclick="api('toss').then(poll)">Toss karein</button>${st.names.length<4?`<button class="simple" onclick="dtap(()=>addBot(false))">&#129302; Bot add karein</button>${proOn()?`<button class="pro" onclick="addBot(true)">&#9889; Pro Bot add karein</button>`:""}`:""}${upBtn}`:"Host ke toss ka intezar karein"}</div>${host?qrBox():""}`;return}
 if(st.phase=="toss"){A.innerHTML=`<div class="box row"><h3>Toss</h3></div><div class="table row">${st.names.map((n,i)=>`<div class="item ${i===st.starter?"sel":""}">${face(st.toss[i])}<div class="tag">${esc(n)}</div></div>`).join("")}</div>
 ${partnerBox()}<div class="box row"><b>${esc(st.names[st.dealer])} patte banta hai, ${esc(st.names[st.starter])} ki pehli chaal</b></div><div class="box row">${host?`${upBtn}<button onclick="api('deal').then(poll)">Game start (13-13 patte)</button>`:"Host game start karega"}</div>`;return}
 const mine=me%2,lead=st.total[mine]-st.total[1-mine],leadTxt=lead>0?`hum ${lead} se aage`:lead<0?`hum ${-lead} se pichhe`:"barabar",
 score=`<div class="box row" style="justify-content:flex-start;padding-right:${host?124:180}px"><div class="p">Ab tak: <b>${leadTxt}</b> <small>(50 par jeet)</small></div>${host?`<button class="gear" onclick="topOpen=!topOpen;draw()">&#9881;</button><span class="tools ${topOpen?"open":""}">${sndBtn}</span>`:""}</div>`;
 if(st.phase=="over"){const w=st.result.winner,rd=st.result.points[mine]-st.result.points[1-mine],rt=rd>0?`hamari team ke ${rd} point`:rd<0?`mukhalif team ke ${-rd} point`:"barabar",lead=st.total[mine]-st.total[1-mine],leadTxt=lead>0?`hum ${lead} se aage`:lead<0?`hum ${-lead} se pichhe`:"barabar";
  if(w!==null){const wn=[0,1,2,3].filter(i=>i%2===w).map(i=>esc(st.names[i])).join(" + ");
   A.innerHTML=`${st.winimg?`<div class="box row"><img src="/winimg?v=${st.winimg}" style="max-width:100%;max-height:62vh;border-radius:12px"></div>`:""}<div class="box row"><h2 style="text-align:center">&#127942; ${wn}</h2></div>${st.voice?`<div class="box row"><button onclick="playVoice()">&#9654; Awaaz sunein</button></div>`:""}${partnerBox()}<div class="box row">${host?`<button onclick="api('deal').then(poll)">Agla round</button>`:"Host ka intezar karein"}</div>`;
   if(st.voice&&playedGame!==st.games){playedGame=st.games;playVoice()}return}
  A.innerHTML=`<div class="box row"><h2>Round khatam</h2></div>${w!==null&&w!==mine&&st.message?`<div class="box row"><h2 style="text-align:center">${esc(st.message)}</h2></div>`:""}${w!==null&&w!==mine&&st.voice?`<div class="box row"><button onclick="playVoice()">&#9654; Awaaz sunein</button></div>`:""}${st.result.nopoint!==null&&st.result.nopoint!==undefined?`<div class="box row"><b>${st.result.nopoint===mine?"Aap ki team ne ek bhi point wala patta nahi uthaya: without point haar":"Mukhalif team ne ek bhi point wala patta nahi uthaya: without point haar"}</b></div>`:""}${teamBoxes()}<div class="box row" style="font-size:19px">Is round:&nbsp;<b>${rt}</b></div><div class="box row" style="font-size:19px">Ab tak:&nbsp;<b>${leadTxt}</b>&nbsp;<small>(${WINLEAD} par jeet)</small></div><div class="box row"><small style="font-size:16px">${w===null?"Agla round":"Nayi baazi"}: ${esc(st.names[st.dealer])} patte banta hai</small></div>${partnerBox()}<div class="box row">${host?`<button onclick="api('deal').then(poll)">${w===null?"Agla round":"Nayi baazi"}</button>${sndBtn}`:"Host ka intezar karein"}</div>${host?qrBox():""}`;
 return}
 const others=[1,2,3].map(k=>(me+k)%4).map(i=>`<div class="p ${st.turn===i?"turn":""}">${esc(st.names[i])}<br><small>${st.counts[i]} patte</small></div>`).join("");
 const floor=st.floor.length?st.floor.map(f=>`<div class="item ${sel.has(f.id)?"sel":""}" onclick="pick(${f.id})"><div class="stack">${f.cards.map(c=>face(c).replace(" sel"," ")).join("")}</div>${f.house?`<div class="tag">${f.pakka?"Pakka ":""}Ghar ${f.value} · ${f.owners.map(o=>esc(st.names[o])).join(", ")}</div>`:""}</div>`).join(""):"<small>Floor khali hai</small>";
 const my=st.turn===me,off=my&&card?"":"disabled";
 A.innerHTML=`<div class="game">`+score+`<div class="row players">${others}</div>${showBar()}<div class="table"><div class="row floor">${floor}</div></div><div class="log"><small>${st.log.slice(-2).map(esc).join(" | ")}</small></div>
 <div class="box mycards"><div class="row"><b>${my?"Aap ki baari":esc(st.names[st.turn])+" ki baari"}</b></div><div class="hand">${st.hand.map((c,i)=>(st.hand.length>7&&i===Math.floor(st.hand.length/2)?'<i class="br"></i>':"")+face(c,`onclick="choose('${c}')"`)).join("")}</div></div>
 <div class="actbar"><div class="row"><button class="b-up" ${off} onclick="play('capture')">Uthao</button><button class="b-throw" ${off} onclick="play('throw')">Phenko</button><button class="b-house ${off?"dis":""}" onclick="houseTap(${off?1:0})">Ghar banao</button>${hintBtn()}</div>${hintBox()}</div></div>`}
let houseT=null,hintOn=false,hintMsg="",hintT1=null,hintT2=null;
function houseTap(dis){if(!st||st.seat!==0){if(!dis)play('house');return}if(houseT){clearTimeout(houseT);houseT=null;revealHint();return}houseT=setTimeout(()=>{houseT=null;if(!dis)play('house')},320)}
function revealHint(){if(!st||st.seat!==0)return;hintOn=true;clearTimeout(hintT1);hintT1=setTimeout(()=>{hintOn=false;draw()},10000);draw()}
function hintBtn(){return hintOn&&st&&st.seat===0?`<button class="b-hint" onclick="askHint()">&#128161;</button>`:""}
function hintBox(){return `<div class="box row hintslot${hintMsg?"":" empty"}">${esc(hintMsg)}</div>`}
async function askHint(){if(!card){flash("Pehle apne cards mein se koi patta chunein");return}const j=await api("hint",{card});if(j){hintMsg=j.hint;clearTimeout(hintT2);hintT2=setTimeout(()=>{hintMsg="";draw()},10000);draw()}}
function addBot(pro){const n=prompt("Bot ka naam likhein (khali chhorein to Bot 1, Bot 2... khud rakh diya jayega):","");if(n===null)return;api("addbot",{pro:pro,name:n}).then(poll)}
const PHN={lobby:"abhi shuru nahi hui",toss:"toss ho chuka",play:"khel jari hai",over:"round khatam"};
function drawBoot(){$("app").innerHTML=`<div class="box row"><h2>♠ SEEP ♠</h2></div><div class="box row"><p>Purani game mili: <b>${esc(st.names[st.seat])}</b> <small>(${PHN[st.phase]||""})</small></p></div><div class="box row"><button onclick="boot=false;draw()">Resume (jari rakhein)</button><button onclick="newGame()" style="background:#c4161c;color:#fff">Nayi game</button></div>${st.seat===0?qrBox():""}`}
async function newGame(){if(!confirm("Purani game, players aur points khatam ho jayenge. Sirf card images, awaazein aur paigham bachenge. Pakka?"))return;if(await api("newgame")){token="";try{localStorage.removeItem("seep")}catch(e){}boot=false;st=null;last="";landKey="";$("app").innerHTML="";poll()}}
async function claim(i){const j=await api("claim",{seat:i});if(j){token=j.token;try{localStorage.setItem("seep",token)}catch(e){}boot=false;last="";poll()}}
function allUrls(){const u=[];if(!/^(localhost|127\.)/.test(location.hostname))u.push(location.origin);urls.forEach(x=>{if(!u.includes(x))u.push(x)});return u}
function qrBox(){const u=allUrls();if(!u.length){loadUrls();return `<div class="box row"><small>QR code ke liye address dhoond raha hoon...</small></div>`}
 const cur=u[Math.min(ui,u.length-1)];
 return `<div class="box row" style="flex-direction:column"><b>Doosre players ke liye</b><img src="/qr?u=${encodeURIComponent(cur)}" style="width:230px;height:230px;border-radius:8px;background:#fff"><div style="font-size:20px;font-weight:bold;word-break:break-all;text-align:center">${esc(cur)}</div><small>Camera se QR scan karein ya ye address browser mein likhein</small>${u.length>1?`<div class="row">${u.map((x,i)=>`<button style="padding:6px 10px;font-size:12px;${i===ui?"":"opacity:.55"}" onclick="ui=${i};draw()">${esc(x.replace("http://",""))}</button>`).join("")}</div><small>Agar QR na chale to doosra address chunein</small>`:""}</div>`}
async function loadUrls(){if(loadUrls.busy)return;loadUrls.busy=true;try{const r=await fetch("/urls");urls=(await r.json()).urls||[]}catch(e){}loadUrls.busy=false;draw()}
function playVoice(){try{if(aud)aud.pause();aud=new Audio("/voice?v="+st.voice);const p=aud.play();if(p&&p.catch)p.catch(()=>{})}catch(e){}}
function drawBots(){const pOn=proOn(),P=st.pros||[];$("app").innerHTML=`<div class="box row"><b>Bots</b><button onclick="botCfg=false;draw()">Wapas</button></div>${st.names.map((n,i)=>i?`<div class="box row"><span>${esc(n)}: <b>${st.bots[i]?(P[i]?"Pro bot khel raha hai":"bot khel raha hai"):"khud khel raha hai"}</b></span>${st.bots[i]?`<button onclick="api('setbot',{seat:${i},on:false}).then(poll)">Bot band karein</button>`:`<button class="simple" onclick="api('setbot',{seat:${i},on:true}).then(poll)">Is ki jagah bot khele</button>`}${pOn&&!(st.bots[i]&&P[i])?`<button class="pro" onclick="api('setbot',{seat:${i},on:true,pro:true}).then(poll)">&#9889; ${st.bots[i]?"Pro bot karein":"Is ki jagah Pro bot"}</button>`:""}${pOn&&st.bots[i]&&P[i]?`<button class="simple" onclick="api('setbot',{seat:${i},on:true}).then(poll)">Simple bot karein</button>`:""}</div>`:"").join("")}`}
function drawCfg(){const t=$("mt"),typed=t?t.value:st.message;$("app").innerHTML=`<div class="box row"><b>Haarne wali team ka paigham / awaaz</b><button onclick="cfg=false;draw()">Wapas</button></div>
 <div class="box"><p>Paigham (sirf haarne wali team ki screen par dikhega):</p><br><input id="mt" maxlength="200" style="width:100%" value="${esc(typed)}"><br><br><button onclick="saveMsg()">Paigham save karein</button></div>
 <div class="box"><p>Awaaz: ${st.voice?"upload ho chuki hai":"abhi koi nahi"} <small>(3 MB se kam; baazi jeetne par sab devices par chalegi)</small></p><br><div class="row"><button onclick="$('vf').value='';$('vf').click()">Awaaz upload karein</button>${st.voice?`<button onclick="playVoice()">&#9654; Sunein</button><button onclick="api('novoice').then(poll)">Hatayein</button>`:""}</div></div>
 <div class="box"><p>Jeet ki image: ${st.winimg?"upload ho chuki hai":"abhi koi nahi"} <small>(baazi jeetne par sab ki screen par dikhegi)</small></p>${st.winimg?`<br><img src="/winimg?v=${st.winimg}" style="max-width:100%;max-height:180px;border-radius:10px">`:""}<br><div class="row"><button onclick="$('wf').value='';$('wf').click()">Image upload karein</button>${st.winimg?`<button onclick="api('nowinimg').then(poll)">Hatayein</button>`:""}</div></div>${soundBoxes()}`}
async function saveMsg(){if(await api("setmsg",{text:$("mt").value})){flash("Paigham save ho gaya");last="";poll()}}
$("vf").onchange=e=>{const f=e.target.files[0];if(!f)return;if(f.size>3000000){flash("Awaaz bohot lambi hai (3 MB se kam)");return}const r=new FileReader();r.onload=async()=>{if(await api("voice",{audio:r.result})){flash("Awaaz upload ho gayi");last="";poll()}};r.readAsDataURL(f)};
$("wf").onchange=e=>{const f=e.target.files[0];if(!f)return;const im=new Image();im.onload=async()=>{const k=Math.min(1,1100/Math.max(im.width,im.height)),cv=document.createElement("canvas");cv.width=Math.round(im.width*k);cv.height=Math.round(im.height*k);const x=cv.getContext("2d");x.fillStyle="#fff";x.fillRect(0,0,cv.width,cv.height);x.drawImage(im,0,0,cv.width,cv.height);if(await api("winimg",{image:cv.toDataURL("image/jpeg",0.85)})){flash("Image upload ho gayi");last="";poll()}};im.onerror=()=>flash("Ye image nahi khulti");im.src=URL.createObjectURL(f)};
function showBar(){
 const done=st.shown.map(x=>`Hukam ${x.card.slice(0,-1)} (${esc(st.names[x.seat]||"?")})`).join(", ");
 return `<div class="row" style="margin-bottom:8px">${done?`<small>Dikhaye gaye: ${done}</small>`:`<small>Hukam 9, 10 abhi kisi ne nahi dikhaye</small>`}</div>`}
function teamBoxes(){const mine=st.seat%2,r=st.result;
 const one=t=>{const names=[0,1,2,3].filter(i=>i%2===t).map(i=>esc(st.names[i])).join(" + "),cs=(r.cards||[])[t]||[];
  return `<div class="box" style="flex:1;margin:0;min-width:0;text-align:center"><b>Team ${t?"B":"A"}${t===mine?" (hum)":""}</b><br><small>${names}</small><div class="hand mini" style="margin:8px 0">${cs.length?cs.map(c=>face(c)).join(""):"<small>koi point card nahi</small>"}</div>${(r.seep||[])[t]?`<div><small>Seep: +${r.seep[t]}</small></div>`:""}<div>Is round: <b>${r.points[t]}</b></div><div>Total: <b>${st.total[t]}</b></div></div>`};
 const T=st.total,P=r.points,lead=T[0]!==T[1]?(T[0]>T[1]?0:1):(P[0]!==P[1]?(P[0]>P[1]?0:1):-1);   // jis team ke point zyada, sirf wohi
 return `<div class="row" style="align-items:stretch;flex-wrap:nowrap;margin-bottom:8px">${one(0)+one(1)}</div>`}
function choose(c){card=card===c?null:c;draw()}
function pick(i){sel.has(i)?sel.delete(i):sel.add(i);draw()}
async function play(k){if(await api("move",{kind:k,card,ids:[...sel],house:0})){card=null;sel.clear();last="";poll()}}
async function join(){const j=await api("join",{name:$("nm").value});if(j){token=j.token;boot=false;try{localStorage.setItem("seep",token)}catch(e){}last="";poll()}}
function drawUpload(){const n=Object.keys(st.images).length,next=DECK.find(c=>!st.images[c]);
 $("app").innerHTML=`<div class="box row"><b>Card images ${n}/52</b><button onclick="upl=false;draw()">Wapas</button></div><div class="box row">${next?`<button onclick="ask('${next}')">Agla: ${SN[next.slice(-1)]} ${next.slice(0,-1)} upload karein</button>`:"Sab 52 cards upload ho gaye"}<small>Kisi bhi card par tap karke us ki image badal sakte hain.</small></div>
 ${Object.keys(S).map(s=>`<div class="box"><p>${SN[s]} ${S[s]}</p><div class="hand">${R.map(r=>face(r+s,`onclick="ask('${r+s}')"`)).join("")}</div></div>`).join("")}`}
function partnerBox(){if(!st||st.seat!==0||!st.names||st.names.length!==4||st.phase==="play")return "";
 return `<div class="box"><p><b>Team badlein</b></p><p><small>Aap ka partner: <b>${esc(st.names[2])}</b></small></p><div class="row">${[1,3].map(i=>`<button onclick="api('swap',{a:2,b:${i}}).then(poll)">${esc(st.names[i])} ko partner banayein</button>`).join("")}</div></div>`}
function ask(c){slot=c;$("file").value="";$("file").click()}
$("file").onchange=e=>{const f=e.target.files[0];if(!f)return;const im=new Image();im.onload=async()=>{const cv=document.createElement("canvas");cv.width=200;cv.height=296;const x=cv.getContext("2d");x.fillStyle="#fff";x.fillRect(0,0,200,296);const k=Math.min(200/im.width,296/im.height),w=im.width*k,h=im.height*k;x.drawImage(im,(200-w)/2,(296-h)/2,w,h);URL.revokeObjectURL(im.src);if(await api("upload",{card:slot,image:cv.toDataURL("image/jpeg",.85)})){last="";poll()}};im.onerror=()=>flash("Yeh image nahi khuli");im.src=URL.createObjectURL(f)};
let mic=null,micOn=false,spkOn=true,vsid=Math.random().toString(36).slice(2),peers={},outbox=[],vbusy=false,mout=null,mraw=null,farLv=0;
const BST="position:fixed;top:calc(env(safe-area-inset-top,0px) + 14px);z-index:20;width:46px;height:46px;padding:0;border-radius:50%;font-size:20px;display:none";
const VSD={vol:100,gain:100,th:15,duck:1,ec:1,ns:1,agc:1};
let vs=Object.assign({},VSD),micLvl=0,vpT=null;
try{Object.assign(vs,JSON.parse(localStorage.getItem("seepvs")||"{}"))}catch(e){}
const micB=document.createElement("button"),spkB=document.createElement("button"),vB=document.createElement("button");
micB.style.cssText=BST+";right:14px";spkB.style.cssText=BST+";right:68px";vB.style.cssText=BST+";right:122px;background:#555";vB.textContent="⚙";vB.onclick=()=>vpOpen();
document.body.appendChild(micB);document.body.appendChild(spkB);document.body.appendChild(vB);
function micLook(){micB.textContent="🎤";micB.style.background=micOn?"#1f8a4c":"#555";micB.style.opacity=micOn?"1":".55";
 spkB.textContent=spkOn?"🔊":"🔇";spkB.style.background=spkOn?"#1f6fb5":"#555"}
// mic ki awaaz saaf: echo/noise kam, bolne par hi awaaz jaye (noise gate), samne wala bol raha ho to mic band (loudspeaker echo)
async function startMic(){
 mraw=await navigator.mediaDevices.getUserMedia({audio:{echoCancellation:!!vs.ec,noiseSuppression:!!vs.ns,autoGainControl:!!vs.agc,channelCount:1}});
 mout=mraw.getAudioTracks()[0];
 try{
  const ctx=new AC();if(ctx.resume)ctx.resume();
  const src=ctx.createMediaStreamSource(mraw),hp=ctx.createBiquadFilter(),an=ctx.createAnalyser(),g=ctx.createGain(),dst=ctx.createMediaStreamDestination();
  hp.type="highpass";hp.frequency.value=150;an.fftSize=512;g.gain.value=0;
  src.connect(hp);hp.connect(an);hp.connect(g);g.connect(dst);
  const buf=new Float32Array(an.fftSize);let hold=0;
  setInterval(()=>{an.getFloatTimeDomainData(buf);let e=0;for(let i=0;i<buf.length;i++)e+=buf[i]*buf[i];const rms=Math.sqrt(e/buf.length),th=vs.th/1000*(vs.duck&&farLv>0.03?4:1);micLvl=rms;
   if(micOn&&rms>th)hold=Date.now()+350;g.gain.setTargetAtTime(micOn&&Date.now()<hold?vs.gain/100:0,ctx.currentTime,0.03)},40);
  mout=dst.stream.getAudioTracks()[0];
 }catch(e){mout=mraw.getAudioTracks()[0]}}
function attachMic(p){try{const s=p.pc.getSenders()[0];if(s)s.replaceTrack(micOn?mout:null).catch(()=>{})}catch(e){}}
async function setMic(on){
 if(on&&!mout){
  if(!navigator.mediaDevices||!navigator.mediaDevices.getUserMedia){alert("Is device par mic sirf https wale link ya localhost par chalta hai. Aap sun sakte hain.");return}
  try{await startMic()}catch(e){alert("Mic ki ijazat nahi mili");return}}
 micOn=on;if(mraw)mraw.getAudioTracks()[0].enabled=on;
 Object.values(peers).forEach(attachMic);micLook();
 if(on)flash("Mic on. Echo se bachne ke liye earphone lagayein",5000)}
const vp=document.createElement("div");
vp.style.cssText="position:fixed;left:0;right:0;top:0;bottom:0;z-index:50;background:rgba(0,0,0,.65);display:none;overflow:auto;padding:12px";
document.body.appendChild(vp);
function vapply(k){Object.values(peers).forEach(p=>{p.au.volume=Math.min(1,vs.vol/100)});
 if(mraw&&(k==="ec"||k==="ns"||k==="agc")){try{mraw.getAudioTracks()[0].applyConstraints({echoCancellation:!!vs.ec,noiseSuppression:!!vs.ns,autoGainControl:!!vs.agc}).catch(()=>{})}catch(e){}}}
function vset(k,v){vs[k]=+v;try{localStorage.setItem("seepvs",JSON.stringify(vs))}catch(e){}vapply(k);const t=$("vpt");if(t)t.style.left=Math.min(100,vs.th*0.4)+"%"}
function vpDraw(){
 const sl=(t,k,mn,mx,h)=>`<div style="margin:14px 0"><div>${t}: <b id="vl_${k}">${vs[k]}</b>% <small>${h}</small></div><input type="range" min="${mn}" max="${mx}" value="${vs[k]}" style="width:100%" oninput="vset('${k}',this.value);$('vl_${k}').textContent=this.value"></div>`;
 const ck=(t,k,h)=>`<label style="display:block;margin:14px 0"><input type="checkbox" ${vs[k]?"checked":""} onchange="vset('${k}',this.checked?1:0)"> <b>${t}</b><br><small>${h}</small></label>`;
 vp.innerHTML=`<div class="box" style="max-width:480px;margin:0 auto"><div class="row"><b>Awaaz settings</b><button onclick="vpClose()">Band</button></div>
 <h3 style="margin-top:14px">&#128266; Speaker</h3>${sl("Speaker volume","vol",0,100,"(sunne ki awaaz)")}
 <h3 style="margin-top:14px">&#127908; Mic</h3>
 <small>Mic on karke bolein: hari patti threshold (safed line) se upar jaye to awaaz jati hai.</small>
 <div style="position:relative;height:14px;background:#333;border-radius:7px;margin:8px 0;overflow:hidden"><div id="vpm" style="height:100%;width:0;background:#1f8a4c"></div><div id="vpt" style="position:absolute;top:0;bottom:0;width:2px;background:#fff;left:${Math.min(100,vs.th*0.4)}%"></div></div>
 ${sl("Mic volume","gain",50,300,"(bolne ki awaaz zyada/kam)")}${sl("Shor rokne ki hadd","th",3,60,"(zyada = shor kam, par dheemi awaaz bhi kat sakti hai)")}
 ${ck("Samne wala bole to mic band","duck","Speaker se echo rokta hai. Beech mein bolna ho to band karein.")}
 ${ck("Echo cancellation","ec","Speaker ki awaaz mic se wapas na jaye")}${ck("Noise suppression","ns","Background shor kam")}${ck("Auto gain","agc","Awaaz khud barabar karta hai")}
 <div class="row" style="margin-top:14px"><button onclick="Object.assign(vs,VSD);vset('vol',vs.vol);vapply('ec');vpDraw()">Reset (asal settings)</button></div></div>`}
function vpOpen(){vpDraw();vp.style.display="block";clearInterval(vpT);vpT=setInterval(()=>{const m=$("vpm");if(m)m.style.width=Math.min(100,(micOn?micLvl:0)*400)+"%"},100)}
function vpClose(){vp.style.display="none";clearInterval(vpT)}
micB.onclick=()=>setMic(!micOn);
spkB.onclick=()=>{spkOn=!spkOn;Object.values(peers).forEach(p=>{p.au.muted=!spkOn;if(spkOn)p.au.play().catch(()=>{})});micLook()};
micLook();
setInterval(()=>{let m=0;for(const k in peers){try{const r=peers[k].pc.getReceivers()[0];(r&&r.getSynchronizationSources?r.getSynchronizationSources():[]).forEach(x=>{if(x.audioLevel>m)m=x.audioLevel})}catch(e){}}farLv=spkOn?m:0},150);
function drop(k){const p=peers[k];if(p){p.pc.close();p.au.remove();delete peers[k]}}
function makePeer(k,sid,ans){drop(k);
 const pc=new RTCPeerConnection({iceServers:[{urls:"stun:stun.l.google.com:19302"}]});
 const au=document.createElement("audio");au.autoplay=true;au.setAttribute("playsinline","");au.muted=!spkOn;au.volume=Math.min(1,vs.vol/100);document.body.appendChild(au);
 if(!ans)pc.addTransceiver("audio",{direction:"sendrecv"});      // mic band ho tab bhi sunna chalta rahe (jawab dene wale ka transceiver offer se banta hai)
 pc.ontrack=e=>{au.srcObject=e.streams[0]||new MediaStream([e.track]);au.play().catch(()=>{})};
 const p=peers[k]={pc,au,sid,born:Date.now()};if(!ans)attachMic(p);return p}
async function signal(k,p){
 await p.pc.setLocalDescription();
 await new Promise(ok=>{if(p.pc.iceGatheringState==="complete")return ok();p.pc.onicegatheringstatechange=()=>{if(p.pc.iceGatheringState==="complete")ok()};setTimeout(ok,2500)});
 outbox.push({to:+k,toSid:p.sid,sdp:p.pc.localDescription})}
async function voiceTick(){
 micB.style.display=spkB.style.display=token?"block":"none";vB.style.display=token&&st&&st.seat!==0?"block":"none";   // host ko gear menu mein milti hai
 if(!token||vbusy)return;vbusy=true;
 try{const send=outbox.splice(0);
  const j=await (await fetch("/api",{method:"POST",body:JSON.stringify({action:"mic",token,sid:vsid,send})})).json();
  if(j.peers){
   const live={};j.peers.forEach(x=>live[x.seat]=x.sid);
   Object.keys(peers).forEach(k=>{const p=peers[k],c=p.pc.connectionState;
    if(live[k]!==p.sid||c==="failed"||(c!=="connected"&&Date.now()-p.born>15000))drop(k)});
   for(const m of j.msgs){
    if(m.sdp.type==="offer"){const p=makePeer(m.seat,m.sid,true);await p.pc.setRemoteDescription(m.sdp);p.pc.getTransceivers().forEach(t=>{try{t.direction="sendrecv"}catch(e){}});attachMic(p);await signal(m.seat,p)}
    else{const p=peers[m.seat];if(p&&p.sid===m.sid)await p.pc.setRemoteDescription(m.sdp)}}
   for(const x of j.peers)if(j.seat<x.seat&&!peers[x.seat])await signal(x.seat,makePeer(x.seat,x.sid))}
 }catch(e){}
 vbusy=false}
setInterval(voiceTick,1200);
poll();setInterval(poll,1200);
</script></body></html>"""

def handle_action(d):
    global GAME
    if d.get("action") == "newgame":
        # sirf paigham, awaaz aur card images bachti hain; baqi sab saaf
        GAME = Game()
        delete_save()
        return dict(ok=True)
    if d.get("action") == "claim":
        i = int(d.get("seat", -1))
        if not 0 <= i < len(GAME.players):
            raise RuleError("Ghalat player")
        GAME.players[i].pop("pro", None)
        if GAME.players[i].pop("bot", None):     # insaan ne bot ki jagah wapas le li
            GAME.version += 1
            save_game()
        return dict(token=GAME.players[i]["token"])
    out = handle_inner(d)
    save_game()
    return out

def handle_inner(d):
    a = d.get("action")
    if a == "join":
        token = GAME.join(str(d.get("name", "")))
        GAME.version += 1
        return dict(token=token)
    seat = seat_of(d.get("token"))
    if seat is None:
        raise RuleError("Pehle shamil hon")
    if d.get("action") == "mic":
        return voice_action(seat, d)
    if a in ("toss", "deal", "upload", "setmsg", "voice", "novoice", "winimg", "nowinimg", "sound", "nosound", "addbot", "setbot", "swap", "hint") and seat != 0:
        raise RuleError("Yeh sirf host kar sakta hai")
    if a == "toss":
        GAME.do_toss()
    elif a == "deal":
        GAME.deal()
    elif a == "upload":
        c, img = d.get("card"), str(d.get("image", ""))
        m = re.match(r"^data:image/jpeg;base64,([A-Za-z0-9+/=]+)$", img)
        if c not in DECK or not m:
            raise RuleError("Image sahi nahi")
        os.makedirs(CARD_DIR, exist_ok=True)
        with open(os.path.join(CARD_DIR, c + ".jpg"), "wb") as f:
            f.write(base64.b64decode(m.group(1)))
    elif a == "setmsg":
        GAME.message = str(d.get("text", "")).strip()[:200]
        st = load_settings()
        st["message"] = GAME.message
        save_settings(st)
    elif a == "voice":
        m = re.match(r"^data:([a-zA-Z0-9.+/-]*)(?:;[^,;]*)*;base64,([A-Za-z0-9+/=]+)$", str(d.get("audio", "")))
        if not m:
            raise RuleError("Awaaz ki file sahi nahi")
        raw = base64.b64decode(m.group(2))
        if len(raw) > MAX_VOICE:
            raise RuleError("Awaaz bohot lambi hai (3 MB se kam rakhein)")
        with open(VOICE_FILE, "wb") as f:
            f.write(raw)
        mime = m.group(1) if m.group(1).startswith("audio/") else "audio/mpeg"
        st = load_settings()
        st["voice_mime"] = mime
        save_settings(st)
    elif a == "winimg":
        m = re.match(r"^data:image/(jpeg|png|webp);base64,([A-Za-z0-9+/=]+)$", str(d.get("image", "")))
        if not m:
            raise RuleError("Image sahi nahi")
        raw = base64.b64decode(m.group(2))
        if len(raw) > 3000000:
            raise RuleError("Image bohot bari hai (3 MB se kam rakhein)")
        with open(WINIMG_FILE, "wb") as f:
            f.write(raw)
        st = load_settings()
        st["winimg_mime"] = "image/" + m.group(1)
        save_settings(st)
    elif a == "nowinimg":
        try:
            os.remove(WINIMG_FILE)
        except OSError:
            pass
    elif a == "novoice":
        try:
            os.remove(VOICE_FILE)
        except OSError:
            pass
    elif a in ("sound", "nosound"):
        k = d.get("k")
        if k not in SOUNDS:
            raise RuleError("Ghalat request")
        if a == "sound":
            raw, _ = read_audio(d.get("audio", ""))
            with open(sound_path(k), "wb") as f:
                f.write(raw)
        elif os.path.isfile(sound_path(k)):
            os.remove(sound_path(k))
    elif a == "addbot":
        GAME.add_bot(bool(d.get("pro")), str(d.get("name", "")))
    elif a == "swap":
        GAME.swap_seats(int(d.get("a", -1)), int(d.get("b", -1)))
    elif a == "hint":
        return dict(ok=True, hint=GAME.hint(seat, d.get("card")))
    elif a == "setbot":
        GAME.set_bot(int(d.get("seat", -1)), d.get("on"), bool(d.get("pro")))
    elif a == "move":
        try:
            GAME.move(seat, d.get("kind"), d.get("card"),
                      [int(i) for i in d.get("ids", [])], int(d.get("house", 0)))
        except RuleError as e:
            c = d.get("card")
            GAME.alert = dict(n=GAME.alert.get("n", 0) + 1, seat=seat,
                              text="%s (%s): %s" % (GAME.players[seat]["name"], cname(c) if c in DECK else "?", e))
            raise
    else:
        raise RuleError("Ghalat request")
    GAME.version += 1
    return dict(ok=True)

def bot_loop():
    """Jab bot ki baari ho to thora ruk kar us ki chaal chalein."""
    last, since = None, time.time()
    while True:
        time.sleep(0.3)
        try:
            with LOCK:
                key = (id(GAME), GAME.version)
                if key != last:
                    last, since = key, time.time()
                elif GAME.phase == "play" and GAME.players[GAME.turn].get("bot") and time.time() - since >= BOT_DELAY:
                    GAME.bot_move()
                    save_game()
        except Exception as e:
            print("Bot ghalti:", e)

def seat_of(token):
    for i, p in enumerate(GAME.players):
        if p["token"] == token:
            return i
    return None

class Handler(BaseHTTPRequestHandler):
    def send(self, body, ctype="application/json", code=200):
        if isinstance(body, dict):
            body = json.dumps(body)
        if isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype + ("; charset=utf-8" if ctype.split("/")[0] not in ("image", "audio") and "svg" not in ctype else ""))
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        u = urlparse(self.path)
        if u.path == "/":
            return self.send(PAGE.replace("__WIN_LEAD__", str(WIN_LEAD)), "text/html")
        if u.path == "/state":
            with LOCK:
                seat = seat_of(parse_qs(u.query).get("token", [""])[0])
                data = (dict(joined=len(GAME.players), players=[p["name"] for p in GAME.players], bots=[bool(p.get("bot")) for p in GAME.players], pros=[bool(p.get("pro")) for p in GAME.players], phase=GAME.phase)
                        if seat is None else GAME.view(seat))
            return self.send(data)
        if u.path == "/urls":
            return self.send(dict(urls=["http://%s:%d" % (ip, PORT) for ip in local_ips()]))
        if u.path == "/qr":
            text = parse_qs(u.query).get("u", [""])[0]
            if not text.startswith("http://") or len(text) > 100:
                return self.send(dict(error="ghalat"), code=400)
            return self.send(qr_svg(text), "image/svg+xml")
        if u.path == "/voice" and os.path.isfile(VOICE_FILE):
            with open(VOICE_FILE, "rb") as f:
                return self.send(f.read(), load_settings().get("voice_mime", "audio/mpeg"))
        if u.path == "/winimg" and os.path.isfile(WINIMG_FILE):
            with open(WINIMG_FILE, "rb") as f:
                return self.send(f.read(), load_settings().get("winimg_mime", "image/jpeg"))
        if u.path == "/sound":
            k = parse_qs(u.query).get("k", [""])[0]
            if k in SOUNDS and os.path.isfile(sound_path(k)):
                with open(sound_path(k), "rb") as f:
                    return self.send(f.read(), "audio/mpeg")     # browser khud format pehchan leta hai
        c = u.path[6:]
        path = os.path.join(CARD_DIR, c + ".jpg")
        if u.path.startswith("/card/") and c in DECK and os.path.isfile(path):
            with open(path, "rb") as f:
                return self.send(f.read(), "image/jpeg")
        self.send(dict(error="nahi mila"), code=404)

    def do_POST(self):
        try:
            size = int(self.headers.get("Content-Length", 0))
            if not 0 < size < 4500000:
                raise RuleError("Data bohot bara hai")
            d = json.loads(self.rfile.read(size))
            if d.get("action") == "upload" and size > 600000:
                raise RuleError("Image bohot bari hai")
            with LOCK:
                out = handle_action(d)
            self.send(out)
        except RuleError as e:
            self.send(dict(error=str(e)))
        except Exception:
            self.send(dict(error="Ghalat request"), code=400)

    def log_message(self, *args):
        pass

def local_ips():
    """Is mobile/computer ke WiFi aur hotspot wale addresses (hotspot wale pehle)."""
    ips = []

    def add(ip):
        if ip and not ip.startswith(("127.", "0.", "169.254.")) and ip not in ips:
            ips.append(ip)
    for net in ("192.168.43", "192.168.137", "172.20.10", "192.168.49", "192.168.0",
                "192.168.1", "192.168.2", "192.168.100", "10.0.0", "10.0.1"):
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        try:
            s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            s.connect((net + ".255", 80))
            ip = s.getsockname()[0]
            if ip.startswith(net + "."):
                add(ip)
        except OSError:
            pass
        finally:
            s.close()
    for cmd in (["ip", "-4", "addr"], ["ifconfig"]):
        try:
            out = subprocess.run(cmd, capture_output=True, text=True, timeout=2).stdout
            for m in re.finditer(r"inet (?:addr:)?(\d+\.\d+\.\d+\.\d+)", out):
                add(m.group(1))
        except Exception:
            pass
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("8.8.8.8", 80))
        add(s.getsockname()[0])
    except OSError:
        pass
    finally:
        s.close()

    def private(ip):
        a = [int(x) for x in ip.split(".")]
        return a[0] == 10 or (a[0] == 192 and a[1] == 168) or (a[0] == 172 and 16 <= a[1] <= 31)
    return sorted(ips, key=lambda ip: not private(ip))

if __name__ == "__main__":
    server = ThreadingHTTPServer(("0.0.0.0", PORT), Handler)
    threading.Thread(target=bot_loop, daemon=True).start()
    print("SEEP game chal rahi hai!")
    print("Aap (host) browser mein kholein:  http://localhost:%d" % PORT)
    for ip in local_ips():
        print("Doosre players kholein:           http://%s:%d" % (ip, PORT))
    print("Band karne ke liye Stop dabayein.")
    server.serve_forever()
