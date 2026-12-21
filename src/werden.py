"""
WERDEN v2: a minimal but grammar-complete interpreter (demo companion to werden-formal.tex).

Coverage: lexer/parser with procedures, bounded if/foreach, WSR queries,
alternatives, extended revise, whitelisted macros, migrations,
ToolReg from toolreg.json, budgets, idempotency, OCC begin/commit transactions,
canonical serialization and hashing, snapshot/restore, deterministic replay,
compaction, payload hashing, seeded rand, matrix surface.

Run:  py -3 src/werden.py
"""
import copy
import hashlib
import hmac
import json
import os
import random
import re
import sys
import tempfile
import time
from pathlib import Path

MODE = {"Expressive": "E", "Cognitive": "C", "Executable": "X"}
GRADE = {"E": 0, "C": 1, "X": 2}

_here = Path(__file__).resolve().parents[1]
try:
    _reg = json.loads((_here / "toolreg.json").read_text(encoding="utf-8"))
    TOOLS = set(_reg["tools"])
    PROFILE = _reg["profiles"]["demo"]
    PROFILES = _reg["profiles"]
    TOOL_COSTS = {name: t.get("cost", {"steps": 1, "tokens": 1, "writes": 1}) for name, t in _reg["tools"].items()}
    TOOL_EFFECTS = {name: t.get("effect", {"kind": "unknown"}) for name, t in _reg["tools"].items()}
    MIGRATION_OPS = _reg.get("migrations", {})
except Exception:
    TOOLS = {"write_rel", "publish_schema", "register_node", "route_packet",
             "reject_packet", "commit_verdict", "register_candidate",
             "commit_revision", "migrate_schema"}
    PROFILE = {"steps": 100, "tokens": 1000, "writes": 50}
    PROFILES = {"demo": PROFILE, "strict": {"steps": 10, "tokens": 200, "writes": 5},
                "batch": {"steps": 10000, "tokens": 100000, "writes": 1000}}
    TOOL_COSTS = {t: {"steps": 1, "tokens": 6, "writes": 1} for t in TOOLS}
    TOOL_EFFECTS = {t: {"kind": "unknown"} for t in TOOLS}
    MIGRATION_OPS = {}

REL = {"capital_of": ("ENTITY", "ENTITY"), "located_in": ("ENTITY", "STATE"),
       "packet": ("ENTITY", "ENTITY"), "knows": ("ENTITY", "ENTITY"),
       "observes": ("ENTITY", "ENTITY")}


# ---------------------------------------------------------------- lexer/parser

def tokenize(s):
    toks, i = [], 0
    while i < len(s):
        if s[i].isspace():
            i += 1
            continue
        if s.startswith("//", i):
            j = s.find("\n", i)
            i = len(s) if j < 0 else j + 1
            continue
        m = re.match(r'"[^"]*"|[A-Za-z_][A-Za-z0-9_]*|\d+|[();,:=]', s[i:])
        if not m:
            raise ValueError(f"LEX_ERROR at {i}: {s[i]!r}")
        toks.append(m.group(0))
        i += len(m.group(0))
    return toks


class Parser:
    def __init__(self, toks):
        self.toks, self.pos = toks, 0

    def peek(self):
        return self.toks[self.pos] if self.pos < len(self.toks) else None

    def eat(self, x=None):
        if self.pos >= len(self.toks):
            raise ValueError("unexpected EOF")
        t = self.toks[self.pos]
        if x is not None and t != x:
            raise ValueError(f"expected {x!r}, got {t!r}")
        self.pos += 1
        return t

    def arg(self):
        if self.peek() and self.pos + 1 < len(self.toks) and self.toks[self.pos + 1] == ":":
            v = self.eat(); self.eat(":"); ty = self.eat()
            return ("typed", v, ty)
        if self.peek() and self.pos + 1 < len(self.toks) and self.toks[self.pos + 1] == "(":
            return self.primary()
        return self.eat()

    def primary(self):
        if self.peek() == "(":
            self.eat("(")
            e = self.expr()
            self.eat(")")
            return e
        name = self.eat()
        self.eat("(")
        if name == "seq":
            e = self.expr()
            self.eat(")")
            return e
        args = []
        if self.peek() != ")":
            while True:
                args.append(self.arg())
                if self.peek() == ",":
                    self.eat(",")
                    continue
                break
        self.eat(")")
        if name == "assert":
            typed = args[0]
            return ("assert", typed[1], typed[2], args[1] if len(args) > 1 else "manual")
        if name == "hyp":
            a = args[0]
            return ("hyp", a[1], a[2]) if a[0] == "assert" else ("hyp", *args)
        return (name, *args)

    def expr(self):
        left = self.primary()
        while self.peek() == ";":
            self.eat(";")
            if self.peek() in (None, "mode", "def"):
                break
            left = ("seq", left, self.primary())
        return left


def parse_program(text):
    """Return (segments, procs): segments=[(mode, expr)], procs={name:(params, body)}."""
    p = Parser(tokenize(text))
    segments, procs, mode = [], {}, "E"
    while p.peek() is not None:
        if p.peek() == "mode":
            p.eat("mode")
            mode = MODE[p.eat()]
            continue
        if p.peek() == "def":
            p.eat("def")
            name = p.eat()
            p.eat("(")
            params = []
            if p.peek() != ")":
                while True:
                    if p.pos + 2 < len(p.toks) and p.toks[p.pos + 1] == ":":
                        v = p.eat(); p.eat(":"); ty = p.eat()
                        params.append(("typed", v, ty))
                    else:
                        params.append(p.eat())
                    if p.peek() == ",":
                        p.eat(",")
                        continue
                    break
            p.eat(")")
            p.eat("=")
            procs[name] = (params, p.expr())
            continue
        if p.peek() == "module":
            p.eat("module")
            mod = p.eat()
            p.eat("=")
            body_segs_events = []
            while p.peek() is not None and p.peek() not in ("mode", "module"):
                sub_name = p.eat("def") if p.peek() == "def" else None
                if sub_name is None:
                    break
                pname = p.eat()
                p.eat("(")
                params = []
                if p.peek() != ")":
                    while True:
                        if p.pos + 2 < len(p.toks) and p.toks[p.pos + 1] == ":":
                            v = p.eat(); p.eat(":"); ty = p.eat()
                            params.append(("typed", v, ty))
                        else:
                            params.append(p.eat())
                        if p.peek() == ",":
                            p.eat(",")
                            continue
                        break
                p.eat(")")
                p.eat("=")
                procs[f"{mod}.{pname}"] = (params, p.expr())
            continue
        segments.append((mode, p.expr()))
    return segments, procs


MACROS = {
    "guarded_write": lambda key: ("seq", ("obs", "capital_of"),
                                  ("act", "write_rel", "paris", "france", "capital_of")),
    "observe_country": lambda _k: ("seq", ("obs", "capital_of"), ("ask", "nodes")),
}


def expand_macro(e):
    name = e[1]
    if name not in MACROS:
        raise ValueError("MACRO_FORBIDDEN")
    return MACROS[name](e[2] if len(e) > 2 else "macro")


def subst(e, bind):
    if isinstance(e, str):
        return bind.get(e, e)
    if isinstance(e, tuple):
        return tuple(subst(x, bind) for x in e)
    if isinstance(e, list):
        return [subst(x, bind) for x in e]
    return e


def grade(e, procs=None, seen=()):
    procs = procs or {}
    tag = e[0]
    if tag in ("obs", "ask", "rand", "select", "exists", "count", "join", "join2", "join3", "project", "agg_group", "path", "ctx_join", "select_obj", "diff", "not", "intersect", "antijoin"):
        return 0
    if tag in ("hyp", "relate", "retract_hyp", "split_ctx", "merge_ctx",
               "branch", "merge_alt", "compact", "log_payload", "set_ctx"):
        return 1
    if tag in ("act", "commit_revision", "grant", "begin_tx", "commit_tx", "rollback_tx", "migrate_dryrun", "migrate_rollback"):
        return 2
    if tag == "seq":
        return max(grade(e[1], procs, seen), grade(e[2], procs, seen))
    if tag == "if":
        return max(grade(e[2], procs, seen), grade(e[3], procs, seen))
    if tag == "foreach":
        return max(1, grade(e[3], procs, seen))
    if tag == "cancel_after":
        return grade(e[2], procs, seen)
    if tag == "call":
        name = e[1]
        if name in seen or name not in procs:
            return 2
        return grade(procs[name][1], procs, seen + (name,))
    if tag == "macro":
        try:
            return grade(expand_macro(e), procs, seen)
        except ValueError:
            return 2
    raise ValueError(tag)


def surface_insert(surf, tokens):
    surf["pending"].extend(tokens)
    return surf


def surface_drop(surf):
    surf["pending"] = []
    return surf


def surface_commit(surf, mode, st, procs=None):
    """commit_row: surface row -> parse -> typecheck/budget -> eval."""
    text = " ".join(surf["pending"])
    try:
        expr = Parser(tokenize(text)).expr()
    except Exception:
        surf["last_error"] = "PARSE_ERROR"
        return surf, st, None, "PARSE_ERROR"
    st2, err = apply_segment(expr, mode, procs or {}, st)
    if err:
        surf["last_error"] = err
        return surf, st2, None, err
    surf.setdefault("history", []).append(text)
    surf["pending"] = []
    surf["last_error"] = None
    return surf, st2, None, None


def _fix_state_data(d):
    out = dict(d)
    if isinstance(out.get("nodes"), dict):
        out["nodes"] = {k: tuple(v) for k, v in out["nodes"].items()}
    for kk in ("edges", "pending"):
        if isinstance(out.get(kk), list):
            out[kk] = {tuple(x) for x in out[kk]}
    if isinstance(out.get("_tx_stack"), list):
        fixed = []
        for fr in out["_tx_stack"]:
            fr2 = dict(fr)
            if isinstance(fr2.get("snap"), dict):
                fr2["snap"] = _fix_state_data(fr2["snap"])
            fixed.append(fr2)
        out["_tx_stack"] = fixed
    return out


def _save_full(st, path):
    Path(path).write_text(json.dumps(_canon(st), sort_keys=True, ensure_ascii=False), encoding="utf-8")


def _load_full(path):
    return _fix_state_data(json.loads(Path(path).read_text(encoding="utf-8")))


def count_steps(e, procs=None, seen=()):
    procs = procs or {}
    tag = e[0]
    if tag == "seq":
        return count_steps(e[1], procs, seen) + count_steps(e[2], procs, seen)
    if tag == "if":
        return 1 + max(count_steps(e[2], procs, seen), count_steps(e[3], procs, seen))
    if tag == "foreach":
        return 1 + 10 * count_steps(e[3], procs, seen)
    if tag == "call" and e[1] in procs and e[1] not in seen:
        return count_steps(procs[e[1]][1], procs, seen + (e[1],))
    if tag == "macro":
        try:
            return count_steps(expand_macro(e), procs, seen)
        except ValueError:
            return 1
    if tag == "cancel_after":
        return count_steps(e[2], procs, seen)
    return 1


def _tc_query(q, types):
    if not isinstance(q, tuple):
        return True, types
    if q[0] in ("select", "exists") and len(q) > 1 and isinstance(q[1], tuple):
        return q[1][1] in ("node", "status", "type", "rel"), types
    if q[0] == "count":
        return _tc_query(q[1], types)
    if q[0] == "join":
        return True, types
    return True, types


def typecheck_expr(e, types, procs=None, seen=()):
    """Static check before eval. Return (ok, code, types_out)."""
    procs = procs or {}
    tag = e[0]
    if tag == "select_obj":
        return True, "", types
    if tag == "obs":
        return (e[1] in REL), ("UNKNOWN_REL" if e[1] not in REL else ""), types
    if tag == "ask":
        ok, _ = _tc_query(e[1], types) if isinstance(e[1], tuple) else (True, types)
        return ok, ("" if ok else "BAD_QUERY"), types
    if tag in ("select", "exists", "count"):
        ok, _ = _tc_query(e, types)
        return ok, ("" if ok else "BAD_QUERY"), types
    if tag == "hyp":
        if e[1] in types:
            return False, "DUP_ID", types
        return True, "", {**types, e[1]: e[2]}
    if tag == "relate":
        _, u, v, r = e
        if r not in REL:
            return False, "UNKNOWN_REL", types
        ok = types.get(u) == REL[r][0] and types.get(v) == REL[r][1]
        return ok, ("" if ok else "TYPE_MISMATCH"), types
    if tag == "retract_hyp":
        return (e[1] in types), ("" if e[1] in types else "UNKNOWN_ID"), types
    if tag in ("split_ctx", "merge_ctx", "branch", "compact", "log_payload", "rand", "set_ctx"):
        return True, "", types
    if tag == "merge_alt":
        return True, "", types
    if tag == "act":
        ok = e[1] in TOOLS
        return ok, ("" if ok else "UNKNOWN_TOOL"), types
    if tag == "commit_revision":
        return True, "", types
    if tag == "grant":
        ok = e[1] in TOOLS
        return ok, ("" if ok else "UNKNOWN_TOOL"), types
    if tag in ("begin_tx", "commit_tx", "rollback_tx", "migrate_dryrun", "migrate_rollback"):
        return True, "", types
    if tag == "seq":
        ok1, c1, t1 = typecheck_expr(e[1], types, procs, seen)
        if not ok1:
            return False, c1, types
        return typecheck_expr(e[2], t1, procs, seen)
    if tag == "if":
        okc, _ = _tc_query(e[1], types)
        if not okc:
            return False, "BAD_QUERY", types
        ok1, c1, _ = typecheck_expr(e[2], types, procs, seen)
        if not ok1:
            return False, c1, types
        ok2, c2, _ = typecheck_expr(e[3], types, procs, seen)
        return ok2, c2, types
    if tag == "foreach":
        okq, _ = _tc_query(e[2], types)
        if not okq:
            return False, "BAD_QUERY", types
        okb, cb, _ = typecheck_expr(e[3], {**types, e[1]: "ENTITY"}, procs, seen)
        return okb, cb, types
    if tag == "call":
        name = e[1]
        if name in seen or name not in procs:
            return False, "PROC_ERROR", types
        params, body = procs[name]
        if len(e) - 2 != len(params):
            return False, "ARITY", types
        bt = dict(types)
        for prm, arg in zip(params, e[2:]):
            pname = prm[1] if isinstance(prm, tuple) else prm
            ptype = prm[2] if isinstance(prm, tuple) and len(prm) > 2 else None
            bt[pname] = ptype or types.get(str(arg), "ENTITY")
        okb, cb, _ = typecheck_expr(body, bt, procs, seen + (name,))
        return okb, cb, types
    if tag == "macro":
        try:
            expanded = expand_macro(e)
        except ValueError:
            return False, "MACRO_FORBIDDEN", types
        return typecheck_expr(expanded, types, procs, seen)
    if tag == "cancel_after":
        return typecheck_expr(e[2], types, procs, seen)
    return False, f"UNKNOWN_TAG:{tag}", types


def typecheck_segment(e, st, procs, mode):
    types0 = {k: v[0] for k, v in st["nodes"].items()}
    ok, code, _ = typecheck_expr(e, types0, procs)
    if not ok:
        return False, code or "TYPE_ERROR"
    if grade(e, procs) > GRADE[mode]:
        return False, "MODE_ERROR"
    return True, ""


def count_costs(e, procs=None, seen=()):
    procs = procs or {}
    tag = e[0]
    if tag == "seq":
        a = count_costs(e[1], procs, seen); b = count_costs(e[2], procs, seen)
        return {k: a[k] + b[k] for k in a}
    if tag == "if":
        c = count_costs(e[2], procs, seen); d = count_costs(e[3], procs, seen)
        return {k: 1 + max(c[k], d[k]) for k in c}
    if tag == "foreach":
        c = count_costs(e[3], procs, seen)
        return {k: 1 + 10 * c[k] for k in c}
    if tag == "call" and e[1] in procs and e[1] not in seen:
        return count_costs(procs[e[1]][1], procs, seen + (e[1],))
    if tag == "macro":
        try:
            return count_costs(expand_macro(e), procs, seen)
        except ValueError:
            return {"steps": 1, "tokens": 1, "writes": 0}
    if tag == "cancel_after":
        return count_costs(e[2], procs, seen)
    if tag == "act":
        base = dict(TOOL_COSTS.get(e[1], {"steps": 1, "tokens": 6, "writes": 1}))
        return {k: base.get(k, 0) for k in ("steps", "tokens", "writes")}
    if tag == "commit_revision":
        base = dict(TOOL_COSTS.get("commit_revision", {"steps": 3, "tokens": 16, "writes": 1}))
        return {k: base.get(k, 0) for k in ("steps", "tokens", "writes")}
    writes = 1 if tag in ("hyp", "relate", "retract_hyp", "split_ctx", "merge_ctx",
                          "branch", "merge_alt", "grant", "compact") else 0
    return {"steps": 1, "tokens": 1, "writes": writes}


# ---------------------------------------------------------------- canonical state / persistence

def _canon(x):
    if isinstance(x, dict):
        return {k: _canon(x[k]) for k in sorted(x)}
    if isinstance(x, (set, frozenset)):
        return sorted((_canon(v) for v in x), key=repr)
    if isinstance(x, (list, tuple)):
        return [_canon(v) for v in x]
    return x


def canonical_bytes(st):
    payload = {k: v for k, v in st.items() if k not in ("snapshot_hash", "_tx", "_tx_stack")}
    return json.dumps(_canon(payload), sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def state_hash(st):
    return hashlib.sha256(canonical_bytes(st)).hexdigest()


def save_snapshot(st, path):
    Path(path).write_bytes(canonical_bytes(st))


def load_snapshot(path):
    data = json.loads(Path(path).read_bytes().decode("utf-8"))
    data["nodes"] = {k: tuple(v) for k, v in data["nodes"].items()}
    data["edges"] = {tuple(x) for x in data["edges"]}
    data["pending"] = {tuple(x) for x in data["pending"]}
    return data


def _ast_json(x):
    if isinstance(x, tuple):
        return [_ast_json(v) for v in x]
    if isinstance(x, list):
        return [_ast_json(v) for v in x]
    if isinstance(x, dict):
        return {k: _ast_json(v) for k, v in x.items()}
    return x


def _json_ast(x):
    if isinstance(x, list):
        return tuple(_json_ast(v) for v in x)
    return x


def _procs_json(procs):
    return {name: [list(params), _ast_json(body)] for name, (params, body) in (procs or {}).items()}


def _procs_from_json(data):
    return {name: (list(v[0]), _json_ast(v[1])) for name, v in (data or {}).items()}


def _record_hash(rec, key=""):
    payload = {k: v for k, v in rec.items() if k != "hash"}
    raw = json.dumps(_canon(payload), sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    if key:
        return hmac.new(key.encode("utf-8"), raw, hashlib.sha256).hexdigest()
    return hashlib.sha256(raw).hexdigest()


def wal_append_segment(path, mode, expr, procs, before_hash, after_hash, error="", key=""):
    path = Path(path)
    prev, seq = "GENESIS", 0
    if path.exists() and path.stat().st_size:
        lines = path.read_text(encoding="utf-8").splitlines()
        last = json.loads(lines[-1])
        prev, seq = last["hash"], int(last["seq"]) + 1
    rec = {"seq": seq, "prev": prev, "mode": mode, "expr": _ast_json(expr),
           "procs": _procs_json(procs), "before": before_hash, "after": after_hash, "error": error,
           "signed": bool(key)}
    rec["hash"] = _record_hash(rec, key)
    with path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(rec, sort_keys=True, ensure_ascii=False) + "\n")
    return rec


def wal_verify(path, key=""):
    prev = "GENESIS"
    lines = Path(path).read_text(encoding="utf-8").splitlines()
    for idx, line in enumerate(lines):
        rec = json.loads(line)
        if rec.get("seq") != idx or rec.get("prev") != prev:
            return False
        if rec.get("signed") and not key:
            return False
        if rec.get("hash") != _record_hash(rec, key if rec.get("signed") else ""):
            return False
        prev = rec["hash"]
    return True


def wal_replay(path, initial, key=""):
    if not wal_verify(path, key):
        raise ValueError("WAL_CHAIN_BROKEN")
    st = copy.deepcopy(initial)
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        rec = json.loads(line)
        procs = _procs_from_json(rec.get("procs", {}))
        st, _ = apply_segment(_json_ast(rec["expr"]), rec["mode"], procs, st)
        if state_hash(st) != rec["after"]:
            raise ValueError("WAL_REPLAY_MISMATCH")
    return st


def core_hash(st):
    keys = ("nodes", "edges", "pending", "key", "schema", "schema_fields",
            "schema_relations", "schema_types", "packets", "node_ctx")
    payload = {k: st.get(k) for k in keys}
    raw = json.dumps(_canon(payload), sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()[:16]


def _affected(before, after):
    channels, objects = set(), set()
    if before.get("nodes") != after.get("nodes"):
        channels.add("NODES")
        objects |= set(before.get("nodes", {})) ^ set(after.get("nodes", {}))
        objects |= {k for k in before.get("nodes", {}) if before["nodes"].get(k) != after.get("nodes", {}).get(k)}
    if before.get("edges") != after.get("edges"):
        channels.add("RELATIONS")
        for x in set(before.get("edges", set())) ^ set(after.get("edges", set())):
            objects.update(x[:2])
    if before.get("pending") != after.get("pending") or before.get("node_ctx") != after.get("node_ctx"):
        channels.add("CONTEXTS")
    if before.get("key") != after.get("key"):
        channels.add("KEY")
    if before.get("packets") != after.get("packets") or before.get("schema") != after.get("schema"):
        channels.add("SIP")
    if before.get("caps") != after.get("caps") or before.get("p") != after.get("p"):
        channels.add("POLICY")
    channels.add("EVENTS")
    return sorted(channels), sorted(objects)


def make_event(before, after, expr, err, dejavu=False):
    seq = after.get("event_seq", 0)
    channels, objects = _affected(before, after)
    tag = expr[0] if isinstance(expr, tuple) and expr else "segment"
    if dejavu:
        etype, hint = "DEJAVU_MATCH", "DEJAVU"
    elif err and ("ROLLBACK" in err or err == "CONFLICT" or "ROLLBACK" in " ".join(after.get("log", [])[-3:])):
        etype, hint = "ROLLBACK", "AFTERIMAGE"
    elif err:
        etype, hint = "ERROR", "GLITCH"
    elif tag == "commit_revision":
        etype, hint = "REVISED", "REALITY_SHIFT"
    elif before.get("key") != after.get("key"):
        etype, hint = "KEY_CHANGED", "KEY_SHIFT"
    elif tag in ("split_ctx", "merge_ctx"):
        etype, hint = "CONTEXT_CHANGED", "SPLIT_REALITY"
    elif tag == "migrate_schema" or (tag == "act" and len(expr) > 1 and expr[1] == "migrate_schema"):
        etype, hint = "MIGRATED", "REALITY_SHIFT"
    else:
        etype, hint = "APPLIED", "MATRIX_RAIN"
    ctx = None
    pend = sorted(after.get("pending", []))
    if pend:
        ctx = pend[-1][1] if isinstance(pend[-1], tuple) and len(pend[-1]) > 1 else None
    return {
        "event_id": f"E{seq}",
        "event_type": etype,
        "timestamp": seq,
        "state_before": core_hash(before),
        "state_after": core_hash(after),
        "affected_channels": channels,
        "affected_objects": objects,
        "context_id": ctx,
        "key_before": list(before.get("key", ())),
        "key_after": list(after.get("key", ())),
        "cause": err or tag,
        "evidence_refs": objects + [core_hash(before)],
        "visual_hint": hint,
    }


def semantic_diff(a, b):
    na, nb = a.get("nodes", {}), b.get("nodes", {})
    ea, eb = set(a.get("edges", set())), set(b.get("edges", set()))
    def pairs(k):
        return sum(1 for i in range(len(k)) for j in range(len(k))
                   if (k[i] == k[j]) != (a["key"][i] == a["key"][j])) if len(k) == len(a.get("key", ())) else -1
    return {
        "nodes_added": sorted(set(nb) - set(na)),
        "nodes_removed": sorted(set(na) - set(nb)),
        "nodes_changed": sorted(k for k in set(na) & set(nb) if na[k] != nb[k]),
        "edges_added": sorted([list(x) for x in eb - ea]),
        "edges_removed": sorted([list(x) for x in ea - eb]),
        "key_pairs_changed": pairs(b.get("key", ())),
    }


def inspector(st, obj):
    node = st.get("nodes", {}).get(obj)
    if node is None:
        return {"id": obj, "found": False}
    return {
        "id": obj, "found": True, "type": node[0], "status": node[1],
        "context": st.get("node_ctx", {}).get(obj),
        "selected": st.get("selected") == obj,
        "schema": st.get("schema"), "key": list(st.get("key", ())),
        "events": [e["event_id"] for e in st.get("events", []) if obj in e.get("affected_objects", [])],
    }


def _append_event(before, after, expr, err):
    hist = list(before.get("core_history") or [core_hash(before)])
    after_core = core_hash(after)
    dejavu = after_core in hist and after_core != core_hash(before)
    evt = make_event(before, after, expr, err, dejavu=dejavu)
    after.setdefault("events", []).append(evt)
    after["event_seq"] = before.get("event_seq", 0) + 1
    if after_core not in hist:
        hist.append(after_core)
    after["core_history"] = hist
    return after


def apply_segment(expr, mode, procs, st, profile="demo"):
    """Typecheck -> budget -> eval -> SemanticEvent. Return (state, error_code)."""
    ok, code = typecheck_segment(expr, st, procs, mode)
    if not ok:
        s = copy.deepcopy(st); s["log"].append(f"TYPE_ERROR:{code}")
        return _append_event(st, s, expr, f"TYPE_ERROR:{code}"), f"TYPE_ERROR:{code}"
    prof = PROFILES.get(profile, PROFILE)
    costs = count_costs(expr, procs)
    if any(costs[k] > prof.get(k, 0) for k in ("steps", "tokens", "writes")):
        s = copy.deepcopy(st); s["log"].append("RESOURCE_EXHAUSTED")
        return _append_event(st, s, expr, "RESOURCE_EXHAUSTED"), "RESOURCE_EXHAUSTED"
    s = copy.deepcopy(st)
    s["_step"] = s.get("_step", 0) + costs["steps"]
    nxt, _, err = ev(expr, s, mode, procs)
    return _append_event(st, nxt, expr, err or ""), (err or "")


def wal_run_segments(segments, procs, st, wal_path, profile="demo", key=""):
    for mode, expr in segments:
        before = state_hash(st)
        st, err = apply_segment(expr, mode, procs, st, profile)
        wal_append_segment(wal_path, mode, expr, procs, before, state_hash(st), err, key)
    return st


def base_state():
    return {
        "nodes": {"france": ("ENTITY", "conf")},
        "edges": set(),
        "pending": set(),
        "packets": {},
        "node_ctx": {"france": "main"},
        "schema": "SIP.v1",
        "schema_fields": {"packet": ["msg_id"]},
        "schema_relations": {"capital_of": ["ENTITY", "ENTITY"], "located_in": ["ENTITY", "STATE"]},
        "schema_types": {},
        "key": (0, 1, 1, 1),
        "defect": 0,
        "meta": True,
        "p": {t: True for t in TOOLS},
        "caps": {t: 10 ** 9 for t in TOOLS},
        "idem": {},
        "log": [],
        "version": 0,
        "_step": 0,
        "_tx": None,
        "_tx_stack": [],
        "alts": {},
        "candidates": {},
        "evidence": {},
        "explanations": [],
        "revise_delta": -1.0,
        "events": [],
        "event_seq": 0,
        "core_history": [],
        "selected": None,
    }


def apply_migration_ops(fields, relations, types, nodes, edges, ops):
    """Structural migration ops: fields, relations, field types, and graph data."""
    out_f = {k: list(v) for k, v in fields.items()}
    out_r = {k: list(v) for k, v in relations.items()}
    out_t = dict(types)
    out_n = {k: tuple(v) for k, v in nodes.items()}
    out_e = set(edges)
    for op in ops:
        kind = op["op"]
        if kind in ("add_field", "drop_field", "rename_field"):
            table = out_f.setdefault(op["table"], [])
            if kind == "add_field" and op["field"] not in table:
                table.append(op["field"])
            elif kind == "drop_field" and op["field"] in table:
                table.remove(op["field"])
            elif kind == "rename_field" and op["from"] in table:
                table[table.index(op["from"])] = op["to"]
        elif kind == "add_relation":
            out_r[op["relation"]] = [op["from"], op["to"]]
        elif kind == "rename_relation":
            if op["from"] in out_r:
                out_r[op["to"]] = out_r.pop(op["from"])
            out_e = {(u, v, op["to"] if r == op["from"] else r, s) for (u, v, r, s) in out_e}
        elif kind == "drop_relation":
            out_r.pop(op["relation"], None)
            out_e = {x for x in out_e if x[2] != op["relation"]}
        elif kind == "rename_type":
            out_n = {k: (op["to"] if v[0] == op["from"] else v[0], v[1]) for k, v in out_n.items()}
        elif kind == "set_field_type":
            out_t[f"{op['table']}.{op['field']}"] = op["type"]
        elif kind == "add_edge":
            u, v, r, s = op["edge"]
            if u in out_n and v in out_n:
                out_e.add((u, v, r, s))
        elif kind == "drop_edges_by_status":
            out_e = {x for x in out_e if x[3] != op["status"]}
        elif kind == "split_node":
            src = op["node"]
            if src in out_n:
                val = out_n.pop(src)
                new_edges = set()
                for (u, v, r, s) in out_e:
                    targets_u = list(op["into"]) if u == src else [u]
                    targets_v = list(op["into"]) if v == src else [v]
                    for nu in targets_u:
                        for nv in targets_v:
                            new_edges.add((nu, nv, r, s))
                out_e = new_edges
                for nn in op["into"]:
                    out_n[nn] = val
        elif kind == "merge_nodes":
            into = op["into"]
            sources = list(op["from"])
            if into not in out_n and sources:
                out_n[into] = out_n.get(sources[0], ("ENTITY", "conf"))
            remap = {src: into for src in sources}
            out_e = {(remap.get(u, u), remap.get(v, v), r, s) for (u, v, r, s) in out_e}
            for src in sources:
                if src != into:
                    out_n.pop(src, None)
        elif kind == "set_edge_status":
            out_e = {(u, v, r, op["to"] if (r == op["relation"] and s == op["from"]) else s)
                     for (u, v, r, s) in out_e}
        else:
            raise ValueError(f"unknown migration op: {kind}")
    return out_f, out_r, out_t, out_n, out_e


def _bump(s):
    s["version"] = s.get("version", 0) + 1
    stack = s.get("_tx_stack") or []
    if stack:
        stack[-1]["own_writes"] = stack[-1].get("own_writes", 0) + 1
    return s


def _core_snapshot(st):
    return {k: copy.deepcopy(st[k]) for k in ("nodes", "edges", "pending", "key", "schema", "schema_fields", "schema_relations", "schema_types", "version") if k in st}


def eval_query(q, st):
    if not isinstance(q, tuple):
        return q
    tag = q[0]
    if tag == "exists":
        kind, val = q[1][1], q[1][2]
        if kind == "node":
            return val in st["nodes"]
        if kind == "status":
            return any(v[1] == val for v in st["nodes"].values())
        if kind == "type":
            return any(v[0] == val for v in st["nodes"].values())
        if kind == "rel":
            return any(x[2] == val for x in st["edges"])
        return False
    if tag == "select":
        kind, val = q[1][1], q[1][2]
        if kind == "status":
            return sorted(k for k, v in st["nodes"].items() if v[1] == val)
        if kind == "type":
            return sorted(k for k, v in st["nodes"].items() if v[0] == val)
        if kind == "node":
            return [val] if val in st["nodes"] else []
        return []
    def _edge_ok(x, filters):
        u, v, r, s = x
        for f in filters:
            if not (isinstance(f, tuple) and f and f[0] == "typed"):
                continue
            kind, val = f[1], f[2]
            if kind == "status" and s != val:
                return False
            if kind == "type" and val not in (st["nodes"].get(u, (None,))[0], st["nodes"].get(v, (None,))[0]):
                return False
            if kind == "node" and val not in (u, v):
                return False
            if kind == "rel" and r != val:
                return False
            if kind == "ctx" and not (st.get("node_ctx", {}).get(u) == val
                                      and st.get("node_ctx", {}).get(v) == val):
                return False
        return True
    def _relname(x):
        return x[2] if isinstance(x, tuple) else x
    if tag == "join":
        rel = _relname(q[1])
        filters = [a for a in q[2:] if isinstance(a, tuple)]
        return sorted({(x[0], x[1]) for x in st["edges"] if x[2] == rel and _edge_ok(x, filters)})
    if tag in ("join2", "join3"):
        n_hops = 2 if tag == "join2" else 3
        rels = [_relname(q[i]) for i in range(1, 1 + n_hops)]
        filters = [a for a in q[1 + n_hops:] if isinstance(a, tuple)]
        paths = [(x[0], x[1]) for x in st["edges"] if x[2] == rels[0] and _edge_ok(x, filters)]
        for rel in rels[1:]:
            nxt = {}
            for x in st["edges"]:
                if x[2] == rel and _edge_ok(x, filters):
                    nxt.setdefault(x[0], []).append(x[1])
            paths = [(p[0], c) if len(p) == 2 else (*p, c)
                     for p in paths for c in nxt.get(p[-1], [])]
        return sorted(set(paths))
    if tag == "project":
        rows = eval_query(q[1], st)
        idxs = [int(a) for a in q[2:] if str(a).isdigit()] or [0]
        if len(idxs) == 1:
            i = idxs[0]
            return sorted({p[i] for p in rows if isinstance(p, (tuple, list)) and len(p) > i})
        return sorted({tuple(p[i] for i in idxs) for p in rows
                       if isinstance(p, (tuple, list)) and all(len(p) > i for i in idxs)})
    if tag == "agg_group":
        rows = eval_query(q[1], st)
        idx = int(q[2]) if len(q) > 2 and str(q[2]).isdigit() else 0
        counts = {}
        for p in rows:
            if isinstance(p, (tuple, list)) and len(p) > idx:
                counts[p[idx]] = counts.get(p[idx], 0) + 1
        return [[k, counts[k]] for k in sorted(counts)]
    if tag == "ctx_join":
        rel = _relname(q[1])
        ctx = q[2][2] if len(q) > 2 and isinstance(q[2], tuple) else "main"
        return sorted({(x[0], x[1]) for x in st["edges"] if x[2] == rel
                       and st.get("node_ctx", {}).get(x[0]) == ctx
                       and st.get("node_ctx", {}).get(x[1]) == ctx})
    if tag == "path":
        rel = _relname(q[1])
        maxlen = int(q[2]) if len(q) > 2 and str(q[2]).isdigit() else 3
        filters = [a for a in q[3:] if isinstance(a, tuple)]
        adj = {}
        for x in st["edges"]:
            if x[2] == rel and _edge_ok(x, filters):
                adj.setdefault(x[0], []).append(x[1])
        out = set()
        for src in sorted(adj):
            frontier = {src}
            for dist in range(1, maxlen + 1):
                nxt = set()
                for node in frontier:
                    for dst in adj.get(node, []):
                        out.add((src, dst, dist))
                        nxt.add(dst)
                frontier = nxt
                if not frontier:
                    break
        return sorted(out)
    if tag == "intersect":
        a = eval_query(q[1], st); b = eval_query(q[2], st) if len(q) > 2 else []
        try:
            return sorted(set(a) & set(b))
        except TypeError:
            return sorted([x for x in a if x in b])
    if tag == "antijoin":
        left = eval_query(q[1], st)
        right = eval_query(q[2], st) if len(q) > 2 else []
        blocked = {p[0] for p in right if isinstance(p, (tuple, list)) and p}
        return [p for p in left if not (isinstance(p, (tuple, list)) and p and p[0] in blocked)]
    if tag == "diff":
        a = eval_query(q[1], st)
        b = eval_query(q[2], st) if len(q) > 2 else []
        try:
            return sorted(set(a) - set(b))
        except TypeError:
            return [x for x in a if x not in b]
    if tag == "not":
        return not eval_query(q[1], st)
    if tag == "count":
        r = eval_query(q[1], st)
        return len(r) if isinstance(r, list) else (1 if r else 0)
    return q[-1]


# ---------------------------------------------------------------- semantics

def _sip_http(s, pid, to, verdict, eff, dirs):
    """HTTP branch of the SIP adapter: POST to the local server from sip_server.py."""
    import urllib.error
    import urllib.request
    base = dirs["url"].rstrip("/")
    if to == "routed":
        packet = {"msg_id": pid, "schema": s.get("schema", "SIP.v1"), "payload_type": "raw"}
        inbox = dirs.get("inbox")
        if inbox:
            src = Path(inbox) / f"{pid}.json"
            if not src.exists():
                s["log"].append(f"SIP_PACKET_NOT_FOUND:{pid}")
                return s, None, "SIP_PACKET_NOT_FOUND"
            packet = json.loads(src.read_text(encoding="utf-8"))
        payload = {"packet": packet, "expected_schema": s.get("schema", "SIP.v1")}
        path = "/route"
    elif to == "rejected":
        payload = {"packet_id": pid, "code": verdict or "REJECTED"}
        path = "/reject"
    else:
        payload = {"packet_id": pid, "verdict": verdict}
        path = "/commit"
    headers = {"Content-Type": "application/json"}
    token = dirs.get("token") or __import__("os").environ.get("WERDEN_SIP_TOKEN", "")
    if token:
        headers["X-WERDEN-Token"] = token
    req = urllib.request.Request(
        base + path,
        data=json.dumps(payload, ensure_ascii=False).encode("utf-8"),
        headers=headers, method="POST")
    ctx = None
    if base.startswith("https://"):
        import ssl as _ssl
        if dirs.get("insecure"):
            ctx = _ssl._create_unverified_context()
        elif dirs.get("cafile"):
            ctx = _ssl.create_default_context(cafile=dirs["cafile"])
        else:
            ctx = _ssl.create_default_context()
    try:
        with urllib.request.urlopen(req, timeout=5, context=ctx) as resp:
            body = json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as ex:
        try:
            code = json.loads(ex.read().decode("utf-8")).get("code", "SIP_HTTP_ERROR")
        except Exception:
            code = "SIP_HTTP_ERROR"
        if code == "SCHEMA_INCOMPATIBLE" or code == "MALFORMED_ENVELOPE":
            s.setdefault("packets", {})[pid] = {"status": "rejected", "verdict": code}
        s["log"].append(f"{code}:{pid}")
        return s, None, code
    status = body.get("status", to)
    s.setdefault("packets", {})[pid] = {"status": status, "verdict": body.get("code", verdict)}
    return s, "ok", None


def _sip_transition(s, a, args, eff):
    """File SIP adapter behind ToolReg. Without configured dirs: local state transition."""
    pid = args[0] if args else "packet"
    to = eff.get("to", "")
    verdict = args[1] if len(args) > 1 and eff.get("verdict_arg") == 1 else ""
    dirs = s.get("sip") or {}
    packets = s.setdefault("packets", {})
    cur = packets.get(pid, {})
    if eff.get("require") and cur.get("status") != eff["require"]:
        s["log"].append(f"PRECONDITION_FAILED:{pid}")
        return s, None, "PRECONDITION_FAILED"
    if dirs.get("url"):
        return _sip_http(s, pid, to, verdict, eff, dirs)
    if dirs:
        inbox = Path(dirs.get("inbox", ""))
        outbox = Path(dirs.get("outbox", ""))
        outbox.mkdir(parents=True, exist_ok=True)
        if to == "routed":
            src = inbox / f"{pid}.json"
            if not src.exists():
                s["log"].append(f"SIP_PACKET_NOT_FOUND:{pid}")
                return s, None, "SIP_PACKET_NOT_FOUND"
            packet = json.loads(src.read_text(encoding="utf-8"))
            if not all(k in packet for k in ("msg_id", "schema", "payload_type")):
                (outbox / f"{pid}.rejected.json").write_text(
                    json.dumps({"packet_id": pid, "code": "MALFORMED_ENVELOPE"}, ensure_ascii=False),
                    encoding="utf-8")
                packets[pid] = {"status": "rejected", "verdict": "MALFORMED_ENVELOPE"}
                s["log"].append(f"MALFORMED_ENVELOPE:{pid}")
                return s, None, "MALFORMED_ENVELOPE"
            if str(packet["schema"]).split(".")[0] != str(s.get("schema", "SIP.v1")).split(".")[0]:
                (outbox / f"{pid}.rejected.json").write_text(
                    json.dumps({"packet_id": pid, "code": "SCHEMA_INCOMPATIBLE"}, ensure_ascii=False),
                    encoding="utf-8")
                packets[pid] = {"status": "rejected", "verdict": "SCHEMA_INCOMPATIBLE"}
                s["log"].append(f"SCHEMA_INCOMPATIBLE:{pid}")
                return s, None, "SCHEMA_INCOMPATIBLE"
            digest = hashlib.sha256(json.dumps(packet, sort_keys=True, ensure_ascii=False).encode("utf-8")).hexdigest()
            (outbox / f"{pid}.routed.json").write_text(
                json.dumps({"packet": packet, "verdict": "ACCEPT", "sha256": digest},
                           ensure_ascii=False, indent=2), encoding="utf-8")
        elif to == "rejected":
            code = verdict or "REJECTED"
            (outbox / f"{pid}.rejected.json").write_text(
                json.dumps({"packet_id": pid, "code": code}, ensure_ascii=False), encoding="utf-8")
            verdict = code
        elif to == "committed":
            if not (outbox / f"{pid}.routed.json").exists():
                s["log"].append(f"PRECONDITION_FAILED:{pid}")
                return s, None, "PRECONDITION_FAILED"
            (outbox / f"{pid}.committed.json").write_text(
                json.dumps({"packet_id": pid, "verdict": verdict or "COMMITTED"}, ensure_ascii=False),
                encoding="utf-8")
    packets[pid] = {"status": to, "verdict": verdict}
    return s, "ok", None


def execute_tool(s, a, e, mode, procs, active):
    """Execute the effect from a ToolReg descriptor. s is already a working copy."""
    eff = TOOL_EFFECTS.get(a, {"kind": "unknown"})
    kind = eff.get("kind", "unknown")
    args = list(e[2:])
    def arg(i, default=""):
        return args[i] if i < len(args) else default
    if kind == "confirm_edge":
        idx = eff.get("arg_indices", [0, 1, 2])
        default = eff.get("default_edge", [])
        def pick(i, d=""):
            pos = i
            return args[pos] if pos < len(args) else d
        if len(args) >= 3:
            u, v, r = pick(idx[0]), pick(idx[1]), pick(idx[2])
            status = default[3] if len(default) > 3 else "conf"
        elif len(default) == 4:
            u, v, r, status = default
        else:
            s["log"].append("TOOL_ARG_ERROR:confirm_edge")
            return s, None, "TOOL_ARG_ERROR"
        if eff.get("promote") == "source" and u in s["nodes"]:
            s["nodes"][u] = (s["nodes"][u][0], "conf")
        s["edges"].add((u, v, r, status))
        return s, "ok", None
    if kind == "upsert_node":
        node = arg(int(eff.get("arg_index", 0)), "node")
        ty = args[1] if len(args) > 1 else eff.get("type", "ENTITY")
        s["nodes"][node] = (ty, eff.get("status", "conf"))
        return s, "ok", None
    if kind == "sip_packet":
        return _sip_transition(s, a, args, eff)
    if kind == "packet_transition":
        pid = arg(int(eff.get("arg_index", 0)), "packet")
        packets = s.setdefault("packets", {})
        cur = packets.get(pid, {})
        if eff.get("require") and cur.get("status") != eff["require"]:
            s["log"].append(f"PRECONDITION_FAILED:{pid}")
            return s, None, "PRECONDITION_FAILED"
        verdict = arg(int(eff["verdict_arg"]), eff.get("to", "")) if "verdict_arg" in eff else ""
        packets[pid] = {"status": eff.get("to", ""), "verdict": verdict}
        return s, "ok", None
    if kind == "pending_add":
        s["pending"].add((a, arg(int(eff.get("arg_index", 0)), "packet")))
        return s, "ok", None
    if kind == "set_schema":
        if s["defect"] > 0 or not s["meta"]:
            s["log"].append("PUBLISH_DENIED")
            return s, None, "DEFECT_OR_NO_META"
        raw = arg(int(eff.get("arg_index", 0)), "") or eff.get("default", "SIP.v2")
        s["schema"] = raw if raw.startswith("SIP") else f"SIP.{raw}"
        return s, "ok", None
    if kind == "migrate":
        if s["defect"] > 0 or not s["meta"]:
            s["log"].append("MIGRATION_DENIED")
            return s, None, "DEFECT_OR_NO_META"
        raw = arg(int(eff.get("arg_index", 0)), "v2")
        target = raw if raw.startswith("SIP") else f"SIP.{raw}"
        ops = MIGRATION_OPS.get(f"{s['schema']}->{target}")
        if ops is None:
            s["log"].append("MIGRATION_NOT_FOUND")
            return s, None, "MIGRATION_NOT_FOUND"
        s["migration_backup"] = {"schema": s["schema"], "schema_fields": copy.deepcopy(s.get("schema_fields", {})),
                                 "schema_relations": copy.deepcopy(s.get("schema_relations", {})),
                                 "schema_types": copy.deepcopy(s.get("schema_types", {})),
                                 "nodes": copy.deepcopy(s.get("nodes", {})), "edges": copy.deepcopy(s.get("edges", set()))}
        f2, r2, t2, n2, e2 = apply_migration_ops(s.get("schema_fields", {}), s.get("schema_relations", {}),
                                                 s.get("schema_types", {}), s.get("nodes", {}),
                                                 s.get("edges", set()), ops)
        s["schema_fields"], s["schema_relations"], s["schema_types"] = f2, r2, t2
        s["nodes"], s["edges"] = n2, e2
        s["schema"] = target
        return s, "ok", None
    if kind == "revise_contract":
        cand = arg(int(eff.get("arg_index", 0)), "cand1")
        return ev(("commit_revision", cand), s, mode, procs, active)
    s["log"].append(f"TOOL_EFFECT_NOT_IMPLEMENTED:{a}:{kind}")
    return s, None, "TOOL_EFFECT_NOT_IMPLEMENTED"


def ev(e, st, mode, procs=None, active=()):
    procs = procs or {}
    if grade(e, procs, active) > GRADE[mode]:
        s = copy.deepcopy(st); s["log"].append(f"MODE_ERROR:{e[0]}")
        return s, None, "MODE_ERROR"
    tag = e[0]
    if tag == "seq":
        cur = copy.deepcopy(st)
        out = None
        for sub in (e[1], e[2]):
            nxt, out, err = ev(sub, cur, mode, procs, active)
            if err:
                rolled = copy.deepcopy(st)
                rolled["log"] = list(st["log"]) + cur["log"][len(st["log"]):] + [f"ROLLBACK:{err}"]
                return rolled, None, err
            cur = nxt
        return cur, out, None
    if tag == "if":
        branch = e[2] if eval_query(e[1], st) else e[3]
        return ev(branch, st, mode, procs, active)
    if tag == "foreach":
        _, var, query, body = e
        items = eval_query(query, st)
        if not isinstance(items, list):
            items = []
        if len(items) > 100:
            s = copy.deepcopy(st); s["log"].append("RESOURCE_EXHAUSTED:foreach")
            return s, None, "RESOURCE_EXHAUSTED"
        cur = copy.deepcopy(st)
        for item in items:
            nxt, out, err = ev(subst(body, {var: item}), cur, mode, procs, active)
            if err:
                rolled = copy.deepcopy(st)
                rolled["log"] = list(st["log"]) + cur["log"][len(st["log"]):] + [f"ROLLBACK:{err}"]
                return rolled, None, err
            cur = nxt
        return cur, out, None
    if tag == "call":
        name = e[1]
        if name in active or name not in procs:
            s = copy.deepcopy(st); s["log"].append(f"PROC_ERROR:{name}")
            return s, None, "PROC_ERROR"
        params, body = procs[name]
        bind = {}
        for prm, arg in zip(params, e[2:]):
            bind[prm[1] if isinstance(prm, tuple) else prm] = arg
        return ev(subst(body, bind), st, mode, procs, active + (name,))
    if tag == "macro":
        try:
            expanded = expand_macro(e)
        except ValueError:
            s = copy.deepcopy(st); s["log"].append("MACRO_FORBIDDEN")
            return s, None, "MACRO_FORBIDDEN"
        return ev(expanded, st, mode, procs, active)
    if tag == "cancel_after":
        if count_steps(e[2], procs) > int(e[1]):
            s = copy.deepcopy(st); s["log"].append("CANCELLED")
            return s, None, "CANCELLED"
        return ev(e[2], st, mode, procs, active)
    if tag == "migrate_dryrun":
        raw = e[1] if len(e) > 1 else "v2"
        target = raw if raw.startswith("SIP") else f"SIP.{raw}"
        ops = MIGRATION_OPS.get(f"{st['schema']}->{target}")
        if ops is None:
            s = copy.deepcopy(st); s["log"].append("MIGRATION_NOT_FOUND")
            return s, None, "MIGRATION_NOT_FOUND"
        f2, r2, t2, n2, e2 = apply_migration_ops(st.get("schema_fields", {}), st.get("schema_relations", {}),
                                                 st.get("schema_types", {}), st.get("nodes", {}),
                                                 st.get("edges", set()), ops)
        broken = sorted({x[0] for x in e2 if x[0] not in n2} | {x[1] for x in e2 if x[1] not in n2})
        if broken:
            s = copy.deepcopy(st); s["log"].append("MIGRATION_VALIDATION_FAILED")
            return s, None, "MIGRATION_VALIDATION_FAILED"
        dropped = sorted(set(st.get("edges", set())) - set(e2))
        report = {"target": target, "fields": f2, "relations": sorted(r2), "types": t2,
                  "nodes": sorted(n2), "edges": sorted([list(x) for x in e2]),
                  "dropped_edges": [list(x) for x in dropped], "valid": True}
        s = copy.deepcopy(st); s["log"].append(f"DRYRUN:{target}")
        return s, report, None
    if tag == "migrate_rollback":
        backup = st.get("migration_backup")
        if not backup:
            s = copy.deepcopy(st); s["log"].append("NO_MIGRATION_BACKUP")
            return s, None, "NO_MIGRATION_BACKUP"
        s = copy.deepcopy(st)
        for k, v in backup.items():
            s[k] = copy.deepcopy(v)
        s["migration_backup"] = None
        _bump(s); s["log"].append("MIGRATION_ROLLBACK")
        return s, None, None
    if tag == "begin_tx":
        s = copy.deepcopy(st)
        stack = list(s.get("_tx_stack") or [])
        stack.append({"version": s.get("version", 0), "own_writes": 0,
                      "base_hash": state_hash(st), "snap": _core_snapshot(st)})
        s["_tx_stack"] = stack
        s["log"].append("BEGIN_TX")
        return s, None, None
    if tag == "commit_tx":
        stack = st.get("_tx_stack") or []
        if not stack:
            s = copy.deepcopy(st); s["log"].append("NO_TX"); return s, None, "NO_TX"
        tx = stack[-1]
        if st.get("version", 0) != tx["version"] + tx.get("own_writes", 0):
            rolled = copy.deepcopy(st)
            rolled.update(copy.deepcopy(tx["snap"]))
            rolled["_tx_stack"] = list(stack[:-1])
            rolled["log"] = list(st["log"]) + ["CONFLICT_ROLLBACK"]
            return rolled, None, "CONFLICT"
        s = copy.deepcopy(st); s["_tx_stack"] = list(stack[:-1]); s["log"].append("COMMIT_TX")
        return s, None, None
    if tag == "rollback_tx":
        stack = st.get("_tx_stack") or []
        if not stack:
            s = copy.deepcopy(st); s["log"].append("NO_TX"); return s, None, "NO_TX"
        rolled = copy.deepcopy(st)
        rolled.update(copy.deepcopy(stack[-1]["snap"]))
        rolled["_tx_stack"] = list(stack[:-1])
        rolled["log"] = list(st["log"]) + ["ROLLBACK_TX"]
        _bump(rolled)
        return rolled, None, None
    if tag == "branch":
        s = copy.deepcopy(st); s.setdefault("alts", {})[e[1]] = _core_snapshot(st)
        _bump(s); s["log"].append(f"branch:{e[1]}")
        return s, None, None
    if tag == "merge_alt":
        alt = st.get("alts", {}).get(e[1])
        if alt is None:
            s = copy.deepcopy(st); s["log"].append("ALT_NOT_FOUND"); return s, None, "ALT_NOT_FOUND"
        s = copy.deepcopy(st)
        for nid, val in alt["nodes"].items():
            if nid in s["nodes"] and s["nodes"][nid] != val and s["nodes"][nid][1] == "conf":
                s["log"].append("ALT_CONFLICT"); return s, None, "ALT_CONFLICT"
            if nid not in s["nodes"]:
                s["nodes"][nid] = val
        for x in alt["edges"]:
            if x[3] == "hyp":
                s["edges"].add(x)
        _bump(s); s["log"].append(f"merge_alt:{e[1]}")
        return s, None, None
    if tag == "commit_revision":
        cand_id = e[1]
        cand = st.get("candidates", {}).get(cand_id)
        evd = st.get("evidence", {}).get(cand_id, {})
        def deny(code):
            s = copy.deepcopy(st); s["log"].append(code); return s, None, code
        if cand is None:
            return deny("REVISE_NO_CANDIDATE")
        S = cand.get("S", [])
        if not S:
            return deny("REVISE_EMPTY_PRESERVE")
        newkey = tuple(cand["key"])
        if any(newkey[i] != st["key"][i] for i in S):
            return deny("REVISE_PRESERVE_BROKEN")
        def part(k):
            return {frozenset(i for i, v in enumerate(k) if v == x) for x in set(k)}
        if part(newkey) == part(st["key"]):
            return deny("REVISE_NO_DIFFERENTIAL")
        if not cand.get("hard", False) or evd.get("delta", 0.0) >= st.get("revise_delta", -1.0):
            return deny("REVISE_NOT_ACCEPTED")
        changed = sum(1 for i in range(len(newkey)) for j in range(len(newkey))
                      if (newkey[i] == newkey[j]) != (st["key"][i] == st["key"][j]))
        s = copy.deepcopy(st); s["key"] = newkey; _bump(s)
        s.setdefault("explanations", []).append(
            {"cand": cand_id, "preserved": list(S), "delta": evd.get("delta"), "pairs_changed": changed})
        s["log"].append(f"REVISED:{cand_id}")
        return s, "ok", None
    if tag == "grant":
        s = copy.deepcopy(st)
        s.setdefault("caps", {})[e[1]] = s.get("_step", 0) + int(e[2])
        _bump(s); s["log"].append(f"grant:{e[1]}:{e[2]}")
        return s, None, None
    if tag == "compact":
        s = copy.deepcopy(st)
        s["pending"] = set(s["pending"])
        s["edges"] = {x for x in s["edges"] if x[0] in s["nodes"] and x[1] in s["nodes"]}
        s["snapshot_hash"] = state_hash(s)
        _bump(s); s["log"].append("COMPACTED")
        return s, None, None
    if tag == "rand":
        seed = e[1]
        options = sorted(str(x) for x in e[2:])
        out = random.Random(seed).choice(options) if options else None
        return copy.deepcopy(st), out, None
    if tag == "set_ctx":
        s = copy.deepcopy(st)
        s.setdefault("node_ctx", {})[e[1]] = e[2]
        _bump(s); s["log"].append(f"set_ctx:{e[1]}={e[2]}")
        return s, None, None
    if tag == "log_payload":
        text = " ".join(str(x) for x in e[1:])
        h = hashlib.sha256(text.encode("utf-8")).hexdigest()[:12]
        s = copy.deepcopy(st); s["log"].append(f"payload_hash:{h}")
        return s, h, None
    if tag == "select_obj":
        s = copy.deepcopy(st); s["selected"] = e[1]; s["log"].append(f"select:{e[1]}")
        return s, inspector(s, e[1]), None
    if tag == "obs":
        return copy.deepcopy(st), ("B", e[1]), None
    if tag == "ask":
        q = e[1]
        out = eval_query(q, st) if isinstance(q, tuple) else ("answer", q)
        return copy.deepcopy(st), out, None
    if tag in ("select", "exists", "count", "join", "join2", "join3", "project", "agg_group", "path", "ctx_join", "diff", "not", "intersect", "antijoin"):
        return copy.deepcopy(st), eval_query(e, st), None
    if tag == "hyp":
        _, v, tau = e
        if v in st["nodes"]:
            s = copy.deepcopy(st); s["log"].append("DUP_ID"); return s, None, "DUP_ID"
        s = copy.deepcopy(st); s["nodes"][v] = (tau, "hyp"); _bump(s); s["log"].append(f"hyp:{v}")
        return s, None, None
    if tag == "relate":
        _, u, v, r = e
        s = copy.deepcopy(st); s["edges"].add((u, v, r, "hyp")); _bump(s); s["log"].append(f"relate:{u}->{v}")
        return s, None, None
    if tag == "retract_hyp":
        s = copy.deepcopy(st)
        if e[1] in s["nodes"] and s["nodes"][e[1]][1] == "hyp":
            del s["nodes"][e[1]]
        s["edges"] = {x for x in s["edges"] if not (x[3] == "hyp" and e[1] in x[:3])}
        _bump(s); s["log"].append(f"retract:{e[1]}")
        return s, None, None
    if tag in ("split_ctx", "merge_ctx"):
        s = copy.deepcopy(st); s["pending"].add((tag, e[1])); _bump(s); s["log"].append(f"{tag}:{e[1]}")
        return s, None, None
    if tag == "act":
        a = e[1]
        if a not in TOOLS:
            s = copy.deepcopy(st); s["log"].append(f"UNKNOWN_TOOL:{a}"); return s, None, "UNKNOWN_TOOL"
        if a == "write_rel" and len(e) >= 5:
            key = f"write_rel:{e[2]}->{e[3]}:{e[4]}"
        elif len(e) > 2:
            key = f"{a}:{e[2]}"
        else:
            key = a
        if key in st.get("idem", {}):
            s = copy.deepcopy(st); s["log"].append(f"IDEMPOTENT_REPLAY:{key}")
            return s, "cached", None
        if not st["p"].get(a, False):
            s = copy.deepcopy(st); s["log"].append(f"UNAUTHORIZED:{a}"); return s, None, "UNAUTHORIZED"
        if st.get("_step", 0) > st.get("caps", {}).get(a, 10 ** 9):
            s = copy.deepcopy(st); s["log"].append(f"CAP_EXPIRED:{a}"); return s, None, "CAP_EXPIRED"
        s = copy.deepcopy(st)
        s2, out, err = execute_tool(s, a, e, mode, procs, active)
        if err:
            return s2, None, err
        s2["idem"][key] = True
        _bump(s2); s2["log"].append(f"act:{a}")
        return s2, out, None
    raise ValueError(tag)


# ---------------------------------------------------------------- matrix surface

def render8_text(st, title="WERDEN"):
    sel = st.get("selected")
    def mark(obj, status):
        m = "@" if obj == sel else ("*" if status == "conf" else "~")
        return f"{m}{obj}"
    nodes = [mark(k, v[1]) + f":{v[0]}@{st.get('node_ctx', {}).get(k, 'main')}" for k, v in sorted(st["nodes"].items())]
    rels = [f"{'*' if x[3] == 'conf' else '~'}{x[0]}-{x[2]}->{x[1]}" for x in sorted(st["edges"])]
    ctxs = [f"{a}:{b}" for a, b in sorted(st.get("pending", []))] + \
           [f"ctx:{k}={v}" for k, v in sorted(st.get("node_ctx", {}).items())]
    keys = [f"key={list(st.get('key', ()))}", f"revisions:{len(st.get('explanations', []))}"] + \
           [f"cand:{k}" for k in sorted(st.get("candidates", {}))]
    acts = [str(x) for x in st.get("log", [])[-6:]]
    sip = [f"schema={st.get('schema')}"] + [f"{k}:{v.get('status')}" for k, v in sorted(st.get("packets", {}).items())] + \
          [f"fields:{','.join(st.get('schema_fields', {}).get('packet', []))}"]
    pol = [f"{t}:{'allow' if st.get('p', {}).get(t) else 'deny'}" for t in sorted(st.get("p", {}))] + \
          [f"step:{st.get('_step', 0)}", f"explain:{len(st.get('explanations', []))}"]
    evs = [f"{e['event_id']}:{e['event_type']}:{e['visual_hint']}" for e in st.get("events", [])[-6:]]
    cols = [("NODES", nodes), ("RELATIONS", rels), ("CONTEXTS", ctxs), ("KEY", keys),
            ("ACTIONS", acts), ("SIP", sip), ("POLICY", pol), ("EVENTS", evs)]
    widths = [max([len(n)] + [len(x) for x in items]) for n, items in cols]
    lines = [f"== {title} | 8 CHANNELS | schema={st.get('schema')} ==",
             "  ".join(n.ljust(w) for (n, _), w in zip(cols, widths))]
    rows = max((len(x) for _, x in cols), default=0)
    for r in range(rows):
        lines.append("  ".join(((items[r] if r < len(items) else "").ljust(w))
                                for (_, items), w in zip(cols, widths)))
    return "\n".join(lines)


def render(st, title):
    nodes = [f"{'*' if v[1] == 'conf' else '~'}{k}:{v[0]}" for k, v in sorted(st["nodes"].items())]
    rels = [f"{'*' if x[3] == 'conf' else '~'}{x[0]}-{x[2]}->{x[1]}" for x in sorted(st["edges"])]
    ctx = [f"{a}:{b}" for a, b in sorted(st["pending"])]
    log = [f">{x}" for x in st["log"][-6:]]
    cols = [("NODES", list(reversed(nodes))), ("REL", list(reversed(rels))),
            ("CTX", list(reversed(ctx))), ("LOG", list(reversed(log)))]
    print(f"\n== {title} | schema={st['schema']} v={st.get('version', 0)} ==")
    widths = [max([len(name)] + [len(x) for x in items]) for name, items in cols]
    print("  ".join(name.ljust(w) for (name, _), w in zip(cols, widths)))
    rows = max((len(x) for _, x in cols), default=0)
    for r in range(rows):
        cells = []
        for (_, items), w in zip(cols, widths):
            cells.append((items[r] if r < len(items) else "").ljust(w))
        print("  ".join(cells))


def run_segments(segments, procs, st, profile="demo"):
    for mode, expr in segments:
        st, _ = apply_segment(expr, mode, procs, st, profile)
    return st


def run_file(path, st, profile="demo"):
    segments, procs = parse_program(Path(path).read_text(encoding="utf-8"))
    for mode, expr in segments:
        st, err = apply_segment(expr, mode, procs, st, profile)
        print(f"\n[{Path(path).name}] mode={mode} grade={grade(expr, procs)} -> err={err or None}")
        render(st, Path(path).name)
    return st


def pathlib_name(path):
    return Path(path).name


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if "--version" in argv:
        print("werden 0.2.1")
        return 0
    here = Path(__file__).resolve().parents[1]
    if "--wal-write" in argv:
        wal = Path(argv[argv.index("--wal-write") + 1])
        segs, procs = parse_program((here / "examples" / "country_capital.werden").read_text(encoding="utf-8"))
        _k = os.environ.get("WERDEN_WAL_KEY", "")
        if "--wal-key-file" in argv:
            _k = Path(argv[argv.index("--wal-key-file") + 1]).read_text(encoding="utf-8").strip()
        st = wal_run_segments(segs, procs, base_state(), wal, key=_k)
        print(f"WAL_HASH {state_hash(st)}")
        print(f"VERIFY {wal_verify(wal, _k)}")
        return 0
    if "--wal-replay" in argv:
        wal = Path(argv[argv.index("--wal-replay") + 1])
        _k = os.environ.get("WERDEN_WAL_KEY", "")
        if "--wal-key-file" in argv:
            _k = Path(argv[argv.index("--wal-key-file") + 1]).read_text(encoding="utf-8").strip()
        st = wal_replay(wal, base_state(), _k)
        print(f"WAL_HASH {state_hash(st)}")
        print(f"VERIFY {wal_verify(wal, _k)}")
        return 0
    if "--snapshot-write" in argv:
        snap = Path(argv[argv.index("--snapshot-write") + 1])
        segs, procs = parse_program((here / "examples" / "country_capital.werden").read_text(encoding="utf-8"))
        st = run_segments(segs, procs, base_state())
        save_snapshot(st, snap)
        print(f"SNAP_HASH {state_hash(st)}")
        return 0
    if "--snapshot-hash" in argv:
        snap = Path(argv[argv.index("--snapshot-hash") + 1])
        print(f"SNAP_HASH {state_hash(load_snapshot(snap))}")
        return 0
    if "--sip-serve" in argv:
        import subprocess as _sp
        i = argv.index("--sip-serve")
        srv = _sp.Popen([sys.executable, str(here / "src" / "sip_server.py")],
                        stdout=_sp.PIPE, stderr=_sp.PIPE, text=True, encoding="utf-8")
        print(f"SIP_SERVE_PID {srv.pid}")
        try:
            line = srv.stdout.readline().strip()
            print(line)
        except Exception:
            pass
        return 0
    if "--event-stream" in argv:
        i = argv.index("--event-stream")
        prog = Path(argv[i + 1])
        segs, procs = parse_program(prog.read_text(encoding="utf-8"))
        st = base_state()
        for mode, expr in segs:
            st, _err = apply_segment(expr, mode, procs, st)
            evt = (st.get("events") or [{}])[-1]
            print(json.dumps(evt, sort_keys=True, ensure_ascii=False))
        return 0
    if "--editor-commit" in argv:
        i = argv.index("--editor-commit")
        prog, mode, snap_in, snap_out = Path(argv[i + 1]), argv[i + 2], Path(argv[i + 3]), Path(argv[i + 4])
        st = base_state() if str(snap_in) == "-" else load_snapshot(snap_in)
        surf = surface_insert({"pending": [], "history": []}, tokenize(prog.read_text(encoding="utf-8")))
        surf, st2, out, err = surface_commit(surf, mode, st, {})
        save_snapshot(st2, snap_out)
        print(f"EDITOR_COMMIT err={err}")
        print(f"SNAP_HASH {state_hash(st2)}")
        return 0
    if "--occ-begin" in argv:
        i = argv.index("--occ-begin")
        snap, txfile, node = Path(argv[i + 1]), Path(argv[i + 2]), argv[i + 3]
        cur = load_snapshot(snap)
        st, _, _ = ev(("begin_tx",), cur, "X")
        st["_tx_stack"][-1]["base_hash"] = state_hash(cur)
        st, _, err = ev(("hyp", node, "ENTITY"), st, "X")
        _save_full(st, txfile)
        print(f"OCC_BEGIN {node} err={err}")
        return 0
    if "--occ-commit" in argv:
        i = argv.index("--occ-commit")
        txfile, snap = Path(argv[i + 1]), Path(argv[i + 2])
        lock = snap.with_suffix(snap.suffix + ".lock")
        fd = None
        for _ in range(100):
            try:
                fd = os.open(lock, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
                break
            except FileExistsError:
                time.sleep(0.05)
        if fd is None:
            print("CONFLICT lock-timeout")
            return 0
        try:
            tx = _load_full(txfile)
            cur = load_snapshot(snap)
            frame = (tx.get("_tx_stack") or [{}])[-1]
            if state_hash(cur) != frame.get("base_hash"):
                print("CONFLICT")
                return 0
            st, _, err = ev(("commit_tx",), tx, "X")
            save_snapshot(st, snap)
            print(f"COMMITTED err={err}")
            return 0
        finally:
            os.close(fd)
            lock.unlink(missing_ok=True)
    st = base_state()
    st = run_file(here / "examples" / "country_capital.werden", st)
    assert ("paris", "france", "capital_of", "conf") in st["edges"]
    st = run_file(here / "examples" / "interface_schema.werden", st)
    assert st["schema"] == "SIP.v2"
    st2 = run_file(here / "examples" / "full_grammar.werden", base_state())
    assert ("paris", "france", "capital_of", "conf") in st2["edges"]
    assert "lyon" not in st2["nodes"]
    assert st2["packets"].get("pkt1", {}).get("status") == "committed"
    assert st2["packets"].get("pkt2", {}).get("status") == "rejected"

    st3 = base_state()
    st3["key"] = (0, 1, 1, 1)
    st3["candidates"] = {"cand1": {"key": (0, 0, 1, 1), "S": [0, 3], "hard": True}}
    st3["evidence"] = {"cand1": {"delta": -2.0}}
    st3 = run_file(here / "examples" / "full_v2.werden", st3)
    assert st3["key"] == (0, 0, 1, 1)
    assert st3["explanations"] and st3["explanations"][0]["preserved"] == [0, 3]
    assert st3["schema"] == "SIP.v2"

    std = run_file(here / "examples" / "matrix_demo.werden", base_state())
    assert std["nodes"].get("neo", (None, None))[1] == "hyp"
    print(render8_text(std, "matrix_demo"))

    # Deterministic replay: same input from a clean state gives the same hash.
    text = (here / "examples" / "country_capital.werden").read_text(encoding="utf-8")
    segs, procs = parse_program(text)
    h1 = state_hash(run_segments(segs, procs, base_state()))
    h2 = state_hash(run_segments(segs, procs, base_state()))
    assert h1 == h2

    # Durable WAL: segment append, restart-replay, tamper detection.
    with tempfile.TemporaryDirectory() as td:
        wal = Path(td) / "wal.jsonl"
        stw = wal_run_segments(segs, procs, base_state(), wal)
        assert wal_verify(wal)
        assert state_hash(wal_replay(wal, base_state())) == state_hash(stw)
        raw = wal.read_text(encoding="utf-8")
        wal.write_text(raw.replace("france", "FRANCE", 1), encoding="utf-8")
        assert not wal_verify(wal)

    # Snapshot/restore via canonical serialization.
    snap = here / "src" / "_demo_snapshot.json"
    save_snapshot(st3, snap)
    restored = load_snapshot(snap)
    assert state_hash(restored) == state_hash(st3)
    snap.unlink(missing_ok=True)

    print("\nDEMO OK: conf edge written; schema promoted at defect=0; full grammar + v2 covered")
    print(f"replay hash: {h1[:16]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
