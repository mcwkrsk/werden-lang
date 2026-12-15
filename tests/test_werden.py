"""
Finite model of the WERDEN formalization (docs/werden-formal.tex).

Checks: grades and typing of the minimal syntax, mode soundness,
transactional seq/act rollback, rights and Pre/Post, differential rendering,
no interface-schema promotion while the embedding defect is > 0.

Run:  py -3 tests/test_werden.py
"""
import copy
import random

import numpy as np


REL = {"capital_of": ("ENTITY", "ENTITY"), "located_in": ("ENTITY", "STATE")}
MODE_GRADE = {"E": 0, "C": 1, "X": 2}


def grade(e):
    tag = e[0]
    if tag in ("obs", "ask"):
        return 0
    if tag in ("hyp", "relate", "retract_hyp", "split_ctx", "merge_ctx"):
        return 1
    if tag == "act":
        return 2
    if tag == "seq":
        return max(grade(e[1]), grade(e[2]))
    raise ValueError(tag)


def typecheck(e, types):
    """types: dict id->type. Return (ok, types')."""
    tag = e[0]
    if tag == "obs":
        return e[1] in REL, types
    if tag == "ask":
        return True, types
    if tag == "hyp":
        _, v, tau = e
        if v in types:
            return False, types
        return tau in {"ENTITY", "STATE", "PROPERTY"}, {**types, v: tau}
    if tag == "relate":
        _, u, v, r = e
        ok = r in REL and types.get(u) == REL[r][0] and types.get(v) == REL[r][1]
        return ok, types
    if tag in ("retract_hyp", "split_ctx", "merge_ctx"):
        return True, types
    if tag == "act":
        return True, types
    if tag == "seq":
        ok1, types1 = typecheck(e[1], types)
        if not ok1:
            return False, types
        return typecheck(e[2], types1)
    raise ValueError(tag)


def base_state():
    return {
        "nodes": {"france": ("ENTITY", "conf"), "paris": ("ENTITY", "conf")},
        "edges": set(),
        "pending": set(),
        "key": (0, 0, 1, 1),
        "H": ("h0",),
        "schema": "SIP.v1",
        "p": {"write_rel": True, "bad_post": True, "forbidden": False},
        "tools": {"write_rel", "bad_post", "forbidden"},
        "idem": {},
        "log": [],
    }


def confirmed(st):
    nodes = {k: v for k, v in st["nodes"].items() if v[1] == "conf"}
    edges = {e for e in st["edges"] if e[3] == "conf"}
    return nodes, edges, st["key"], st["H"], st["schema"]


def _log(st, msg):
    st["log"].append(msg)


def eval_expr(e, st, mode):
    """Return (state, out, error). On error: state without writes (except the journal)."""
    if grade(e) > MODE_GRADE[mode]:
        out_state = copy.deepcopy(st)
        _log(out_state, f"MODE_ERROR:{e[0]}")
        return out_state, None, "MODE_ERROR"
    tag = e[0]
    if tag == "obs":
        return copy.deepcopy(st), ("B", e[1]), None
    if tag == "ask":
        return copy.deepcopy(st), ("answer", e[1]), None
    if tag == "hyp":
        _, v, tau = e
        if v in st["nodes"]:
            s = copy.deepcopy(st); _log(s, "DUP_ID"); return s, None, "DUP_ID"
        s = copy.deepcopy(st); s["nodes"][v] = (tau, "hyp"); _log(s, f"hyp:{v}")
        return s, None, None
    if tag == "relate":
        _, u, v, r = e
        s = copy.deepcopy(st); s["edges"].add((u, v, r, "hyp")); _log(s, f"relate:{u}->{v}")
        return s, None, None
    if tag == "retract_hyp":
        target = e[1]
        s = copy.deepcopy(st)
        if target in s["nodes"] and s["nodes"][target][1] == "hyp":
            del s["nodes"][target]
        s["edges"] = {x for x in s["edges"] if not (x[3] == "hyp" and target in (x[0], x[1], x[2]))}
        _log(s, f"retract:{target}")
        return s, None, None
    if tag in ("split_ctx", "merge_ctx"):
        s = copy.deepcopy(st); s["pending"].add((tag, e[1])); _log(s, f"{tag}:{e[1]}")
        return s, None, None
    if tag == "act":
        a = e[1]
        if a not in st.get("tools", set()):
            s = copy.deepcopy(st); _log(s, f"UNKNOWN_TOOL:{a}"); return s, None, "UNKNOWN_TOOL"
        idem_key = e[2] if len(e) > 2 else a
        if idem_key in st.get("idem", {}):
            s = copy.deepcopy(st); _log(s, f"IDEMPOTENT_REPLAY:{idem_key}")
            return s, "cached", None
        if not st["p"].get(a, False):
            s = copy.deepcopy(st); _log(s, f"UNAUTHORIZED:{a}"); return s, None, "UNAUTHORIZED"
        if a == "bad_post":
            s = copy.deepcopy(st); s["pending"].add(("tentative", a)); _log(s, f"POST_FAIL:{a}")
            rolled = copy.deepcopy(st); _log(rolled, f"POST_FAIL:{a}")
            return rolled, None, "POST_FAILED"
        s = copy.deepcopy(st)
        s["edges"].add(("paris", "france", "capital_of", "conf"))
        s.setdefault("idem", {})[idem_key] = True
        _log(s, f"act:{a}")
        return s, "ok", None
    if tag == "seq":
        cur = copy.deepcopy(st)
        for sub in (e[1], e[2]):
            nxt, out, err = eval_expr(sub, cur, mode)
            if err:
                rolled = copy.deepcopy(st)
                rolled["log"] = list(st["log"]) + cur["log"][len(st["log"]):] + [f"ROLLBACK:{err}"]
                return rolled, None, err
            cur = nxt
        return cur, out, None
    raise ValueError(tag)


def publish_schema(st, version, defect, meta_perm):
    if not meta_perm or defect > 0:
        s = copy.deepcopy(st); _log(s, "PUBLISH_DENIED"); return s, "DEFECT_OR_NO_META"
    s = copy.deepcopy(st); s["schema"] = version; _log(s, f"PUBLISH:{version}")
    return s, None


def render_highlight(B, Bp, S, Sp, res):
    cells = {}
    for name, M in (("B", Bp - B), ("S", Sp - S), ("R+", np.maximum(res, 0))):
        for i, j in zip(*np.nonzero(M)):
            cells[(int(i), int(j))] = cells.get((int(i), int(j)), "") + name + str(int(M[i, j])) + ";"
    return cells


def check_typing():
    bad = 0
    types = {"paris": "ENTITY", "france": "ENTITY"}
    bad += int(typecheck(("relate", "paris", "france", "located_in"), types)[0])       # STATE required
    bad += int(not typecheck(("relate", "paris", "france", "capital_of"), types)[0])
    bad += int(grade(("seq", ("obs", "capital_of"), ("act", "write_rel"))) != 2)
    bad += int(grade(("seq", ("hyp", ("x", "ENTITY") if False else ("hyp", "x", "ENTITY")), ("obs", "capital_of"))) != 1)
    st = base_state()
    _, _, err = eval_expr(("act", "write_rel"), st, "C")                               # grade 2 is forbidden in Cognitive
    bad += int(err is None)
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Typing and grades: mismatches {bad}")
    return bad


def check_modes():
    bad = 0
    st = base_state()
    s1, _, err = eval_expr(("obs", "capital_of"), st, "E")
    bad += int(err is not None or s1 != st)
    prog = ("seq", ("hyp", "lyon", "ENTITY"), ("relate", "lyon", "france", "capital_of"))
    s2, _, err = eval_expr(prog, st, "C")
    bad += int(err is not None)
    bad += int(confirmed(s2) != confirmed(st))                                         # core untouched
    bad += int(s2["nodes"].get("lyon", (None, None))[1] != "hyp")
    bad += int(("lyon", "france", "capital_of", "conf") in s2["edges"])
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Mode soundness E/C: mismatches {bad}")
    return bad


def check_transactions():
    bad = 0
    st = base_state()
    s1, _, err = eval_expr(("act", "write_rel"), st, "X")
    bad += int(err is not None or ("paris", "france", "capital_of", "conf") not in s1["edges"])
    s2, _, err = eval_expr(("act", "bad_post"), st, "X")
    bad += int(err is None or confirmed(s2) != confirmed(st) or s2["pending"] != st["pending"])
    s3, _, err = eval_expr(("act", "forbidden"), st, "X")
    bad += int(err is None or confirmed(s3) != confirmed(st))
    seq = ("seq", ("act", "write_rel"), ("act", "bad_post"))
    s4, _, err = eval_expr(seq, st, "X")
    bad += int(err is None or confirmed(s4) != confirmed(st))                          # the whole seq is atomic
    bad += int(s4["log"] == st["log"])                                                  # attempt journal preserved
    print(f"[{'ok' if bad == 0 else 'FAIL'}] act/seq transactions and rights: mismatches {bad}")
    return bad


def check_render_and_publish():
    rng = np.random.default_rng(4)
    bad = 0
    for _ in range(300):
        B = (rng.random((4, 4)) < 0.5).astype(int)
        Bp = (rng.random((4, 4)) < 0.5).astype(int)
        S = (rng.random((4, 4)) < 0.5).astype(int)
        Sp = (rng.random((4, 4)) < 0.5).astype(int)
        res = Bp - B
        cells = render_highlight(B, Bp, S, Sp, res)
        expect = {(int(i), int(j)) for i, j in zip(*np.nonzero(Bp - B))}
        expect |= {(int(i), int(j)) for i, j in zip(*np.nonzero(Sp - S))}
        expect |= {(int(i), int(j)) for i, j in zip(*np.nonzero(np.maximum(res, 0)))}
        bad += int(set(cells) != expect)
    st = base_state()
    s1, err = publish_schema(st, "SIP.v2", defect=1, meta_perm=True)
    bad += int(err is None or s1["schema"] != "SIP.v1")
    s2, err = publish_schema(st, "SIP.v2", defect=0, meta_perm=False)
    bad += int(err is None or s2["schema"] != "SIP.v1")
    s3, err = publish_schema(st, "SIP.v2", defect=0, meta_perm=True)
    bad += int(err is not None or s3["schema"] != "SIP.v2")
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Differential render and publish_schema: mismatches {bad}")
    return bad


import re as _re


def tokenize(s):
    toks, i = [], 0
    while i < len(s):
        if s[i].isspace():
            i += 1; continue
        if s.startswith("//", i):
            j = s.find("\n", i); i = len(s) if j < 0 else j + 1; continue
        m = _re.match(r"[A-Za-z_][A-Za-z0-9_]*|\d+|[();,:=]", s[i:])
        if not m:
            raise ValueError(f"LEX_ERROR at {i}: {s[i]!r}")
        toks.append(m.group(0)); i += len(m.group(0))
    return toks


def parse(toks):
    pos = 0
    def peek():
        return toks[pos] if pos < len(toks) else None
    def eat(x=None):
        nonlocal pos
        t = toks[pos]
        if x is not None and t != x:
            raise ValueError(f"expected {x}, got {t}")
        pos += 1
        return t
    def primary():
        name = eat()
        eat("(")
        args = []
        if peek() != ")":
            while True:
                if peek() == "(":
                    eat("("); sub = expr(); eat(")"); args.append(sub)
                else:
                    args.append(eat())
                if peek() == ",":
                    eat(","); continue
                break
        eat(")")
        if name in ("obs", "ask", "act"):
            return (name, args[0])
        if name == "relate":
            return ("relate", args[0], args[1], args[2])
        if name == "seq":
            return args[0]
        return (name, *args)
    def expr():
        left = primary()
        while peek() == ";":
            eat(";")
            left = ("seq", left, primary())
        return left
    out = expr()
    if pos != len(toks):
        raise ValueError("trailing tokens")
    return out


def count_steps(e):
    return count_steps(e[1]) + count_steps(e[2]) if e[0] == "seq" else 1


def eval_budgeted(e, st, mode, budget):
    if count_steps(e) > budget:
        s = copy.deepcopy(st); _log(s, "RESOURCE_EXHAUSTED")
        return s, None, "RESOURCE_EXHAUSTED"
    return eval_expr(e, st, mode)


def check_lexer_tools_resources():
    bad = 0
    ast = parse(tokenize("obs(capital_of); act(write_rel); ask(nodes) // ok"))
    bad += int(ast[0] != "seq" or ast[1][0] != "seq")             # left associativity of seq
    try:
        tokenize("obs(?)")
        bad += 1
    except ValueError:
        pass
    st = base_state()
    s1, _, err = eval_expr(("act", "mystery_tool"), st, "X")
    bad += int(err is None or confirmed(s1) != confirmed(st))    # outside ToolReg
    prog = ("seq", ("obs", "capital_of"), ("seq", ("act", "write_rel"), ("ask", "nodes")))
    s2, _, err = eval_budgeted(prog, st, "X", budget=2)
    bad += int(err is None or confirmed(s2) != confirmed(st))    # budget exceeded -> rollback
    e1 = ("act", "write_rel", "key-1")
    sa, outa, _ = eval_expr(e1, st, "X")
    sb, outb, _ = eval_expr(e1, sa, "X")
    bad += int(outb != "cached" or len(sb["edges"]) != 1)        # idempotency
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Lexer/parser, ToolReg, budget, idempotency: mismatches {bad}")
    return bad


def main():
    bad = 0
    bad += check_typing()
    bad += check_modes()
    bad += check_transactions()
    bad += check_render_and_publish()
    bad += check_lexer_tools_resources()
    print("RESULT:", "WERDEN formalization confirmed on the finite model" if bad == 0 else f"MISMATCHES {bad}")
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
