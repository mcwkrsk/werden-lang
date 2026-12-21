"""
WERDEN v2 runtime tests: the interpreter as a black box on finite state.

Covers: hash-based deterministic replay, snapshot/restore, OCC conflicts,
cancel_after, no procedure recursion, macro whitelist, WSR queries,
alternatives, the revise contract (denials), migrations under defect>0, capability TTL,
payload privacy in the journal, seeded rand, parser fuzz robustness.

Run:  py -3 tests/test_runtime_v2.py   (from docs/werden or the repo root)
"""
import importlib.util
import random
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("werden_src", HERE / "src" / "werden.py")
W = importlib.util.module_from_spec(spec)
spec.loader.exec_module(W)


def check_replay_snapshot():
    text = (HERE / "examples" / "country_capital.werden").read_text(encoding="utf-8")
    segs, procs = W.parse_program(text)
    h1 = W.state_hash(W.run_segments(segs, procs, W.base_state()))
    h2 = W.state_hash(W.run_segments(segs, procs, W.base_state()))
    bad = int(h1 != h2)
    st = W.run_segments(segs, procs, W.base_state())
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "snap.json"
        W.save_snapshot(st, p)
        bad += int(W.state_hash(W.load_snapshot(p)) != W.state_hash(st))
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Replay + snapshot/restore: mismatches {bad}")
    return bad


def check_control():
    bad = 0
    st = W.base_state()
    _, _, err = W.ev(("cancel_after", "0", ("obs", "capital_of")), st, "E")
    bad += int(err is None)  # budget 0 -> cancellation
    segs, procs = W.parse_program("def f(x) = call(f, x)\nmode Executable\ncall(f, paris)")
    _, _, err = W.ev(segs[0][1], st, "X", procs)
    bad += int(err != "PROC_ERROR")  # recursion forbidden
    _, _, err = W.ev(("macro", "anything"), st, "X")
    bad += int(err != "MACRO_FORBIDDEN")
    s2, out, err = W.ev(("macro", "guarded_write", "k"), st, "X")
    bad += int(err is not None or ("paris", "france", "capital_of", "conf") not in s2["edges"])
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Cancel / procedures / macros: mismatches {bad}")
    return bad


def check_queries_alternatives():
    bad = 0
    st = W.base_state()
    st["nodes"]["lyon"] = ("ENTITY", "hyp")
    st["nodes"]["paris"] = ("ENTITY", "hyp")
    bad += int(W.eval_query(("select", ("typed", "status", "hyp")), st) != ["lyon", "paris"])
    bad += int(W.eval_query(("count", ("select", ("typed", "status", "hyp"))), st) != 2)
    bad += int(not W.eval_query(("exists", ("typed", "node", "france")), st))
    s2, _, err = W.ev(("branch", "a1"), st, "C")
    bad += int(err is not None or "a1" not in s2["alts"])
    s3 = W.base_state()
    s3["nodes"]["x"] = ("ENTITY", "conf")
    s3["alts"] = {"a1": {"nodes": {"x": ("STATE", "hyp")}, "edges": set(), "pending": set(),
                         "key": (0,), "schema": "SIP.v1"}}
    _, _, err = W.ev(("merge_alt", "a1"), s3, "C")
    bad += int(err != "ALT_CONFLICT")
    print(f"[{'ok' if bad == 0 else 'FAIL'}] WSR queries and alternatives: mismatches {bad}")
    return bad


def check_revise_contract():
    bad = 0
    def fresh(cand, delta=-2.0):
        st = W.base_state(); st["key"] = (0, 1, 1, 1)
        st["candidates"] = {"c1": cand}; st["evidence"] = {"c1": {"delta": delta}}
        return st
    expr = ("commit_revision", "c1")
    _, _, err = W.ev(expr, fresh({"key": (0, 0, 1, 1), "S": [], "hard": True}), "X")
    bad += int(err != "REVISE_EMPTY_PRESERVE")
    _, _, err = W.ev(expr, fresh({"key": (0, 0, 1, 1), "S": [1], "hard": True}), "X")
    bad += int(err != "REVISE_PRESERVE_BROKEN")
    _, _, err = W.ev(expr, fresh({"key": (0, 8, 8, 8), "S": [0], "hard": True}), "X")
    bad += int(err != "REVISE_NO_DIFFERENTIAL")
    _, _, err = W.ev(expr, fresh({"key": (0, 0, 1, 1), "S": [0, 3], "hard": False}), "X")
    bad += int(err != "REVISE_NOT_ACCEPTED")
    s, _, err = W.ev(expr, fresh({"key": (0, 0, 1, 1), "S": [0, 3], "hard": True}), "X")
    bad += int(err is not None or s["key"] != (0, 0, 1, 1) or not s["explanations"])
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Revise contract: mismatches {bad}")
    return bad


def check_runtime_guards():
    bad = 0
    st = W.base_state()
    s1, _, err = W.ev(("begin_tx",), st, "X")
    s2, _, err = W.ev(("hyp", "rome", "ENTITY"), s1, "X")
    s3, _, err = W.ev(("commit_tx",), s2, "X")
    bad += int(err is not None)  # own writes do not conflict
    st_b = W.base_state()
    b1, _, _ = W.ev(("begin_tx",), st_b, "X")
    b1["version"] += 5  # external change
    _, _, err = W.ev(("commit_tx",), b1, "X")
    bad += int(err != "CONFLICT")
    st_c = W.base_state(); st_c["caps"]["write_rel"] = -1
    _, _, err = W.ev(("act", "write_rel", "kk"), st_c, "X")
    bad += int(err != "CAP_EXPIRED")
    s4, h, _ = W.ev(("log_payload", "secret123"), W.base_state(), "C")
    bad += int("secret123" in " ".join(s4["log"]) or len(h) != 12)
    _, r1, _ = W.ev(("rand", "42", "fr", "en"), W.base_state(), "E")
    _, r2, _ = W.ev(("rand", "42", "fr", "en"), W.base_state(), "E")
    bad += int(r1 != r2)
    st_d = W.base_state(); st_d["defect"] = 1
    _, _, err = W.ev(("act", "migrate_schema", "v2"), st_d, "X")
    bad += int(err != "DEFECT_OR_NO_META")
    bad += int("commit_revision" not in W.TOOLS or "migrate_schema" not in W.TOOLS)
    print(f"[{'ok' if bad == 0 else 'FAIL'}] OCC / caps / privacy / rand / migration: mismatches {bad}")
    return bad


def check_fuzz():
    rng = random.Random(7)
    alphabet = "abc();:,_=modefinsqx "
    bad = 0
    for _ in range(3000):
        s = "".join(rng.choice(alphabet) for _ in range(rng.randint(0, 40)))
        try:
            W.parse_program(s)
        except ValueError:
            pass
        except Exception as ex:  # the parser must only reject with ValueError
            bad += 1
            print("unexpected:", type(ex).__name__, repr(s))
            break
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Parser fuzz (3000 lines): mismatches {bad}")
    return bad


def check_integrated_typecheck():
    bad = 0
    segs, procs = W.parse_program("mode Cognitive\nrelate(france, nowhere, located_in)")
    st = W.run_segments(segs, procs, W.base_state())
    bad += int(bool(st["edges"])) + int(not any("TYPE_ERROR" in x for x in st["log"]))
    segs2, procs2 = W.parse_program("mode Executable\nact(unknown_tool)")
    st2 = W.run_segments(segs2, procs2, W.base_state())
    bad += int(not any("UNKNOWN_TOOL" in x for x in st2["log"]))
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Integrated typecheck in run_segments: mismatches {bad}")
    return bad


def check_wal_restart():
    bad = 0
    text = (HERE / "examples" / "country_capital.werden").read_text(encoding="utf-8")
    segs, procs = W.parse_program(text)
    with tempfile.TemporaryDirectory() as td:
        wal = Path(td) / "wal.jsonl"
        st = W.wal_run_segments(segs, procs, W.base_state(), wal)
        bad += int(not W.wal_verify(wal))
        bad += int(W.state_hash(W.wal_replay(wal, W.base_state())) != W.state_hash(st))
        wal.write_text(wal.read_text(encoding="utf-8").replace("france", "FRANCE", 1), encoding="utf-8")
        bad += int(W.wal_verify(wal))  # tampering breaks the hash chain
    print(f"[{'ok' if bad == 0 else 'FAIL'}] WAL restart-replay and tamper detection: mismatches {bad}")
    return bad


def check_migrations_joins_backpressure():
    bad = 0
    st = W.base_state()
    s1, _, err = W.ev(("act", "migrate_schema", "v2"), st, "X")
    bad += int(err is not None or s1["schema"] != "SIP.v2" or "schema" not in s1["schema_fields"]["packet"])
    st_d = W.base_state(); st_d["defect"] = 1
    s2, _, err = W.ev(("act", "migrate_schema", "v2"), st_d, "X")
    bad += int(err is None or s2["schema_fields"] != st_d["schema_fields"])
    st_j = W.base_state()
    st_j["nodes"].update({"paris": ("ENTITY", "hyp"), "lyon": ("ENTITY", "conf")})
    st_j["edges"] = {("paris", "france", "capital_of", "hyp"),
                     ("lyon", "france", "capital_of", "conf"),
                     ("paris", "france", "located_in", "hyp")}
    bad += int(W.eval_query(("join", ("typed", "rel", "capital_of")), st_j)
               != [("lyon", "france"), ("paris", "france")])
    bad += int(W.eval_query(("join", ("typed", "rel", "capital_of"), ("typed", "status", "hyp")), st_j)
               != [("paris", "france")])
    bad += int(W.eval_query(("join", ("typed", "rel", "capital_of"), ("typed", "type", "STATE")), st_j) != [])
    prog = ("act", "write_rel", "k0")
    for i in range(1, 6):
        prog = ("seq", prog, ("act", "write_rel", f"k{i}"))
    s3 = W.run_segments([("X", prog)], {}, W.base_state(), profile="strict")
    bad += int(any(x[3] == "conf" for x in s3["edges"]))
    bad += int(not any("RESOURCE_EXHAUSTED" in x for x in s3["log"]))
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Migrations / join / strict backpressure: mismatches {bad}")
    return bad


def check_registry_executors():
    bad = 0
    kinds = {v.get("kind") for v in W.TOOL_EFFECTS.values()}
    bad += int(not {"confirm_edge", "upsert_node", "sip_packet", "set_schema", "migrate", "revise_contract"} <= kinds)
    orig = W.TOOL_EFFECTS["write_rel"]
    W.TOOL_EFFECTS["write_rel"] = {"kind": "bogus_kind"}
    try:
        _, _, err = W.ev(("act", "write_rel", "kk"), W.base_state(), "X")
        bad += int(err != "TOOL_EFFECT_NOT_IMPLEMENTED")
    finally:
        W.TOOL_EFFECTS["write_rel"] = orig
    # Structural migration v2 -> v3: rename_field + add_field from toolreg.json.
    st = W.base_state(); st["schema"] = "SIP.v2"; st["schema_fields"] = {"packet": ["msg_id", "schema"]}
    s2, _, err = W.ev(("act", "migrate_schema", "v3"), st, "X")
    bad += int(err is not None or s2["schema"] != "SIP.v3" or s2["schema_fields"]["packet"] != ["id", "schema", "verdict"])
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Registry-driven executors and migration v2->v3: mismatches {bad}")
    return bad


def check_subprocess_restart():
    bad = 0
    src = HERE / "src" / "werden.py"
    with tempfile.TemporaryDirectory() as td:
        wal = Path(td) / "restart.wal.jsonl"
        snap = Path(td) / "snap.json"
        r1 = subprocess.run([sys.executable, str(src), "--wal-write", str(wal)],
                            capture_output=True, text=True, encoding="utf-8")
        r2 = subprocess.run([sys.executable, str(src), "--wal-replay", str(wal)],
                            capture_output=True, text=True, encoding="utf-8")
        bad += int(r1.returncode != 0 or r2.returncode != 0)
        h1 = [x for x in r1.stdout.splitlines() if x.startswith("WAL_HASH")]
        h2 = [x for x in r2.stdout.splitlines() if x.startswith("WAL_HASH")]
        bad += int(not h1 or h1 != h2 or "VERIFY True" not in r2.stdout)
        r3 = subprocess.run([sys.executable, str(src), "--snapshot-write", str(snap)],
                            capture_output=True, text=True, encoding="utf-8")
        r4 = subprocess.run([sys.executable, str(src), "--snapshot-hash", str(snap)],
                            capture_output=True, text=True, encoding="utf-8")
        bad += int(r3.returncode != 0 or r4.returncode != 0)
        s1 = [x for x in r3.stdout.splitlines() if x.startswith("SNAP_HASH")]
        s2 = [x for x in r4.stdout.splitlines() if x.startswith("SNAP_HASH")]
        bad += int(not s1 or s1 != s2)
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Subprocess WAL/snapshot restart: mismatches {bad}")
    return bad


def check_generalized_tools_joins_migrations():
    bad = 0
    # write_rel by arguments, not by a fixed registry edge.
    st = W.base_state(); st["nodes"]["lyon"] = ("ENTITY", "hyp")
    s, _, err = W.ev(("act", "write_rel", "lyon", "france", "capital_of"), st, "X")
    bad += int(err is not None or ("lyon", "france", "capital_of", "conf") not in s["edges"])
    bad += int(s["nodes"]["lyon"] != ("ENTITY", "conf"))
    s, _, err = W.ev(("act", "register_node", "rome", "STATE"), st, "X")
    bad += int(err is not None or s["nodes"].get("rome") != ("STATE", "conf"))
    # Multi-hop join + projection usable in foreach.
    stj = W.base_state()
    stj["nodes"].update({"paris": ("ENTITY", "hyp"), "lyon": ("ENTITY", "conf"),
                         "europe": ("STATE", "conf")})
    stj["edges"] = {("paris", "france", "capital_of", "hyp"),
                    ("lyon", "france", "capital_of", "conf"),
                    ("france", "europe", "located_in", "conf")}
    j2 = ("join2", ("typed", "rel", "capital_of"), ("typed", "rel", "located_in"))
    bad += int(W.eval_query(j2, stj) != [("lyon", "europe"), ("paris", "europe")])
    bad += int(W.eval_query(("project", j2, "0"), stj) != ["lyon", "paris"])
    fe = ("foreach", "x", ("project", j2, "0"), ("relate", "x", "france", "capital_of"))
    s2, _, err = W.ev(fe, stj, "C")
    bad += int(err is not None or ("lyon", "france", "capital_of", "hyp") not in s2["edges"])
    # Relation/field-type migration v3 -> v4.
    stm = W.base_state(); stm["schema"] = "SIP.v3"
    stm["schema_fields"] = {"packet": ["id", "schema", "verdict"]}
    stm["nodes"]["europe"] = ("STATE", "conf")
    stm["edges"] = {("france", "europe", "located_in", "conf")}
    s3, _, err = W.ev(("act", "migrate_schema", "v4"), stm, "X")
    bad += int(err is not None or s3["schema"] != "SIP.v4")
    bad += int(s3["schema_fields"]["packet"] != ["id", "schema"])
    bad += int("in_state" not in s3["schema_relations"] or "located_in" in s3["schema_relations"])
    bad += int(s3["schema_types"].get("packet.schema") != "string")
    bad += int(("france", "europe", "in_state", "conf") not in s3["edges"])  # graph data migrated
    bad += int(s3["nodes"].get("europe") != ("REGION", "conf"))
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Argument-driven effects / join2 / migration v3->v4: mismatches {bad}")
    return bad


def check_nested_editor_deepjoins_occ():
    bad = 0
    # Nested savepoints: inner rollback does not break the outer transaction.
    nested = ("seq",
              ("seq", ("seq", ("begin_tx",), ("hyp", "a", "ENTITY")),
               ("seq", ("begin_tx",), ("seq", ("hyp", "b", "ENTITY"), ("rollback_tx",)))),
              ("commit_tx",))
    s, _, err = W.ev(nested, W.base_state(), "X")
    bad += int(err is not None or "a" not in s["nodes"] or "b" in s["nodes"])
    # Editor surface: insert_top / drop_top / commit_row.
    surf = {"pending": [], "history": []}
    W.surface_insert(surf, ["hyp(assert(rome:ENTITY,", "manual))"])
    surf, s2, _, err = W.surface_commit(surf, "C", W.base_state(), {})
    bad += int(err is not None or s2["nodes"].get("rome", (None, None))[1] != "hyp" or bool(surf["pending"]))
    W.surface_insert(surf, ["act(write_rel)"])
    W.surface_drop(surf)
    bad += int(surf["pending"] != [])
    # Deep joins/aggregation: join3, multi-filter, agg_group.
    stj = W.base_state()
    stj["nodes"].update({"paris": ("ENTITY", "hyp"), "lyon": ("ENTITY", "conf"),
                         "europe": ("STATE", "conf"), "earth": ("STATE", "conf")})
    stj["edges"] = {("paris", "france", "capital_of", "hyp"),
                    ("lyon", "france", "capital_of", "conf"),
                    ("france", "europe", "located_in", "conf"),
                    ("europe", "earth", "located_in", "conf")}
    j3 = ("join3", ("typed", "rel", "capital_of"), ("typed", "rel", "located_in"),
          ("typed", "rel", "located_in"))
    bad += int(W.eval_query(j3, stj) != [("lyon", "earth"), ("paris", "earth")])
    bad += int(W.eval_query(("agg_group", j3, "0"), stj) != [["lyon", 1], ["paris", 1]])
    j2f = ("join2", ("typed", "rel", "capital_of"), ("typed", "rel", "located_in"),
           ("typed", "status", "hyp"))
    bad += int(W.eval_query(j2f, stj) != [])  # the second hop (conf) fails the hyp filter
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Savepoints / editor / deep joins: mismatches {bad}")
    return bad


def check_subprocess_occ():
    bad = 0
    src = HERE / "src" / "werden.py"
    def run(*args):
        return subprocess.run([sys.executable, str(src), *args],
                              capture_output=True, text=True, encoding="utf-8")
    with tempfile.TemporaryDirectory() as td:
        snap = Path(td) / "snap.json"; txa = Path(td) / "txa.json"; txb = Path(td) / "txb.json"
        r0 = run("--snapshot-write", str(snap))
        ra = run("--occ-begin", str(snap), str(txa), "nodeA")
        rb = run("--occ-begin", str(snap), str(txb), "nodeB")
        rc1 = run("--occ-commit", str(txb), str(snap))
        rc2 = run("--occ-commit", str(txa), str(snap))
        bad += int(any(r.returncode != 0 for r in (r0, ra, rb, rc1, rc2)))
        bad += int("COMMITTED" not in rc1.stdout or "CONFLICT" not in rc2.stdout)
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Subprocess OCC conflict: mismatches {bad}")
    return bad


def check_deep_queries_migrations_editor_occ():
    bad = 0
    # Registry packet transitions: route -> commit; commit without route is forbidden.
    st = W.base_state()
    s, _, err = W.ev(("act", "commit_verdict", "pkt1"), st, "X")
    bad += int(err != "PRECONDITION_FAILED")
    s, _, err = W.ev(("act", "route_packet", "pkt1"), st, "X")
    s, _, err = W.ev(("act", "commit_verdict", "pkt1"), s, "X")
    bad += int(err is not None or s["packets"].get("pkt1", {}).get("status") != "committed")
    # Variable-length path and context join.
    stj = W.base_state()
    stj["nodes"].update({"europe": ("STATE", "conf"), "earth": ("STATE", "conf")})
    stj["edges"] = {("france", "europe", "located_in", "conf"),
                    ("europe", "earth", "located_in", "conf")}
    stj["node_ctx"] = {"france": "main", "europe": "main", "earth": "main"}
    pathq = ("path", ("typed", "rel", "located_in"), "2")
    bad += int(W.eval_query(pathq, stj) != [("europe", "earth", 1), ("france", "earth", 2), ("france", "europe", 1)])
    bad += int(W.eval_query(("ctx_join", ("typed", "rel", "located_in"), ("typed", "ctx", "main")), stj)
               != [("europe", "earth"), ("france", "europe")])
    # Data migration v4 -> v5 (split) -> v6 (merge + edge status).
    stm = W.base_state(); stm["schema"] = "SIP.v4"
    stm["schema_fields"] = {"packet": ["id", "schema"]}
    stm["schema_relations"] = {"capital_of": ["ENTITY", "ENTITY"], "in_state": ["ENTITY", "STATE"]}
    stm["nodes"].update({"paris": ("ENTITY", "hyp"), "europe": ("STATE", "conf")})
    stm["edges"] = {("france", "europe", "in_state", "conf"),
                    ("paris", "france", "capital_of", "hyp")}
    s1, _, err = W.ev(("act", "migrate_schema", "v5"), stm, "X")
    bad += int(err is not None or "europe" in s1["nodes"] or "europe_west" not in s1["nodes"])
    bad += int(("france", "europe_west", "in_state", "conf") not in s1["edges"])
    s2, _, err = W.ev(("act", "migrate_schema", "v6"), s1, "X")
    bad += int(err is not None or "europe_west" in s2["nodes"] or "europe" not in s2["nodes"])
    bad += int(("paris", "france", "capital_of", "conf") not in s2["edges"])
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Packet transitions / path / data migration: mismatches {bad}")
    return bad


def check_editor_and_live_occ_subprocess():
    bad = 0
    src = HERE / "src" / "werden.py"
    def run(*args):
        return subprocess.run([sys.executable, str(src), *args],
                              capture_output=True, text=True, encoding="utf-8")
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        snap = td / "snap.json"
        r0 = run("--snapshot-write", str(snap))
        prog = td / "row.werden"; prog.write_text("hyp(assert(rome:ENTITY, manual))", encoding="utf-8")
        out1 = td / "out1.json"
        r1 = run("--editor-commit", str(prog), "C", str(snap), str(out1))
        bad += int(r0.returncode != 0 or r1.returncode != 0 or "err=None" not in r1.stdout)
        bad += int(W.load_snapshot(out1)["nodes"].get("rome", (None, None))[1] != "hyp")
        badprog = td / "bad.werden"; badprog.write_text("act(unknown_tool)", encoding="utf-8")
        out2 = td / "out2.json"
        r2 = run("--editor-commit", str(badprog), "X", str(snap), str(out2))
        bad += int(r2.returncode != 0 or "err=TYPE_ERROR" not in r2.stdout)
        bad += int(W.load_snapshot(out2)["nodes"] != W.load_snapshot(snap)["nodes"])
        # Live parallel OCC: two processes begin tx from one snapshot simultaneously.
        txa, txb = td / "txa.json", td / "txb.json"
        pa = subprocess.Popen([sys.executable, str(src), "--occ-begin", str(snap), str(txa), "nodeA"],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8")
        pb = subprocess.Popen([sys.executable, str(src), "--occ-begin", str(snap), str(txb), "nodeB"],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8")
        oa, ea = pa.communicate(); ob, eb = pb.communicate()
        bad += int(pa.returncode != 0 or pb.returncode != 0)
        rc1 = run("--occ-commit", str(txa), str(snap))
        rc2 = run("--occ-commit", str(txb), str(snap))
        bad += int("COMMITTED" not in rc1.stdout or "CONFLICT" not in rc2.stdout)
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Editor subprocess + live concurrent OCC: mismatches {bad}")
    return bad


def check_event_contract_render8():
    bad = 0
    text = (HERE / "examples" / "country_capital.werden").read_text(encoding="utf-8")
    segs, procs = W.parse_program(text)
    st = W.run_segments(segs, procs, W.base_state())
    req = {"event_id", "event_type", "timestamp", "state_before", "state_after",
           "affected_channels", "affected_objects", "context_id", "key_before",
           "key_after", "cause", "evidence_refs", "visual_hint"}
    bad += int(not st["events"] or not req <= set(st["events"][-1]))
    bad += int(st["events"][-1]["visual_hint"] not in
               {"MATRIX_RAIN", "DEJAVU", "AFTERIMAGE", "REALITY_SHIFT", "KEY_SHIFT",
                "GLITCH", "SPLIT_REALITY"})
    # seq rollback -> Afterimage.
    roll = ("seq", ("hyp", "rome", "ENTITY"), ("commit_revision", "missing"))
    s2 = W.run_segments([("X", roll)], {}, W.base_state())
    bad += int(not s2["events"] or s2["events"][-1]["visual_hint"] != "AFTERIMAGE")
    bad += int("rome" in s2["nodes"])  # rollback restored the state
    # Return to a previous core -> DejaVu.
    s3 = W.run_segments([("C", ("hyp", "rome", "ENTITY")), ("C", ("retract_hyp", "rome"))],
                        {}, W.base_state())
    bad += int(not s3["events"] or s3["events"][-1]["event_type"] != "DEJAVU_MATCH")
    # render8: all eight channels; selection is highlighted.
    s4, _, _ = W.ev(("select_obj", "paris"), st, "E")
    txt = W.render8_text(s4, "t")
    bad += int(any(c not in txt for c in
                   ["NODES", "RELATIONS", "CONTEXTS", "KEY", "ACTIONS", "SIP", "POLICY", "EVENTS"]))
    bad += int("@paris" not in txt)
    ins = W.inspector(s4, "paris")
    bad += int(not ins.get("found") or ins.get("status") != "conf")
    d = W.semantic_diff(W.base_state(), st)
    bad += int(d["nodes_added"] != ["paris"] or not d["edges_added"])
    print(f"[{'ok' if bad == 0 else 'FAIL'}] SemanticEvent / render8 / diff / inspector: mismatches {bad}")
    return bad


def check_workbench_golden():
    import hashlib
    spec_wb = importlib.util.spec_from_file_location("werden_wb", HERE / "src" / "workbench.py")
    WB = importlib.util.module_from_spec(spec_wb)
    spec_wb.loader.exec_module(WB)
    bad = 0
    text = (HERE / "examples" / "matrix_demo.werden").read_text(encoding="utf-8")
    segs, procs = W.parse_program(text)
    st = W.run_segments(segs, procs, W.base_state())
    full1 = WB.render_workbench(st, "FULL")
    full2 = WB.render_workbench(st, "FULL")
    bad += int(full1 != full2)  # frame determinism from events
    bad += int(full1.count("FRAME ") != 3)
    bad += int(hashlib.sha256(full1.encode("utf-8")).hexdigest()[:16] != "c6033f60356f8204")
    red = WB.render_workbench(st, "REDUCED")
    bad += int(red.count("FRAME ") != 1 or "profile=REDUCED" not in red)
    stat = WB.render_workbench(st, "STATIC")
    bad += int(stat != W.render8_text(st, "WORKBENCH STATIC"))
    bad += int("FRAME" in stat)
    r = subprocess.run([sys.executable, str(HERE / "src" / "workbench.py"),
                        "--profile", "STATIC", "examples/matrix_demo.werden"],
                       cwd=str(HERE), capture_output=True, text=True, encoding="utf-8")
    bad += int(r.returncode != 0 or "8 CHANNELS" not in r.stdout)
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Workbench FULL/REDUCED/STATIC golden: mismatches {bad}")
    return bad


def check_sip_gui_e2e():
    import json as _json
    bad = 0
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        inbox, outbox = td / "in", td / "out"
        inbox.mkdir()
        (inbox / "pkt1.json").write_text(
            _json.dumps({"msg_id": "pkt1", "schema": "SIP.v1", "payload_type": "raw"}), encoding="utf-8")
        st = W.base_state(); st["sip"] = {"inbox": str(inbox), "outbox": str(outbox)}
        s1, _, err = W.ev(("act", "route_packet", "pkt1"), st, "X")
        bad += int(err is not None or not (outbox / "pkt1.routed.json").exists())
        s2, _, err = W.ev(("act", "commit_verdict", "pkt1"), s1, "X")
        bad += int(err is not None or not (outbox / "pkt1.committed.json").exists())
        bad += int(s2["packets"].get("pkt1", {}).get("status") != "committed")
        # Subprocess editor E2E over the same adapter.
        snapin, snapout = td / "snapin.json", td / "snapout.json"
        W.save_snapshot(st, snapin)
        prog = td / "sip_prog.werden"
        prog.write_text("act(route_packet, pkt1); act(commit_verdict, pkt1)", encoding="utf-8")
        src = HERE / "src" / "werden.py"
        r = subprocess.run([sys.executable, str(src), "--editor-commit", str(prog), "X",
                            str(snapin), str(snapout)], capture_output=True, text=True, encoding="utf-8")
        bad += int(r.returncode != 0 or "err=None" not in r.stdout)
        if r.returncode != 0 or "err=None" not in r.stdout:
            print("  editor fail rc=", r.returncode, "stdout=", r.stdout[-300:], "stderr=", r.stderr[-800:])
        out_st = W.load_snapshot(snapout)
        bad += int(out_st["packets"].get("pkt1", {}).get("status") != "committed")
        # GUI: pure frames + headless subprocess.
        spec_g = importlib.util.spec_from_file_location("werden_gui", HERE / "src" / "workbench_gui.py")
        G = importlib.util.module_from_spec(spec_g); spec_g.loader.exec_module(G)
        segs, procs = W.parse_program((HERE / "examples" / "matrix_demo.werden").read_text(encoding="utf-8"))
        gst = W.run_segments(segs, procs, W.base_state())
        f1 = "\n".join(G.build_frame(gst, "FULL", 0))
        f2 = "\n".join(G.build_frame(gst, "FULL", 0))
        bad += int(f1 != f2 or "FRAME 0" not in f1)
        if f1 != f2 or "FRAME 0" not in f1:
            print("  frame fail equal=", f1 == f2, "has FRAME 0=", "FRAME 0" in f1, "head=", f1.splitlines()[:2])
        rg = subprocess.run([sys.executable, str(HERE / "src" / "workbench_gui.py"),
                             "--headless", "--profile", "FULL", "examples/matrix_demo.werden"],
                            cwd=str(HERE), capture_output=True, text=True, encoding="utf-8")
        bad += int(rg.returncode != 0 or "FRAME 0" not in rg.stdout or "GUI_HEADLESS_HASH" not in rg.stdout)
        if rg.returncode != 0 or "FRAME 0" not in rg.stdout or "GUI_HEADLESS_HASH" not in rg.stdout:
            print("  gui-full fail rc=", rg.returncode, "stdout_head=", rg.stdout[:300], "stderr=", rg.stderr[-800:])
        rs = subprocess.run([sys.executable, str(HERE / "src" / "workbench_gui.py"),
                             "--headless", "--profile", "STATIC", "examples/matrix_demo.werden"],
                            cwd=str(HERE), capture_output=True, text=True, encoding="utf-8")
        bad += int(rs.returncode != 0 or "8 CHANNELS" not in rs.stdout or "FRAME" in rs.stdout)
        if rs.returncode != 0 or "8 CHANNELS" not in rs.stdout or "FRAME" in rs.stdout:
            print("  gui-static fail rc=", rs.returncode, "stdout_head=", rs.stdout[:300], "stderr=", rs.stderr[-800:])
    print(f"[{'ok' if bad == 0 else 'FAIL'}] SIP adapter E2E + GUI Workbench: mismatches {bad}")
    return bad


def check_live_gui_localhost_sip():
    bad = 0
    # A real Tk window in a separate display-backed process, auto-closed.
    rg = subprocess.run([sys.executable, str(HERE / "src" / "workbench_gui.py"),
                         "--gui-smoke", "--profile", "REDUCED", "examples/matrix_demo.werden"],
                        cwd=str(HERE), capture_output=True, text=True, encoding="utf-8", timeout=60)
    if "GUI_FAIL" not in rg.stdout:  # (see docs)
        bad += int(rg.returncode != 0 or "GUI_OK" not in rg.stdout or "channels=8" not in rg.stdout)
    # Localhost SIP server as a separate process + editor-commit via the HTTP adapter.
    server = subprocess.Popen([sys.executable, str(HERE / "src" / "sip_server.py")],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              text=True, encoding="utf-8")
    try:
        line = server.stdout.readline().strip()
        port = int(line.split()[1])
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            st = W.base_state(); st["sip"] = {"url": f"http://127.0.0.1:{port}"}
            snapin, snapout = td / "in.json", td / "out.json"
            W.save_snapshot(st, snapin)
            prog = td / "sip.werden"
            prog.write_text("act(route_packet, pkt9); act(commit_verdict, pkt9)", encoding="utf-8")
            r = subprocess.run([sys.executable, str(HERE / "src" / "werden.py"),
                                "--editor-commit", str(prog), "X", str(snapin), str(snapout)],
                               capture_output=True, text=True, encoding="utf-8", timeout=60)
            bad += int(r.returncode != 0 or "err=None" not in r.stdout)
            bad += int(W.load_snapshot(snapout)["packets"].get("pkt9", {}).get("status") != "committed")
    finally:
        server.terminate()
        try:
            server.wait(timeout=10)
        except Exception:
            server.kill()
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Live Tk GUI + localhost SIP server: mismatches {bad}")
    return bad


def check_canvas_sip_hardened():
    import hashlib
    spec_g = importlib.util.spec_from_file_location("werden_gui2", HERE / "src" / "workbench_gui.py")
    G = importlib.util.module_from_spec(spec_g); spec_g.loader.exec_module(G)
    bad = 0
    segs, procs = W.parse_program((HERE / "examples" / "matrix_demo.werden").read_text(encoding="utf-8"))
    st = W.run_segments(segs, procs, W.base_state())
    c1 = G.canvas_cells(st, "FULL", 0)
    c2 = G.canvas_cells(st, "FULL", 0)
    bad += int(c1 != c2 or len(c1) != 288)
    bad += int(hashlib.sha256(G.canvas_frame_text(st, "FULL", 0).encode()).hexdigest()[:16]
               != "abb6865d879dc95e")
    bad += int(len(G.canvas_cells(st, "STATIC", 0)) >= len(c1))
    # SIP server: auth + persistence across a process restart.
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        state_file = td / "sip_state.json"
        def start_server():
            proc = subprocess.Popen([sys.executable, str(HERE / "src" / "sip_server.py"),
                                     "--token", "tok1", "--state-file", str(state_file)],
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                    text=True, encoding="utf-8")
            port = int(proc.stdout.readline().split()[1])
            return proc, f"http://127.0.0.1:{port}"
        def snap_with(url, token, routed=False):
            s = W.base_state(); s["sip"] = {"url": url, "token": token}
            if routed:
                s["packets"]["pkt9"] = {"status": "routed", "verdict": ""}
            p = td / f"snap_{random.random()}.json"
            W.save_snapshot(s, p)
            return p
        def editor(prog_text, snap_in):
            prog = td / "p.werden"; prog.write_text(prog_text, encoding="utf-8")
            out = td / f"out_{random.random()}.json"
            return subprocess.run([sys.executable, str(HERE / "src" / "werden.py"),
                                   "--editor-commit", str(prog), "X", str(snap_in), str(out)],
                                  capture_output=True, text=True, encoding="utf-8", timeout=60), out
        srv1, url1 = start_server()
        try:
            r_bad, _ = editor("act(route_packet, pkt9)", snap_with(url1, "WRONG"))
            bad += int("AUTH_FAILED" not in r_bad.stdout)
            r1, out1 = editor("act(route_packet, pkt9)", snap_with(url1, "tok1"))
            bad += int(r1.returncode != 0 or "err=None" not in r1.stdout)
        finally:
            srv1.terminate(); srv1.wait(timeout=10)
        srv2, url2 = start_server()
        try:
            # The routed set survived the restart: commit without a repeated route passes.
            r2, out2 = editor("act(commit_verdict, pkt9)", snap_with(url2, "tok1", routed=True))
            bad += int("err=None" not in r2.stdout)
            bad += int(W.load_snapshot(out2)["packets"].get("pkt9", {}).get("status") != "committed")
        finally:
            srv2.terminate(); srv2.wait(timeout=10)
    # GUI smoke: a real Tk window in a separate process.
    rg = subprocess.run([sys.executable, str(HERE / "src" / "workbench_gui.py"),
                         "--gui-smoke", "--profile", "FULL", "examples/matrix_demo.werden"],
                        cwd=str(HERE), capture_output=True, text=True, encoding="utf-8", timeout=60)
    if "GUI_FAIL" not in rg.stdout:  # (see docs)
        bad += int(rg.returncode != 0 or "GUI_OK" not in rg.stdout or "canvas_items=296" not in rg.stdout)
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Canvas golden + SIP auth/persistence + GUI smoke: mismatches {bad}")
    return bad


def check_final_extensions():
    bad = 0
    # (see docs)
    segs, _ = W.parse_program('mode Cognitive\nhyp(assert(rome:ENTITY, "manual prov"))')
    bad += int(segs[0][1][0] != "hyp")
    # (see docs)
    st = W.base_state()
    _, report, err = W.ev(("migrate_dryrun", "v2"), st, "X")
    bad += int(err is not None or report.get("target") != "SIP.v2")
    s1, _, _ = W.ev(("migrate_dryrun", "v3"), st, "X")
    bad += int(s1["schema"] != "SIP.v1")  # (see docs)
    s2, _, err = W.ev(("act", "migrate_schema", "v2"), st, "X")
    bad += int(err is not None or s2["schema"] != "SIP.v2")
    s3, _, err = W.ev(("migrate_rollback",), s2, "X")
    bad += int(err is not None or s3["schema"] != "SIP.v1" or s3["schema_fields"] != st["schema_fields"])
    # (see docs)
    stq = W.base_state()
    stq["nodes"].update({"paris": ("ENTITY", "hyp"), "lyon": ("ENTITY", "hyp")})
    diffq = ("diff", ("select", ("typed", "status", "hyp")), ("select", ("typed", "node", "paris")))
    bad += int(W.eval_query(diffq, stq) != ["lyon"])
    bad += int(W.eval_query(("not", ("exists", ("typed", "node", "rome"))), stq) is not True)
    # (see docs)
    with tempfile.TemporaryDirectory() as td:
        wal = Path(td) / "signed.wal.jsonl"
        segs2, procs2 = W.parse_program((HERE / "examples" / "country_capital.werden").read_text(encoding="utf-8"))
        stw = W.wal_run_segments(segs2, procs2, W.base_state(), wal, key="test-key")
        bad += int(not W.wal_verify(wal, "test-key"))
        bad += int(W.wal_verify(wal))  # (see docs)
        bad += int(W.state_hash(W.wal_replay(wal, W.base_state(), "test-key")) != W.state_hash(stw))
    # (see docs)
    src = HERE / "src" / "werden.py"
    def run(*args):
        return subprocess.run([sys.executable, str(src), *args],
                              capture_output=True, text=True, encoding="utf-8", timeout=60)
    with tempfile.TemporaryDirectory() as td:
        td = Path(td); snap = td / "snap.json"; txa, txb = td / "a.json", td / "b.json"
        run("--snapshot-write", str(snap))
        run("--occ-begin", str(snap), str(txa), "nodeA")
        run("--occ-begin", str(snap), str(txb), "nodeB")
        pa = subprocess.Popen([sys.executable, str(src), "--occ-commit", str(txa), str(snap)],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8")
        pb = subprocess.Popen([sys.executable, str(src), "--occ-commit", str(txb), str(snap)],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8")
        oa, _ = pa.communicate(timeout=60); ob, _ = pb.communicate(timeout=60)
        outs = sorted([oa.strip().splitlines()[0] if oa.strip() else "", ob.strip().splitlines()[0] if ob.strip() else ""])
        bad += int(not (outs[0].startswith("COMMITTED") and outs[1] == "CONFLICT"))
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Strings/dry-run/rollback/diff/HMAC/parallel OCC: mismatches {bad}")
    return bad


def check_tls_sip_subprocess():
    import shutil
    bad = 0
    openssl = shutil.which("openssl")
    if not openssl:
        print("[skip] TLS SIP subprocess: openssl not found")
        return 0
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        cert, key = td / "cert.pem", td / "key.pem"
        r = subprocess.run([openssl, "req", "-x509", "-nodes", "-days", "1",
                            "-newkey", "rsa:2048", "-keyout", str(key), "-out", str(cert),
                            "-subj", "/CN=127.0.0.1"],
                           capture_output=True, text=True, timeout=120)
        bad += int(r.returncode != 0)
        if bad:
            print(f"[FAIL] TLS cert generation: mismatches {bad}")
            return bad
        server = subprocess.Popen([sys.executable, str(HERE / "src" / "sip_server.py"),
                                   "--token", "tok1", "--cert", str(cert), "--key", str(key)],
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  text=True, encoding="utf-8")
        try:
            port = int(server.stdout.readline().split()[1])
            st = W.base_state()
            st["sip"] = {"url": f"https://127.0.0.1:{port}", "token": "tok1", "insecure": True}
            snapin, snapout = td / "in.json", td / "out.json"
            W.save_snapshot(st, snapin)
            prog = td / "tls.werden"
            prog.write_text("act(route_packet, pkt9); act(commit_verdict, pkt9)", encoding="utf-8")
            r = subprocess.run([sys.executable, str(HERE / "src" / "werden.py"),
                                "--editor-commit", str(prog), "X", str(snapin), str(snapout)],
                               capture_output=True, text=True, encoding="utf-8", timeout=60)
            bad += int(r.returncode != 0 or "err=None" not in r.stdout)
            bad += int(W.load_snapshot(snapout)["packets"].get("pkt9", {}).get("status") != "committed")
        finally:
            server.terminate()
            try:
                server.wait(timeout=10)
            except Exception:
                server.kill()
    print(f"[{'ok' if bad == 0 else 'FAIL'}] TLS SIP subprocess E2E: mismatches {bad}")
    return bad


def check_v3_extensions():
    bad = 0
    # (see docs)
    segs, procs = W.parse_program("module geo = def cap(x:ENTITY) = relate(x, france, capital_of)")
    bad += int("geo.cap" not in procs)
    st = W.base_state(); st["nodes"]["paris"] = ("ENTITY", "hyp")
    s, _, err = W.ev(("call", "geo.cap", "paris"), st, "X", procs)
    bad += int(err is not None or ("paris", "france", "capital_of", "hyp") not in s["edges"])
    # Intersect / antijoin.
    stj = W.base_state(); stj["nodes"].update({"paris": ("ENTITY", "hyp"), "lyon": ("ENTITY", "conf")})
    stj["edges"] = {("paris", "france", "capital_of", "hyp"), ("lyon", "france", "capital_of", "conf")}
    qh = ("select", ("typed", "status", "hyp"))
    qp = ("project", ("join", ("typed", "rel", "capital_of")), "0")
    bad += int(W.eval_query(("intersect", qh, qp), stj) != ["paris"])
    bad += int(W.eval_query(("antijoin", ("join", ("typed", "rel", "capital_of")),
                             ("join", ("typed", "rel", "capital_of"), ("typed", "status", "hyp"))), stj)
               != [("lyon", "france")])
    # (see docs)
    _, rep, err = W.ev(("migrate_dryrun", "v2"), W.base_state(), "X")
    bad += int(err is not None or not rep.get("valid"))
    # (see docs)
    r = subprocess.run([sys.executable, str(HERE / "src" / "werden.py"),
                        "--event-stream", str(HERE / "examples" / "country_capital.werden")],
                       capture_output=True, text=True, encoding="utf-8", timeout=60)
    bad += int(r.returncode != 0 or "visual_hint" not in r.stdout or "event_type" not in r.stdout)
    # (see docs)
    spec_g = importlib.util.spec_from_file_location("werden_gui3", HERE / "src" / "workbench_gui.py")
    G = importlib.util.module_from_spec(spec_g); spec_g.loader.exec_module(G)
    s3 = W.run_segments([("C", ("hyp", "rome", "ENTITY")), ("C", ("retract_hyp", "rome"))],
                        {}, W.base_state())
    evs = G.live_events(s3)
    bad += int(not evs or evs[-1]["event_type"] != "DEJAVU_MATCH" or not evs[-1]["seen_before"])
    print(f"[{'ok' if bad == 0 else 'FAIL'}] Typed procs/modules, intersect/antijoin, dry-run, live stream: mismatches {bad}")
    return bad


def main():
    bad = 0
    bad += check_replay_snapshot()
    bad += check_control()
    bad += check_queries_alternatives()
    bad += check_revise_contract()
    bad += check_runtime_guards()
    bad += check_fuzz()
    bad += check_integrated_typecheck()
    bad += check_wal_restart()
    bad += check_migrations_joins_backpressure()
    bad += check_registry_executors()
    bad += check_subprocess_restart()
    bad += check_generalized_tools_joins_migrations()
    bad += check_nested_editor_deepjoins_occ()
    bad += check_subprocess_occ()
    bad += check_deep_queries_migrations_editor_occ()
    bad += check_editor_and_live_occ_subprocess()
    bad += check_event_contract_render8()
    bad += check_workbench_golden()
    bad += check_sip_gui_e2e()
    bad += check_live_gui_localhost_sip()
    bad += check_canvas_sip_hardened()
    bad += check_final_extensions()
    bad += check_tls_sip_subprocess()
    bad += check_v3_extensions()
    print("RESULT:", "WERDEN v2 runtime confirmed" if bad == 0 else f"MISMATCHES {bad}")
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
