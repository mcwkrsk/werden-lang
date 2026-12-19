"""
WERDEN Workbench surface (v2): runnable 8-channel terminal surface.

Profiles:
- FULL    — matrix rain from three deterministic event-driven frames;
- REDUCED — one event-highlighted frame without rain;
- STATIC  — state table (the same render8), without motion.

The surface is built from SemanticEvents and interpreter state, not from raw log text:
effects come from event visual hints; channels come from affected state entities.

# (translated; see docs)
  py -3 src/workbench.py --profile FULL examples/matrix_demo.werden
  py -3 src/workbench.py --profile STATIC examples/country_capital.werden
  py -3 src/workbench.py --golden examples/matrix_demo.werden
"""
import hashlib
import importlib.util
import random
import sys
from pathlib import Path

_here = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("werden_src", _here / "werden.py")
W = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(W)

CHANNELS = ["NODES", "RELATIONS", "CONTEXTS", "KEY", "ACTIONS", "SIP", "POLICY", "EVENTS"]
GLYPHS = "アカサタナハマヤラワ0123456789ABCDEF<>=+*"
EFFECT_MARK = {
    "MATRIX_RAIN": ":",
    "DEJAVU": "?",
    "AFTERIMAGE": "!",
    "REALITY_SHIFT": "#",
    "KEY_SHIFT": "%",
    "GLITCH": "X",
    "SPLIT_REALITY": "/",
}


def channel_items(st):
    sel = st.get("selected")
    def mark(obj, status):
        return ("@" if obj == sel else ("*" if status == "conf" else "~")) + str(obj)
    nodes = [f"{mark(k, v[1])}:{v[0]}@{st.get('node_ctx', {}).get(k, 'main')}"
             for k, v in sorted(st["nodes"].items())]
    rels = [f"{'*' if x[3] == 'conf' else '~'}{x[0]}-{x[2]}->{x[1]}" for x in sorted(st["edges"])]
    ctxs = [f"{a}:{b}" for a, b in sorted(st.get("pending", []))] + \
           [f"ctx:{k}={v}" for k, v in sorted(st.get("node_ctx", {}).items())]
    keys = [f"key={list(st.get('key', ()))}",
            f"revisions:{len(st.get('explanations', []))}"] + \
           [f"cand:{k}" for k in sorted(st.get("candidates", {}))]
    acts = [str(x) for x in st.get("log", [])[-6:]]
    sip = [f"schema={st.get('schema')}"] + \
          [f"{k}:{v.get('status')}" for k, v in sorted(st.get("packets", {}).items())] + \
          [f"fields:{','.join(st.get('schema_fields', {}).get('packet', []))}"]
    pol = [f"{t}:{'allow' if st.get('p', {}).get(t) else 'deny'}" for t in sorted(st.get("p", {}))] + \
          [f"step:{st.get('_step', 0)}"]
    evs = []
    for e in st.get("events", [])[-6:]:
        evs.append(f"{e['event_id']}:{e['event_type']}:{e['visual_hint']}{EFFECT_MARK.get(e['visual_hint'], ':')}")
    return {
        "NODES": nodes, "RELATIONS": rels, "CONTEXTS": ctxs, "KEY": keys,
        "ACTIONS": acts, "SIP": sip, "POLICY": pol, "EVENTS": evs,
    }


def _frame(st, frame_no, profile):
    items = channel_items(st)
    seed_src = "|".join(e["event_id"] + e["visual_hint"] for e in st.get("events", [])) or "genesis"
    rng = random.Random(hashlib.sha256(f"{seed_src}:{frame_no}".encode()).hexdigest())
    width = 6
    rows = 6
    lines = [f"FRAME {frame_no} profile={profile}"]
    for ch in CHANNELS:
        col = list(items[ch])
        cells = []
        for r in range(rows):
            if profile == "FULL":
                if r < len(col):
                    cells.append(col[r])
                else:
                    cells.append("".join(rng.choice(GLYPHS) for _ in range(width)))
            else:  # REDUCED: real state elements only, no rain
                cells.append(col[r] if r < len(col) else "")
        lines.append(f"{ch:9s} " + " | ".join(c.ljust(max(width, len(c))) for c in cells))
    hints = ",".join(sorted({e["visual_hint"] for e in st.get("events", [])}))
    lines.append(f"hints: {hints}")
    return "\n".join(lines)


def render_workbench(st, profile="FULL"):
    profile = profile.upper()
    if profile == "STATIC":
        return W.render8_text(st, "WORKBENCH STATIC")
    if profile == "REDUCED":
        return _frame(st, 0, "REDUCED")
    if profile == "FULL":
        return "\n".join(_frame(st, f, "FULL") for f in range(3))
    raise ValueError(f"unknown profile: {profile}")


def run_program(path, profile="STATIC"):
    segs, procs = W.parse_program(Path(path).read_text(encoding="utf-8"))
    st = W.run_segments(segs, procs, W.base_state())
    return render_workbench(st, profile), st


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if "--version" in argv:
        print("werden-workbench 0.2.1")
        return 0
    profile = "STATIC"
    golden = False
    files = []
    i = 0
    while i < len(argv):
        if argv[i] == "--profile":
            profile = argv[i + 1]; i += 2
        elif argv[i] == "--golden":
            golden = True; i += 1
        else:
            files.append(argv[i]); i += 1
    here = Path(__file__).resolve().parents[1]
    path = Path(files[0]) if files else here / "examples" / "matrix_demo.werden"
    if not path.is_absolute():
        cand = here / "examples" / path.name
        if cand.exists():
            path = cand
    out, _st = run_program(path, profile)
    if golden:
        print(hashlib.sha256(out.encode("utf-8")).hexdigest()[:16])
    sys.stdout.buffer.write((out + "\n").encode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
