"""
Graphical WERDEN Workbench (8 channels, SemanticEvent-driven).

GUI: Tkinter, eight channel columns over the state.
# (translated; see docs)
REDUCED — one frame per refresh, STATIC — motionless table.

Headless mode (no display or --headless): prints the same frames as text.
The text frame engine is shared with workbench.py: channel_items + render8_text.

# (translated; see docs)
  py -3 src/workbench_gui.py [--profile FULL|REDUCED|STATIC] [--headless] [example.werden]
"""
import hashlib
import importlib.util
import sys
from pathlib import Path

_here = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("werden_wb", _here / "workbench.py")
WB = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(WB)
W = WB.W

CHANNELS = WB.CHANNELS


def canvas_cells(st, profile="FULL", frame_no=0):
    """Deterministic canvas cells from SemanticEvents and state.

    Return a list of (x, y, char, level, channel): x = channel*3+subchannel, y = row.
    FULL: channel data on top, seeded glyph rain below from event hashes.
    REDUCED/STATIC: real state elements only.
    """
    import hashlib as _hl
    import random as _random
    profile = profile.upper()
    items = WB.channel_items(st)
    seed_src = "|".join(e["event_id"] + e["visual_hint"] for e in st.get("events", [])) or "genesis"
    rng = _random.Random(_hl.sha256(f"{seed_src}:{profile}:{frame_no}".encode()).hexdigest())
    affected = set()
    for e in st.get("events", [])[-3:]:
        affected.update(e.get("affected_channels", []))
    cells = []
    for ci, ch in enumerate(CHANNELS):
        for sub in range(3):
            for row in range(12):
                if sub == 0 and row < len(items[ch]):
                    text = items[ch][row]
                    level = 3 if ch in affected else 2
                    cells.append((ci * 3 + sub, row, text[:1] or " ", level, ch))
                elif profile == "FULL":
                    level = 2 if ch in affected else 1
                    cells.append((ci * 3 + sub, row, rng.choice(WB.GLYPHS), level, ch))
    return cells


def canvas_frame_text(st, profile="FULL", frame_no=0):
    cells = canvas_cells(st, profile, frame_no)
    grid = {}
    for x, y, ch, level, _chan in cells:
        grid[(x, y)] = ch
    lines = [f"FRAME {frame_no} profile={profile.upper()} canvas"]
    lines.append(" ".join(ch.ljust(3)[:3] for ch in CHANNELS))
    for y in range(12):
        lines.append(" ".join(grid.get((x, y), " ") for x in range(24)))
    hints = ",".join(sorted({e["visual_hint"] for e in st.get("events", [])}))
    lines.append(f"hints: {hints}")
    return "\n".join(lines)


def build_frame(st, profile="FULL", frame_no=0):
    """Pure frame function: state + profile + frame number -> GUI lines."""
    if profile.upper() == "STATIC":
        return W.render8_text(st, "WORKBENCH STATIC").splitlines()
    lines = WB._frame(st, frame_no, profile.upper()).splitlines()
    return lines


def live_events(st):
    # (translated; see docs)
    hist = list(st.get("core_history") or [])
    return [
        {"event_id": e["event_id"], "event_type": e["event_type"],
         "visual_hint": e["visual_hint"], "state_after": e["state_after"],
         "seen_before": e["state_after"] in hist[:-1]}
        for e in st.get("events", [])
    ]


def run_state(example_path):
    segs, procs = W.parse_program(Path(example_path).read_text(encoding="utf-8"))
    return W.run_segments(segs, procs, W.base_state())


def headless_render(st, profile):
    if profile.upper() == "STATIC":
        return W.render8_text(st, "WORKBENCH STATIC")
    if profile.upper() == "FULL":
        return "\n".join(canvas_frame_text(st, "FULL", f) for f in range(3))
    return canvas_frame_text(st, profile.upper(), 0)


class WorkbenchGui:
    def __init__(self, st, profile="FULL"):
        import tkinter as tk
        self.tk = tk
        self.st = st
        self.profile = profile.upper()
        self.frame_no = 0
        self.root = tk.Tk()
        self.root.title("WERDEN Workbench")
        self.canvas = tk.Canvas(self.root, width=900, height=230, bg="black")
        self.canvas.pack(side="top", fill="both", expand=True)
        self.cols = {}
        for ch in CHANNELS:
            frame = tk.Frame(self.root)
            frame.pack(side="left", fill="both", expand=True)
            tk.Label(frame, text=ch, font=("Consolas", 9, "bold")).pack()
            txt = tk.Text(frame, width=22, height=18, font=("Consolas", 9))
            txt.pack(fill="both", expand=True)
            self.cols[ch] = txt
        bar = tk.Frame(self.root)
        bar.pack(side="bottom", fill="x")
        for p in ("FULL", "REDUCED", "STATIC"):
            tk.Button(bar, text=p, command=lambda p=p: self.set_profile(p)).pack(side="left")
        self.refresh()

    def set_profile(self, profile):
        self.profile = profile.upper()
        self.refresh()

    def draw_canvas(self):
        self.canvas.delete("all")
        colors = {3: "#8dff9a", 2: "#35c759", 1: "#14532d"}
        for ci, ch in enumerate(CHANNELS):
            self.canvas.create_text(30 + ci * 110, 12, text=ch, fill="#7dff9a",
                                    font=("Consolas", 9, "bold"))
        for x, y, ch, level, _chan in canvas_cells(self.st, self.profile, self.frame_no):
            self.canvas.create_text(14 + x * 18, 30 + y * 17, text=ch,
                                    fill=colors.get(level, "#35c759"),
                                    font=("Consolas", 11))

    def refresh(self):
        self.draw_canvas()
        items = WB.channel_items(self.st)
        for ch in CHANNELS:
            txt = self.cols[ch]
            txt.delete("1.0", "end")
            lines = items[ch]
            if self.profile == "FULL" and lines:
                k = self.frame_no % len(lines)
                lines = lines[k:] + lines[:k]  # deterministic stream shift
            txt.insert("end", "\n".join(lines))
        if self.profile == "FULL":
            self.frame_no += 1
            self.root.after(700, self.refresh)

    def run(self):
        self.root.mainloop()


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if "--version" in argv:
        print("werden-gui 0.2.1")
        return 0
    profile = "STATIC"
    headless = "--headless" in argv
    smoke = "--gui-smoke" in argv
    files = []
    i = 0
    while i < len(argv):
        if argv[i] == "--profile":
            profile = argv[i + 1]; i += 2
        elif argv[i] in ("--headless", "--gui-smoke"):
            i += 1
        else:
            files.append(argv[i]); i += 1
    here = Path(__file__).resolve().parents[1]
    path = Path(files[0]) if files else here / "examples" / "matrix_demo.werden"
    if not path.is_absolute():
        cand = here / "examples" / path.name
        if cand.exists():
            path = cand
    st = run_state(path)
    if smoke:
        try:
            gui = WorkbenchGui(st, profile)
            gui.root.withdraw()
            gui.root.update_idletasks()
            gui.root.update()
            title = gui.root.title()
            size = f"{gui.root.winfo_width()}x{gui.root.winfo_height()}"
            n_items = len(gui.canvas.find_all())
            gui.root.destroy()
            print(f"GUI_OK title={title} size={size} channels={len(CHANNELS)} profile={profile} "
                  f"canvas_items={n_items}")
            return 0
        except Exception as ex:
            print(f"GUI_FAIL {type(ex).__name__}: {ex}")
            return 2
    if headless:
        out = headless_render(st, profile)
        sys.stdout.buffer.write((out + "\n").encode("utf-8"))
        print(f"GUI_HEADLESS_HASH {hashlib.sha256(out.encode('utf-8')).hexdigest()[:16]}")
        return 0
    try:
        gui = WorkbenchGui(st, profile)
    except Exception as ex:
        print(f"HEADLESS_FALLBACK {type(ex).__name__}: {ex}")
        print(headless_render(st, profile))
        return 0
    gui.run()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
