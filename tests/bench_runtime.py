"""
WERDEN runtime benchmarks (not correctness gates).

Measures: parse+run of the country example (200x), WAL append+replay (50 segments),
parser fuzz over 20000 random lines. Prints timings; asserts determinism of hashes.

Run:  py -3 tests/bench_runtime.py
"""
import importlib.util
import random
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("werden_src", HERE / "src" / "werden.py")
W = importlib.util.module_from_spec(spec)
spec.loader.exec_module(W)


def main():
    text = (HERE / "examples" / "country_capital.werden").read_text(encoding="utf-8")
    segs, procs = W.parse_program(text)
    t0 = time.perf_counter()
    hashes = set()
    for _ in range(200):
        hashes.add(W.state_hash(W.run_segments(segs, procs, W.base_state())))
    t_run = time.perf_counter() - t0
    assert len(hashes) == 1, "non-deterministic run"

    with tempfile.TemporaryDirectory() as td:
        wal = Path(td) / "bench.wal.jsonl"
        t0 = time.perf_counter()
        st = W.wal_run_segments(segs, procs, W.base_state(), wal, key="bench-key")
        replayed = W.wal_replay(wal, W.base_state(), "bench-key")
        t_wal = time.perf_counter() - t0
        assert W.state_hash(replayed) == W.state_hash(st)
        assert W.wal_verify(wal, "bench-key")

    rng = random.Random(11)
    alphabet = "abc();:,_=modefinsqx "
    t0 = time.perf_counter()
    rejected = 0
    for _ in range(20000):
        s = "".join(rng.choice(alphabet) for _ in range(rng.randint(0, 40)))
        try:
            W.parse_program(s)
        except ValueError:
            rejected += 1
    t_fuzz = time.perf_counter() - t0

    print(f"run_segments x200: {t_run:.3f}s ({t_run/200*1000:.2f} ms/run) hash={next(iter(hashes))[:12]}")
    print(f"wal append+replay: {t_wal:.3f}s")
    print(f"parser fuzz x20000: {t_fuzz:.3f}s rejected={rejected}")
    print("BENCH OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
