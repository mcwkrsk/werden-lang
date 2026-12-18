# WERDEN v0.2.0-preview

Research prototype: specification, interpreter, Workbench surface, SIP adapters and tests.
Not a production release.

## Highlights

- Grammar-complete interpreter with integrated typechecking, modes, transactions (incl. nested
  savepoints), budgets, idempotency and structured errors.
- Registry-driven ToolReg executors from `toolreg.json`; argument-driven `write_rel`;
  file and localhost HTTP SIP adapters with token auth and persisted server state;
  optional TLS via `--cert/--key`.
- Durable WAL with restart-replay, tamper detection and optional HMAC signing
  (`WERDEN_WAL_KEY` env or `--wal-key-file`).
- Eight-channel Workbench (text FULL/REDUCED/STATIC, Tk canvas GUI with `--gui-smoke`),
  golden-render tests, live concurrent OCC subprocess test.
- Structural schema migrations over fields, relations, types and stored graph data,
  with dry-run and rollback.

## Proofs supplement for Zenodo

Attach **`proofs-supplement-v0.2.0-preview.pdf`** — the identical file — to each of the
EN, DE and RU Zenodo records of the ORGANISM article. The proofs are mathematical and do
not depend on the article language. In the article text, reference the supplement attached
to that Zenodo record (record DOI); the GitHub repository link is secondary
(code/materials availability), because branches are mutable while the record DOI is stable.

Suggested in-text notes:

- EN: "Full proofs are provided in the supplementary proofs file attached to this Zenodo record."
- DE: "Vollständige Beweise befinden sich in der dieser Zenodo-Aufnahme beigefügten Beweisergänzung."
- RU: «Полные доказательства приведены в прикреплённом к этой записи Zenodo дополнительном файле доказательств.»

## Verification

```text
py -3 src/werden.py
py -3 tests/test_werden.py
py -3 tests/test_runtime_v2.py
py -3 tests/bench_runtime.py
py -3 src/workbench_gui.py --gui-smoke --profile FULL examples/matrix_demo.werden
```

TLS E2E runs when `openssl` is available (it is skipped, not faked, otherwise).
