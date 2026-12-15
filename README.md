# werden-lang

Werden is an experimental language project exploring the possibility of representing meaning as a dynamic process rather than a static structure.

Grounded in dialectical principles, continuous transformation and a German-Russian conceptual foundation, Werden aims to investigate a language in which semantic structures emerge, interact, contradict, transform and evolve.

The project explores the intersection of language design, formal semantics, dynamic systems, philosophy and artificial intelligence.

**Status: Research prototype.** Specification, interpreter, Workbench surface and tests;
not a production release. The ORGANISM paper is finalized separately.

Русская версия: [README.ru.md](README.ru.md)

## What WERDEN is

WERDEN is a dynamic dialectical language for programming realities. A program is not a static
text that computes a value: it is a stream of typed acts over live semantic state — observe,
hypothesize, relate, split context, execute a tool, check the postcondition, roll back or commit
a revision of the key.

```text
SEIN -> WIDERSPRUCH -> NEGATION -> AUFHEBUNG -> WERDEN
```

The Matrix surface follows the same rule: every visual effect is driven by a typed
`SemanticEvent` from the runtime. Eight channels (NODES, RELATIONS, CONTEXTS, KEY, ACTIONS,
SIP, POLICY, EVENTS) are views of one state, not eight models.

## Quick start

```powershell
$env:PYTHONIOENCODING='utf-8'
py -3 src/werden.py          # interpreter demo + matrix surface
py -3 src/workbench.py --profile FULL examples/matrix_demo.werden
py -3 tests/test_werden.py
py -3 tests/test_runtime_v2.py
```

Graphical Workbench (Tk, display required; falls back to text frames headless):

```powershell
py -3 src/workbench_gui.py --profile FULL examples/matrix_demo.werden
py -3 src/workbench_gui.py --gui-smoke --profile REDUCED examples/matrix_demo.werden
```

Local SIP adapter server:

```powershell
py -3 src/sip_server.py --token SECRET --state-file sip-state.json
```

## Layout

| Path | Contents |
|---|---|
| `src/werden.py` | Interpreter: lexer/parser, typechecker, semantics, WAL, OCC, queries, migrations |
| `src/workbench.py` | Text Matrix surface (FULL / REDUCED / STATIC) over SemanticEvents |
| `src/workbench_gui.py` | Graphical Tk Workbench, eight channels, headless fallback |
| `src/sip_server.py` | Localhost SIP adapter server with token auth and persisted state |
| `toolreg.json` | Executable tool registry descriptors and resource profiles |
| `grammar.ebnf` | Normative minimal-core grammar |
| `examples/` | Runnable `.werden` programs |
| `tests/` | Finite-model and runtime integration tests (incl. subprocess restart/OCC) |
| `docs/` | Concept and formalization PDFs/TeX, catalogs, surface spec, sources |

## Documentation

- `docs/werden-concept.pdf` — concept: programming as intervention, interface as reality.
- `docs/werden-formal.pdf` — formalization: syntax, typing, semantics, transactions, runtime guarantees.
- `docs/catalogs.md`, `docs/surface.md`, `docs/sources.md` — tool/resource catalogs, surface input spec, provenance of decisions.

## License

AGPL-3.0 (see `LICENSE`).
