# WERDEN Lean formalization

`Werden.lean` — Lean 4 (core library only, no Mathlib dependency) formal core:

- key identification as an equivalence relation (`Identifies`);
- accumulation in relational form (same identification ⇔ indistinguishable);
- embedding section lemmas: injective `φ`, surjective `ψ`, transitivity by composition;
- mode grades (Expressive/Cognitive/Executable) and admission monotonicity skeleton.

Status honesty: the file contains definitions, abstract lemmas proved from the
section equation, and `decide`-checked finite witnesses where stated. It is a
kernel-checkable companion to the paper appendix and the exhaustive Python
finite-model tests, not a full Mathlib formalization of matrix rank/kernel
theory. Elaboration requires a Lean toolchain (`lean`/`lake`), which is not
installed in the current environment; run:

```powershell
lean lean/Werden.lean
```
