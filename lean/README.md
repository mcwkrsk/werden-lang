# WERDEN Lean formalization

`Werden.lean` — Lean 4 (core library only, no Mathlib dependency) formal core:

- key identification as an equivalence relation (`Identifies`);
- accumulation in relational form (same identification ⇔ indistinguishable);
- embedding section lemmas: injective `φ`, surjective `ψ`, transitivity by composition;
- mode grades (Expressive/Cognitive/Executable) and admission monotonicity skeleton.

Status: kernel-checked with Lean 4.37.1 (`lean lean/Werden.lean` exits 0, no
errors). `#print axioms` shows `injective_of_section` and `embedding_trans`
depend on no axioms; finite `decide` witnesses may depend on `propext` only.
This is a companion to the paper appendix and the exhaustive Python
finite-model tests, not a full Mathlib formalization of matrix rank/kernel
theory (that remains future work).
