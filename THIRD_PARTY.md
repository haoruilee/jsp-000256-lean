# Third-Party Notices

## Statement Source
- `Challenge.lean` reproduces the problem statement of Erdős Problem #305
  from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/305.lean`),
  licensed under the Apache License, Version 2.0.

## Dependencies
- Lean toolchain: `leanprover/lean4:v4.36.0` (Apache-2.0).
- Mathlib4 (`rev = fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Apache-2.0) and its
  8 standard transitive packages (`plausible`, `LeanSearchClient`, `importGraph`,
  `proofwidgets`, `aesop`, `Qq`, `batteries`, `Cli`).
- Zero `FormalPapers`, `TauCeti`, `PaperLib`, or `cslib` dependencies.

## Proof Attribution
- Clean-room Lean 4 proof authored for JSP-000256. Mathematical approach inspired
  by the elementary Fourier-analytic reduction in Y. P. Liu and M. Sawhney,
  *On further questions regarding unit fractions* (`arXiv:2404.07113`, 2024),
  simplified to a prime-only primorial modulus with `S = ⌊N / (log N)^26⌋`.
