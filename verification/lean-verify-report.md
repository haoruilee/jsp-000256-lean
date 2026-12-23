# Pre-Submission `lean-verify` Report — JSP-000256 (Erdős Problem #305)

## Verdict

**Verification passed.**

At immutable proof commit **`cfb5b3c451a0b8474b04ca1e1284ced4911eea20`** (`https://github.com/haoruilee/jsp-000256-lean`, PR #1 server-signed merge `0cc60e58b767c1f3eb68912064dc9070f3c124fe` with identical git tree, born-immutable release tag `v1.0.0-proof`), the pure-Mathlib Lean 4 (`v4.36.0`) formalization completely and unconditionally proves **Erdős Problem #305** (`JSP-000256`, Bleicher–Erdős / Yokota 1988):

1. **Exact `FormalConjectures` / Palomar target (`Challenge.lean` / `Solution.lean`)**:
   - `Erdos305.erdos_305 : ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop, (Dmax b : ℝ) ≤ C * b * (log b) ^ (1 + δ b)`
2. **Semantic bridge (`verification/SemanticBridge.lean`)**:
   - `JSP000256.Bridge.fc_erdos_305_bridge`
3. **Core proof theorem (`JSP000256/Main.lean`)**:
   - `JSP000256.erdos_305_proof`

All targets build cleanly (`lake build Challenge JSP000256 verification.SemanticBridge Solution`, 18,268 jobs, wall `0:17.53`, peak RSS `3,115,740 KB`; zero errors, zero warnings outside the intended `Challenge.lean:50:8: declaration uses 'sorry'`), pass `lake env lean --trust=0 -DwarningAsError=true` across all 7 non-Challenge `.lean` files, pass independent per-leaf `leanchecker` replay across all 6 non-Challenge leaf modules (`JSP000256.Primes`, `JSP000256.Smooth`, `JSP000256.Fourier`, `JSP000256.Main`, `verification.SemanticBridge`, `Solution`, exit code 0), pass `Kernel.Environment.replay` (`trustLevel := 0`) on `JSP000256`, `verification.SemanticBridge`, and `Solution`, pass the official `skills/lean-verify/scripts/audit.py` target-scoped audit (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true` across all 3 declarations), and depend strictly on `[propext, Classical.choice, Quot.sound]`.

*(Note: commits on `main` after `0cc60e58b767c1f3eb68912064dc9070f3c124fe` add only `README.md`, verification reports, and the CI workflow; every proof, library, bridge, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, toolchain, and manifest file remains bit-for-bit identical to immutable Proof Commit A `cfb5b3c451a0b8474b04ca1e1284ced4911eea20`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000256` (`problems/catalog-0201-0300.md#JSP-000256`) records Erdős Problem #305 (*"How small can the largest denominator be in a representation of a given positive rational number by distinct unit fractions?"*, proposed no later than 1980, solved by H. Yokota in 1988).
   - `Challenge.lean` (55 lines / 2,027 bytes) and `Solution.lean` match `FormalConjectures/ErdosProblems/305.lean` verbatim (`Erdos305.D`, `Erdos305.Dmax`, `Erdos305.erdos_305`).
2. **Did the specified commit actually pass verification?** **Yes.**
   - Exact Proof Commit A: `cfb5b3c451a0b8474b04ca1e1284ced4911eea20` (`2026-12-23T07:13:13+00:00`); PR #1 server-signed merge: `0cc60e58b767c1f3eb68912064dc9070f3c124fe` (`git diff` empty).
   - `lake build Challenge JSP000256 verification.SemanticBridge Solution` (18,268 jobs) exited `0` with only the intended `Challenge.lean:50:8` `sorry` warning (no `manifest out of date` warnings).
   - `lake env lean --trust=0 -DwarningAsError=true` exited `0` on all 7 non-Challenge `.lean` files.
   - `leanchecker` exited `0` on all 6 non-Challenge leaf modules (`Primes`, `Smooth`, `Fourier`, `Main`, `verification.SemanticBridge`, `Solution`).
   - `Kernel.Environment.replay` (`trustLevel := 0`) printed `REPLAY_OK` on `JSP000256`, `verification.SemanticBridge`, and `Solution`.
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`, `manifest_sha256: 7ce34396489436faf690ae9ad12dc85274f9e99b5518978861ba1abffd6c5d0f`) passed (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`) at PR #1 merge `0cc60e58b767c1f3eb68912064dc9070f3c124fe` (identical tree to Commit A `cfb5b3c451a0b8474b04ca1e1284ced4911eea20`).
   - Independent 3-kernel replay (`con-ron --verified --jobs=8` and `nanoda_bin 0.4.17`) also passed; see [`multi-kernel-report.md`](multi-kernel-report.md).
3. **Does it fully prove the target theorem?** **Yes.**
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere outside `Challenge.lean`.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Provenance

- **Static & statement review**: Completed against `JSP-000256` (`problems/catalog-0201-0300.md`), `[BlEr76]`, `[Yo88]`, `[LiSa24]`, and `FormalConjectures/ErdosProblems/305.lean`.
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0`, `lake build`, `#print axioms` (`--trust=0`), and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external kernel replay**: `lake env lean --trust=0 -DwarningAsError=true` passed (exit code 0) on all 7 non-Challenge `.lean` files, `leanchecker` passed on all 6 leaf modules, `Kernel.Environment.replay` passed on umbrella/bridge/solution modules, and both `con-ron` and `nanoda_bin` accepted the target-scoped exported environment.
- **Cache provenance**: Pure 9-package `mathlib4` dependency (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries) used standard upstream Mathlib `.olean` artifacts; all `JSP000256.*`, `verification.*`, `Challenge`, and `Solution` modules were compiled locally from clean source.

## Target & File Hashes (Commit `cfb5b3c451a0b8474b04ca1e1284ced4911eea20`)

- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `c857e139e5195c22f2d3f68c26db009dacf18eca6297ba6a5b64b4f8fd30b406`
- `lake-manifest.json`: `008f7d06ddbccd00637cd8c506e22751609b6d4e0d3fd85232d52ac05e4e813b`
- `JSP000256.lean`: `f795f858425be850697c99cb3f4c524b6b48ce61f4b9f0ec060160fd024ca60d`
- `JSP000256/Primes.lean`: `5cec740ccb3d1fecdc537d1fd298de27602dc47be324e7647e9c2f35fb9e121a`
- `JSP000256/Smooth.lean`: `215d356bd7053b631c01ad7fb50d8a8d5523bd32d40e2d474f6f5bfac0c1f08d`
- `JSP000256/Fourier.lean`: `bbdf02f64e9bfe43648f97eaae935b21352f8503b391a2da02b003f487820f9e`
- `JSP000256/Main.lean`: `438b62b13629b4b4e0fbc1c4cf80665e6e84b7f750462f09af0518d235f960e9`
- `verification/SemanticBridge.lean`: `0390366511dbb78e237fa96ce838654e591b13c9f5a2eb46eea37af702736c52`
- `Challenge.lean`: `76a291875b962356169f4340e4b42a526d951d1a8936ac0b4247c2771b9178cb`
- `Solution.lean`: `123c4c84c563195d8410f80d9247d1fc0e8a5460d5e7ad266bb0517aca7b900f`
- `comparator.json`: `3d684373d520564c2c60946c5181765832782c9ba7f5c3182db4dcce5963b87b`
- `formalization.yaml`: `de052533672f3a163121ed137afd870844b9f0ef8bbe559bc4a01140700840d3`
- `THIRD_PARTY.md`: `6545c76b5a0af3271d54a869d62886db1b32d5befb242041ea03abe4c65cbd76`

| Target Declaration | Role | Status | Transitive Axioms |
| --- | --- | --- | --- |
| `Erdos305.erdos_305` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000256.Bridge.fc_erdos_305_bridge` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000256.erdos_305_proof` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
