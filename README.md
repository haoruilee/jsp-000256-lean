# JSP-000256 — Formal Proof of Erdős Problem #305

A complete, clean-room, zero-`sorry` Lean 4 formalization of **Erdős Problem #305** (`JSP-000256`):

> Let $D(a, b)$ denote the smallest maximum denominator among all representations of $a/b$ as a sum of distinct unit fractions $1/n_1 + \cdots + 1/n_k$, and let $D(b) = \max_{1 \le a < b} D(a, b)$. Then
> $$D(b) \ll b (\log b)^{1 + o(1)}.$$

The problem was posed by Bleicher and Erdős (`[BlEr76]`, no later than 1980), resolved by Yokota (`[Yo88]`), and given an elementary Fourier-analytic reduction by Liu and Sawhney (`[LiSa24]`). This formalization proves the bound unconditionally using **pure Mathlib4** (`leanprover/lean4:v4.36.0`, `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries).

## Main Theorems

In [`Solution.lean`](Solution.lean) (matching [`Challenge.lean`](Challenge.lean) and `FormalConjectures/ErdosProblems/305.lean` verbatim):

```lean
namespace Erdos305

noncomputable def D (a b : ℕ) : ℕ :=
  sInf {B | ∃ E : Finset ℕ, 0 ∉ E ∧ (∀ n ∈ E, n ≤ B) ∧
    ∑ n ∈ E, (1 : ℚ) / n = a / b}

noncomputable def Dmax (b : ℕ) : ℕ := (Finset.Ico 1 b).sup fun a ↦ D a b

theorem erdos_305 : ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
      (Dmax b : ℝ) ≤ C * b * (log b) ^ (1 + δ b)

end Erdos305
```

In [`JSP000256/Main.lean`](JSP000256/Main.lean) (re-exported by [`JSP000256.lean`](JSP000256.lean)): `JSP000256.erdos_305_proof` (with explicit constant `C = 40` and `δ(b) = 28 * log(log(log b)) / log(log b)` for `b ≥ 16`).

In [`verification/SemanticBridge.lean`](verification/SemanticBridge.lean): `JSP000256.Bridge.fc_erdos_305_bridge`.

## Proof Architecture

| Module | Role |
|---|---|
| `JSP000256/Primes.lean` | Elementary Chebyshev/primorial bounds (`primorial_le_exp`, `eventually_primorial_ge`), `primesUpTo` lower bound, and prime density in `(L, 10L]`. |
| `JSP000256/Smooth.lean` | Parameter definitions (`SParam N = ⌊N / (log N)^26⌋`, `KParam N = ⌊N / (log N)^6⌋`, `BParam N = ⌈10^6 log log N⌉`), smooth set bounds (`eventually_smoothSet_bounds`), and smooth multiple existence with up to 5 prime factors (`eventually_exists_smooth_multiple`). |
| `JSP000256/Fourier.lean` | Self-contained Bernoulli Fourier representation (`prob_int_eq_fourier`), Chernoff tail bound (`bernoulli_tail_le`), phase Taylor bound (`phase_taylor_bound`), inner/outer major arcs, minor-arc decay/divisor counting (`minor_decay`, `minor_pick_r`, `minor_get_x`, `minor_for_q`, `minor_sum_tail`, `minor_arc_le`), and `eventually_exists_unit_frac_smooth`. |
| `JSP000256/Main.lean` | Reduction from arbitrary `a/b` (`1 ≤ a < b`) to smooth-denominator unit fraction representations with `NParam b = ⌈10 (log b) (log log b)^27⌉`, yielding `eventually_Dmax_le_mul_NParam` and `JSP000256.erdos_305_proof`. |
| `verification/SemanticBridge.lean` | Semantic bridge restating the verbatim `FormalConjectures/ErdosProblems/305.lean` target (`JSP000256.Bridge.fc_erdos_305_bridge`). |
| `Challenge.lean` / `Solution.lean` | Palomar comparator pair (`comparator.json`) targeting `Erdos305.erdos_305`. |

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Dependencies**: pure 9-package `mathlib4` pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Immutable Proof Commit A**: `cfb5b3c451a0b8474b04ca1e1284ced4911eea20` (PR #1 server-signed merge `0cc60e58b767c1f3eb68912064dc9070f3c124fe`, born-immutable release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000256-lean/releases/tag/v1.0.0-proof))
- **Reports**: [`verification/lean-verify-report.md`](verification/lean-verify-report.md) and [`verification/multi-kernel-report.md`](verification/multi-kernel-report.md)

```bash
lake build Challenge JSP000256 verification.SemanticBridge Solution
lake env lean --trust=0 -DwarningAsError=true JSP000256/Primes.lean JSP000256/Smooth.lean JSP000256/Fourier.lean JSP000256/Main.lean JSP000256.lean Solution.lean verification/SemanticBridge.lean
```

All three target/bridge declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, and passed per-leaf `leanchecker` (6/6 leaf modules), `Kernel.Environment.replay` (`trustLevel := 0`), `audit.py` (`standard_axioms_only`), `con-ron --verified --jobs=8` (`33,254` declarations, `8.66s`), and `nanoda_bin 0.4.17` (`34,892` declarations, `12.01s`).

## Attribution

- **Mathematical background**: M. N. Bleicher and P. Erdős, *Denominators of Egyptian fractions*, J. Number Theory 8 (1976), 157–168; H. Yokota, *On a problem of Bleicher and Erdős*, J. Number Theory 30 (1988), 198–207; clean-room proof inspired by Section 3–4 of Y. P. Liu and M. Sawhney, *On further questions regarding unit fractions*, `arXiv:2404.07113` (2024), simplified to a prime-only primorial modulus with `S = ⌊N / (log N)^26⌋`.
- **Lean 4 formalization**: `@haoruilee` (clean-room pure-Mathlib formalization).
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`THIRD_PARTY.md`](THIRD_PARTY.md)).
