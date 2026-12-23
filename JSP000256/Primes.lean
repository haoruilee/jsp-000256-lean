module
/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
public import Mathlib

@[expose] public section

/-!
# Elementary Prime Estimates for JSP-000256 (Erdős Problem #305)

Self-contained Chebyshev lower bounds (`θ(x) ≥ 3x/5`), primorial bounds,
Mertens' first theorem (`|∑_{p≤n} (log p)/p - log n| ≤ 11`), harmonic prime
sum bounds (`∑_{p≤n} 1/p ≤ 50 log log n + 100`), `∑_{p≤n} 1/p² ≤ 0.48`,
and the average order of `ω(n)`.
-/

open Finset Real Filter
open scoped Nat BigOperators

namespace JSP000256

/-- Prime numbers in `[1, n]`. -/
def primesUpTo (n : ℕ) : Finset ℕ := (Icc 1 n).filter Nat.Prime

/-- `primorial n` equals `∏ p ∈ primesUpTo n, p`. -/
theorem primorial_eq_prod_primesUpTo (n : ℕ) :
    primorial n = ∏ p ∈ primesUpTo n, p := by
  rw [primorial, primesUpTo]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2.pos, Nat.lt_succ_iff.mp h1⟩, h2⟩,
    fun ⟨⟨_, h1⟩, h2⟩ => ⟨Nat.lt_succ_iff.mpr h1, h2⟩⟩

theorem primesUpTo_eq_primesLE (n : ℕ) : primesUpTo n = Nat.primesLE n := by
  ext p
  simp only [primesUpTo, Nat.primesLE, Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨Nat.lt_succ_iff.mpr h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨⟨h2.pos, Nat.lt_succ_iff.mp h1⟩, h2⟩⟩

theorem theta_eq_sum_primesUpTo (n : ℕ) :
    Chebyshev.theta n = ∑ p ∈ primesUpTo n, Real.log p := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, primesUpTo_eq_primesLE]

/-- Upper bound `primorial n ≤ exp (log 4 * n)`. -/
theorem primorial_le_exp (n : ℕ) :
    (primorial n : ℝ) ≤ Real.exp (Real.log 4 * n) := by
  have hpos : (0 : ℝ) < primorial n := by exact_mod_cast primorial_pos n
  rw [← Real.log_le_iff_le_exp hpos]
  have hth := Chebyshev.theta_eq_log_primorial (n : ℝ)
  rw [Nat.floor_natCast] at hth
  rw [← hth]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)

/-- Elementary `psi x - theta x` upper bound via `theta_le_log4_mul_x`. -/
theorem psi_sub_theta_le (n : ℕ) (hn : 2 ≤ n) :
    Chebyshev.psi n - Chebyshev.theta n ≤
      (Real.log n / Real.log 2) * Real.log 4 * Real.sqrt n := by
  have hx : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Chebyshev.psi_eq_sum_theta hx]
  set N := ⌊Real.log n / Real.log 2⌋₊
  have hN1 : 1 ≤ N := by
    rw [Nat.one_le_floor_iff, one_le_div (Real.log_pos (by norm_num))]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hsplit : Icc 1 N = insert 1 (Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, sum_insert (by simp)]
  have h1 : Chebyshev.theta ((n : ℝ) ^ ((1 : ℝ) / (1 : ℕ))) = Chebyshev.theta n := by simp
  rw [h1, add_sub_cancel_left]
  have hterm : ∀ k ∈ Icc 2 N,
      Chebyshev.theta ((n : ℝ) ^ ((1 : ℝ) / k)) ≤ Real.log 4 * Real.sqrt n := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow_le : (n : ℝ) ^ ((1 : ℝ) / k) ≤ Real.sqrt n := by
      rw [Real.sqrt_eq_rpow]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk2)
    calc Chebyshev.theta ((n : ℝ) ^ ((1 : ℝ) / k))
        ≤ Chebyshev.theta (Real.sqrt n) := Chebyshev.theta_mono hpow_le
      _ ≤ Real.log 4 * Real.sqrt n := Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg _)
  calc ∑ k ∈ Icc 2 N, Chebyshev.theta ((n : ℝ) ^ ((1 : ℝ) / k))
      ≤ ∑ _k ∈ Icc 2 N, (Real.log 4 * Real.sqrt n) := sum_le_sum hterm
    _ = ((Icc 2 N).card : ℝ) * (Real.log 4 * Real.sqrt n) := by simp
    _ ≤ (N : ℝ) * (Real.log 4 * Real.sqrt n) := by
        gcongr
        have : (Icc 2 N).card ≤ N := by simp
        exact_mod_cast this
    _ ≤ (Real.log n / Real.log 2) * (Real.log 4 * Real.sqrt n) := by
        gcongr
        exact Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
          (Real.log_nonneg (by norm_num)))
    _ = (Real.log n / Real.log 2) * Real.log 4 * Real.sqrt n := by ring

/-- For all sufficiently large `n`, `3 * n / 5 ≤ θ n`. -/
theorem eventually_theta_ge : ∀ᶠ n : ℕ in atTop, (3 / 5 : ℝ) * n ≤ Chebyshev.theta n := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsmall : Tendsto (fun n : ℕ =>
      ((Real.log n / Real.log 2) * Real.log 4 * Real.sqrt n) / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (nhds 0) := by
      have h0 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
      refine h0.congr fun x => by simp [Real.sqrt_eq_rpow]
    have h2 : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (nhds 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ =>
        (Real.log 4 / Real.log 2) * (Real.log n / Real.sqrt n)) atTop (nhds 0) := by
      simpa using h2.const_mul (Real.log 4 / Real.log 2)
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hs_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
    rw [← hsq]
    have hs0 : Real.sqrt n ≠ 0 := hs_pos.ne'
    have hl2 : Real.log 2 ≠ 0 := by linarith
    field_simp [hs0, hl2]
    rw [Real.sqrt_sq hs_pos.le]; ring
  filter_upwards [eventually_ge_atTop (7 : ℕ),
    hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 0.09 by norm_num))] with n hn7 hsm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpsi : Real.log 2 * n ≤ Chebyshev.psi n := by
    have h2n : ((2 : ℝ) ^ n) ≤ (Nat.lcmUpto n : ℝ) := by
      exact_mod_cast Chebyshev.two_pow_le_lcmUpto hn7
    rw [Chebyshev.psi_eq_log_lcmUpto]
    calc Real.log 2 * n = Real.log ((2 : ℝ) ^ n) := by rw [Real.log_pow]; ring
      _ ≤ Real.log (Nat.lcmUpto n : ℝ) := Real.log_le_log (by positivity) h2n
  have hdiff := psi_sub_theta_le n (by omega)
  have herr : (Real.log n / Real.log 2) * Real.log 4 * Real.sqrt n ≤ 0.09 * n := by
    have := (div_lt_iff₀ hn_pos).mp hsm; linarith
  nlinarith [hpsi, hdiff, herr, hlog2]

/-- For all sufficiently large `n`, `exp (3 * n / 5) ≤ primorial n`. -/
theorem eventually_primorial_ge :
    ∀ᶠ n : ℕ in atTop, Real.exp ((3 / 5 : ℝ) * n) ≤ (primorial n : ℝ) := by
  filter_upwards [eventually_theta_ge] with n hn
  have hpos : (0 : ℝ) < primorial n := by exact_mod_cast primorial_pos n
  rw [← Real.le_log_iff_exp_le hpos]
  have hth := Chebyshev.theta_eq_log_primorial (n : ℝ)
  rw [Nat.floor_natCast] at hth
  rw [← hth]
  exact hn

/-- Lower bound on prime count in `[1, n]`: eventually `(3/5) * n / log n ≤ |primesUpTo n|`. -/
theorem eventually_card_primesUpTo_ge :
    ∀ᶠ n : ℕ in atTop, (3 / 5 : ℝ) * n / Real.log n ≤ ((primesUpTo n).card : ℝ) := by
  filter_upwards [eventually_theta_ge, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [div_le_iff₀ hlog_pos]
  calc (3 / 5 : ℝ) * n ≤ Chebyshev.theta n := hn
    _ = ∑ p ∈ primesUpTo n, Real.log p := theta_eq_sum_primesUpTo n
    _ ≤ ∑ _p ∈ primesUpTo n, Real.log n := by
        apply sum_le_sum; intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact Real.log_le_log (by exact_mod_cast hp'.2.pos)
          (by exact_mod_cast (Finset.mem_Icc.mp hp'.1).2)
    _ = ((primesUpTo n).card : ℝ) * Real.log n := by simp

private lemma primesUpTo_sdiff (S N : ℕ) :
    primesUpTo N \ primesUpTo S = (Ioc S N).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_sdiff, primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, hp⟩, hnot⟩ =>
      ⟨⟨Nat.lt_of_not_ge fun hle => hnot ⟨⟨h1, hle⟩, hp⟩, h2⟩, hp⟩,
    fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨⟨hp.pos, h2⟩, hp⟩, fun ⟨⟨_, hle⟩, _⟩ => (Nat.not_le_of_gt h1) hle⟩⟩

private lemma primesUpTo_mono {S N : ℕ} (hSN : S ≤ N) : primesUpTo S ⊆ primesUpTo N := by
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp'.1).1, (Finset.mem_Icc.mp hp'.1).2.trans hSN⟩, hp'.2⟩

/-- Lower bound on prime count in `(L, 10 * L]`: eventually `4 * L / log (10 * L) ≤ #primes`. -/
theorem eventually_card_primes_Ioc10_ge :
    ∀ᶠ L : ℕ in atTop,
      4 * (L : ℝ) / Real.log (10 * (L : ℝ)) ≤ (((Ioc L (10 * L)).filter Nat.Prime).card : ℝ) := by
  have hlog4 : Real.log (4 : ℝ) < 1.4 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hmul : Tendsto (fun L : ℕ => 10 * L) atTop atTop :=
    tendsto_atTop_mono (fun L => show id L ≤ 10 * L by simp only [id]; omega) tendsto_id
  have h10 : ∀ᶠ L : ℕ in atTop, (3 / 5 : ℝ) * ((10 * L : ℕ) : ℝ) ≤ Chebyshev.theta ((10 * L : ℕ) : ℝ) :=
    hmul.eventually eventually_theta_ge
  filter_upwards [h10, eventually_ge_atTop (2 : ℕ)] with L hL10 hL2
  have hlog_pos : 0 < Real.log (10 * (L : ℝ)) :=
    Real.log_pos (by nlinarith [show (2 : ℝ) ≤ L by exact_mod_cast hL2])
  rw [div_le_iff₀ hlog_pos]
  have hsub : primesUpTo L ⊆ primesUpTo (10 * L) :=
    primesUpTo_mono (Nat.le_mul_of_pos_left L (by norm_num))
  have hdiff : Chebyshev.theta ((10 * L : ℕ) : ℝ) - Chebyshev.theta (L : ℝ) =
      ∑ p ∈ (Ioc L (10 * L)).filter Nat.Prime, Real.log p := by
    have hsd : ∑ p ∈ primesUpTo (10 * L) \ primesUpTo L, Real.log p +
        ∑ p ∈ primesUpTo L, Real.log p = ∑ p ∈ primesUpTo (10 * L), Real.log p :=
      Finset.sum_sdiff hsub
    rw [primesUpTo_sdiff L (10 * L)] at hsd
    rw [theta_eq_sum_primesUpTo (10 * L), theta_eq_sum_primesUpTo L]
    exact (eq_sub_of_add_eq hsd).symm
  have hthetaL : Chebyshev.theta (L : ℝ) ≤ 1.4 * L := by
    calc Chebyshev.theta (L : ℝ) ≤ Real.log 4 * L := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg L)
      _ ≤ 1.4 * L := mul_le_mul_of_nonneg_right hlog4.le (Nat.cast_nonneg L)
  have h10L_lo : 6 * (L : ℝ) ≤ Chebyshev.theta ((10 * L : ℕ) : ℝ) := by
    have hc : (3 / 5 : ℝ) * ((10 * L : ℕ) : ℝ) = 6 * (L : ℝ) := by push_cast; ring
    exact hc ▸ hL10
  have hsub_lo : 4 * (L : ℝ) ≤ Chebyshev.theta ((10 * L : ℕ) : ℝ) - Chebyshev.theta (L : ℝ) := by
    have h1 : 4 * (L : ℝ) ≤ 6 * (L : ℝ) - 1.4 * (L : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) L]
    exact h1.trans (sub_le_sub h10L_lo hthetaL)
  have hsum_ub : ∑ p ∈ (Ioc L (10 * L)).filter Nat.Prime, Real.log p ≤
      (((Ioc L (10 * L)).filter Nat.Prime).card : ℝ) * Real.log (10 * (L : ℝ)) := by
    have hle : ∑ p ∈ (Ioc L (10 * L)).filter Nat.Prime, Real.log p ≤
        ∑ _p ∈ (Ioc L (10 * L)).filter Nat.Prime, Real.log (10 * (L : ℝ)) := by
      apply sum_le_sum; intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast hp'.2.pos)
        (by have := (Finset.mem_Ioc.mp hp'.1).2; exact_mod_cast this)
    simpa using hle
  exact (hsub_lo.trans_eq hdiff).trans hsum_ub

/-- Helper: `∑ k ∈ Icc 2 n, log k / (k * (k - 1)) ≤ 8` via telescoping `1/√(k-1) - 1/√k`. -/
private lemma sum_log_div_mul_pred_le (n : ℕ) :
    ∑ k ∈ Icc 2 n, Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 8 := by
  have hstep : ∀ k ∈ Icc 2 n,
      Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 8 * (1 / Real.sqrt (k - 1 : ℕ) - 1 / Real.sqrt k) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hkm1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hs1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hkm1_pos
    have hs2 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hlog : Real.log (k : ℝ) ≤ 2 * Real.sqrt k := by
      have := Real.log_le_sub_one_of_pos hs2
      have hsq : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt k) := by
        have h1 : Real.sqrt (k : ℝ) ^ 2 = k := Real.sq_sqrt (by linarith)
        conv_lhs => rw [← h1]
        rw [Real.log_pow]; norm_num
      linarith
    have hkm1_ge : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
    have hlhs : Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 4 / ((k : ℝ) * Real.sqrt k) := by
      have h1 : Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤
          (2 * Real.sqrt k) / ((k : ℝ) * ((k : ℝ) / 2)) :=
        div_le_div₀ (by positivity) hlog (by positivity)
          (mul_le_mul_of_nonneg_left hkm1_ge (by linarith))
      have h2 : (2 * Real.sqrt k) / ((k : ℝ) * ((k : ℝ) / 2)) = 4 / ((k : ℝ) * Real.sqrt k) := by
        have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (by linarith)
        rw [div_eq_div_iff (by positivity) (by positivity)]
        nlinarith [hsq]
      linarith
    have hdiff_id : 1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt k =
        1 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt k *
          (Real.sqrt k + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
      have hsum_pos : 0 < Real.sqrt k + Real.sqrt ((k - 1 : ℕ) : ℝ) := by linarith
      have hsq1 : Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) - 1 := by
        rw [Real.sq_sqrt hkm1_pos.le, hkm1_cast]
      have hsq2 : Real.sqrt (k : ℝ) ^ 2 = k := Real.sq_sqrt (by linarith)
      field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
      nlinarith [hsq1, hsq2]
    have hdenom_le :
        Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt k * (Real.sqrt k + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
          2 * ((k : ℝ) * Real.sqrt k) := by
      have hle : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt k :=
        Real.sqrt_le_sqrt (by rw [hkm1_cast]; linarith)
      have hsq2 : Real.sqrt (k : ℝ) * Real.sqrt k = k := Real.mul_self_sqrt (by linarith)
      have hp1 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt k ≤ k := by nlinarith
      have hp2 : Real.sqrt k + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt k := by linarith
      have := mul_le_mul hp1 hp2 (by linarith) (by linarith)
      linarith
    have hrhs : 1 / (2 * ((k : ℝ) * Real.sqrt k)) ≤
        1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt k := by
      rw [hdiff_id]; exact one_div_le_one_div_of_le (by positivity) hdenom_le
    have h4eq : 8 * (1 / (2 * ((k : ℝ) * Real.sqrt k))) = 4 / ((k : ℝ) * Real.sqrt k) := by ring
    linarith [hlhs, hrhs, h4eq]
  calc ∑ k ∈ Icc 2 n, Real.log k / ((k : ℝ) * ((k : ℝ) - 1))
      ≤ ∑ k ∈ Icc 2 n, 8 * (1 / Real.sqrt (k - 1 : ℕ) - 1 / Real.sqrt k) := sum_le_sum hstep
    _ = 8 * ∑ k ∈ Icc 2 n, (1 / Real.sqrt (k - 1 : ℕ) - 1 / Real.sqrt k) := by rw [← mul_sum]
    _ ≤ 8 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        by_cases h : n < 2
        · simp [Icc_eq_empty_of_lt h]
        · have ht : ∀ m : ℕ, 1 ≤ m →
              ∑ k ∈ Icc 2 (m + 1), (1 / Real.sqrt (k - 1 : ℕ) - 1 / Real.sqrt k) =
                1 / Real.sqrt 1 - 1 / Real.sqrt (m + 1 : ℕ) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
                rw [sum_Icc_succ_top (by omega : 2 ≤ m + 1 + 1), ih]
                simp only [Nat.add_sub_cancel]
                ring
          have := ht (n - 1) (by omega)
          rw [show n - 1 + 1 = n by omega] at this
          rw [this, Real.sqrt_one]
          have : (0 : ℝ) ≤ 1 / Real.sqrt n := by positivity
          linarith
    _ = 8 := by norm_num

/-- Legendre formula: `v_p(n!) = ∑ e ∈ Icc 1 (Nat.log p n), n / p ^ e`. -/
private lemma factorization_factorial_eq_sum {n p : ℕ} (hp : p.Prime) :
    (n !).factorization p = ∑ e ∈ Icc 1 (Nat.log p n), n / p ^ e := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  have h := multiplicity_factorial (p := p) (n := n) (b := Nat.log p n + 1) (Nat.lt_succ_self _)
  rw [show Ico 1 (Nat.log p n + 1) = Icc 1 (Nat.log p n) from by
    ext e; simp] at h
  exact h

/-- Mertens' first theorem: `|∑_{p ≤ n} (log p) / p - log n| ≤ 11` for all `n ≥ 1`. -/
theorem mertens_first (n : ℕ) (hn : 1 ≤ n) :
    |∑ p ∈ primesUpTo n, Real.log p / p - Real.log n| ≤ 11 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog_fac_hi : Real.log (n ! : ℝ) ≤ n * Real.log n := by
    have h1 : (n ! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    calc Real.log (n ! : ℝ) ≤ Real.log ((n : ℝ) ^ n) :=
            Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) h1
      _ = n * Real.log n := by rw [Real.log_pow]
  have hlog_fac_lo : n * Real.log n - n ≤ Real.log (n ! : ℝ) := by
    have h1 : (n : ℝ) ^ n / (n ! : ℝ) ≤ Real.exp n :=
      Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
    have h2 : (n : ℝ) ^ n ≤ Real.exp n * (n ! : ℝ) :=
      (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)).mp h1
    have h3 : Real.log ((n : ℝ) ^ n) ≤ Real.log (Real.exp n * (n ! : ℝ)) :=
      Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by exact_mod_cast Nat.factorial_ne_zero n),
      Real.log_exp] at h3
    linarith
  have hfac_expand : Real.log (n ! : ℝ) =
      ∑ p ∈ primesUpTo n,
        (∑ e ∈ Icc 1 (Nat.log p n), ((n / p ^ e : ℕ) : ℝ)) * Real.log p := by
    have hprod : n ! = ∏ p ∈ primesUpTo n, p ^ (n !).factorization p := by
      have hsupp : (n !).factorization.support ⊆ primesUpTo n := by
        intro p hp
        have hp' := Nat.support_factorization n ! ▸ hp
        have hprime := Nat.prime_of_mem_primeFactors hp'
        have hdvd := Nat.dvd_of_mem_primeFactors hp'
        have hle : p ≤ n := hprime.dvd_factorial.mp hdvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.pos, hle⟩, hprime⟩
      have hself2 : (n !).factorization.prod (fun p k => p ^ k) = n ! :=
        Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
      calc n ! = (n !).factorization.prod (fun p k => p ^ k) := hself2.symm
        _ = ∏ p ∈ primesUpTo n, p ^ (n !).factorization p :=
            Finsupp.prod_of_support_subset _ hsupp _ (fun _ _ => pow_zero _)
    conv_lhs => rw [hprod, Nat.cast_prod]
    rw [Real.log_prod (fun p hp => by
      have hprime := (Finset.mem_filter.mp hp).2
      exact_mod_cast pow_ne_zero ((n !).factorization p) hprime.ne_zero)]
    apply sum_congr rfl
    intro p hp
    have hprime := (Finset.mem_filter.mp hp).2
    rw [Nat.cast_pow, Real.log_pow, factorization_factorial_eq_sum hprime]
    simp
  have hmain_lo : (n : ℝ) * (∑ p ∈ primesUpTo n, Real.log p / p) - Chebyshev.theta n ≤
      Real.log (n ! : ℝ) := by
    rw [hfac_expand, mul_sum, theta_eq_sum_primesUpTo, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have hprime := (Finset.mem_filter.mp hp).2
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have hle_n : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have h1_mem : 1 ∈ Icc 1 (Nat.log p n) :=
      Finset.mem_Icc.mpr ⟨le_refl _, Nat.log_pos hprime.one_lt hle_n⟩
    have hsum_ge : ((n / p : ℕ) : ℝ) ≤ ∑ e ∈ Icc 1 (Nat.log p n), ((n / p ^ e : ℕ) : ℝ) := by
      simpa using single_le_sum (f := fun e => ((n / p ^ e : ℕ) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) h1_mem
    have hdiv_ge : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hdm := Nat.div_add_mod n p
      have hmod : n % p < p := Nat.mod_lt n hprime.pos
      have hcast : (n : ℝ) = p * (n / p : ℕ) + (n % p : ℕ) := by exact_mod_cast hdm.symm
      have hmodr : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast hmod
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right (hdiv_ge.trans hsum_ge) hlogp
    have heq : (n : ℝ) * (Real.log p / p) - Real.log p = ((n : ℝ) / p - 1) * Real.log p := by ring
    linarith [hmul, heq]
  have hmain_hi : Real.log (n ! : ℝ) ≤
      (n : ℝ) * (∑ p ∈ primesUpTo n, Real.log p / p) + 8 * n := by
    rw [hfac_expand, mul_sum]
    have hper : ∀ p ∈ primesUpTo n,
        (∑ e ∈ Icc 1 (Nat.log p n), ((n / p ^ e : ℕ) : ℝ)) * Real.log p ≤
          (n : ℝ) * (Real.log p / p) + (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hprime := (Finset.mem_filter.mp hp).2
      have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
      have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
      have hsum_le : ∑ e ∈ Icc 1 (Nat.log p n), ((n / p ^ e : ℕ) : ℝ) ≤
          (n : ℝ) * (1 / p + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        have h1 : ∑ e ∈ Icc 1 (Nat.log p n), ((n / p ^ e : ℕ) : ℝ) ≤
            (n : ℝ) * ∑ e ∈ Icc 1 (Nat.log p n), (1 : ℝ) / (p : ℝ) ^ e := by
          rw [mul_sum]; apply sum_le_sum; intro e _
          have := Nat.cast_div_le (α := ℝ) (m := n) (n := p ^ e)
          simpa [div_eq_mul_inv] using this
        have hgeom : ∑ e ∈ Icc 1 (Nat.log p n), (1 : ℝ) / (p : ℝ) ^ e ≤
            1 / p + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have hr_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
          have hr_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          have hshift : ∑ e ∈ Icc 1 (Nat.log p n), (1 : ℝ) / (p : ℝ) ^ e =
              ∑ j ∈ range (Nat.log p n), (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ j := by
            rw [show Icc 1 (Nat.log p n) = Ico 1 (Nat.log p n + 1) from by
              ext e; simp, Finset.sum_Ico_eq_sum_range]
            simp only [Nat.add_sub_cancel]
            apply sum_congr rfl; intro j _
            simp [add_comm 1 j, pow_succ', mul_comm, one_div]
          rw [hshift, ← mul_sum]
          have hgs : ∑ j ∈ range (Nat.log p n), ((p : ℝ)⁻¹) ^ j ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
            rw [geom_sum_eq hr_lt.ne]
            have hneg : (p : ℝ)⁻¹ - 1 ≠ 0 := by linarith
            have hpos : 1 - (p : ℝ)⁻¹ ≠ 0 := by linarith
            have heq : ((p : ℝ)⁻¹ ^ Nat.log p n - 1) / ((p : ℝ)⁻¹ - 1) =
                (1 - (p : ℝ)⁻¹ ^ Nat.log p n) / (1 - (p : ℝ)⁻¹) := by
              rw [div_eq_div_iff hneg hpos]; ring
            rw [heq, show (1 - (p : ℝ)⁻¹)⁻¹ = 1 / (1 - (p : ℝ)⁻¹) by ring]
            apply div_le_div_of_nonneg_right _ (by linarith)
            have : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ Nat.log p n := by positivity
            linarith
          have hid : (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ = 1 / p + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hp0, hp1]; ring
          linarith [mul_le_mul_of_nonneg_left hgs hr_nonneg, hid]
        exact h1.trans (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n))
      have hmul := mul_le_mul_of_nonneg_right hsum_le hlogp
      have heq : (n : ℝ) * (1 / p + 1 / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p =
          (n : ℝ) * (Real.log p / p) + (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
        ring
      linarith [hmul, heq]
    have hsum_err : ∑ p ∈ primesUpTo n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
      have hsub : primesUpTo n ⊆ Icc 2 n := by
        intro p hp
        have := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨this.2.two_le, (Finset.mem_Icc.mp this.1).2⟩
      calc ∑ p ∈ primesUpTo n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
          ≤ ∑ k ∈ Icc 2 n, Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) :=
              sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
                have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
                apply div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
        _ ≤ 8 := sum_log_div_mul_pred_le n
    calc ∑ p ∈ primesUpTo n,
            (∑ e ∈ Icc 1 (Nat.log p n), ((n / p ^ e : ℕ) : ℝ)) * Real.log p
        ≤ ∑ p ∈ primesUpTo n,
            ((n : ℝ) * (Real.log p / p) + (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1)))) :=
            sum_le_sum hper
      _ = ∑ p ∈ primesUpTo n, (n : ℝ) * (Real.log p / p) +
            (n : ℝ) * ∑ p ∈ primesUpTo n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ p ∈ primesUpTo n, (n : ℝ) * (Real.log p / p) + 8 * n := by
            have := mul_le_mul_of_nonneg_left hsum_err (Nat.cast_nonneg n)
            linarith
  have htheta_hi : Chebyshev.theta n ≤ 2 * n := by
    have h4 : Real.log (4 : ℝ) < 2 := by
      have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    calc Chebyshev.theta n ≤ Real.log 4 * n := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
      _ ≤ 2 * n := by gcongr
  rw [abs_le]
  constructor
  · have := le_of_mul_le_mul_left (show (n : ℝ) * (Real.log n - 9) ≤
        (n : ℝ) * ∑ p ∈ primesUpTo n, Real.log p / p by linarith [hlog_fac_lo, hmain_hi]) hn_pos
    linarith
  · have := le_of_mul_le_mul_left (show (n : ℝ) * ∑ p ∈ primesUpTo n, Real.log p / p ≤
        (n : ℝ) * (Real.log n + 2) by linarith [hlog_fac_hi, hmain_lo, htheta_hi]) hn_pos
    linarith

/-- Tail harmonic sum over primes in `(S, N]`. -/
theorem sum_inv_primes_Ioc_le {S N : ℕ} (hS : 2 ≤ S) (hSN : S ≤ N) :
    ∑ p ∈ (Ioc S N).filter Nat.Prime, (1 : ℝ) / p ≤
      (Real.log ((N : ℝ) / S) + 22) / Real.log S := by
  have hS_pos : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogS : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < S by omega))
  have hsub := primesUpTo_mono hSN
  have hlog_sum : ∑ p ∈ (Ioc S N).filter Nat.Prime, Real.log p / p ≤ Real.log ((N : ℝ) / S) + 22 := by
    rw [← primesUpTo_sdiff S N, Finset.sum_sdiff_eq_sub hsub]
    have hN := (abs_le.mp (mertens_first N (by omega))).2
    have hS' := (abs_le.mp (mertens_first S (by omega))).1
    rw [Real.log_div hN_pos.ne' hS_pos.ne']
    linarith
  rw [le_div_iff₀ hlogS, sum_mul]
  calc ∑ p ∈ (Ioc S N).filter Nat.Prime, (1 : ℝ) / p * Real.log S
      ≤ ∑ p ∈ (Ioc S N).filter Nat.Prime, Real.log p / p := by
          apply sum_le_sum; intro p hp
          have hp_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right
            (Real.log_le_log hS_pos (by exact_mod_cast hp_mem.1.le))
            (by exact_mod_cast (show 0 ≤ p by exact Nat.zero_le p))
    _ ≤ Real.log ((N : ℝ) / S) + 22 := hlog_sum

/-- Elementary upper bound on `∑_{p ≤ n} 1/p`: `≤ 50 * log log n + 100` for `n ≥ 3`. -/
theorem sum_inv_primes_le (n : ℕ) (hn : 3 ≤ n) :
    ∑ p ∈ primesUpTo n, (1 : ℝ) / p ≤ 50 * Real.log (Real.log n) + 100 := by
  set K := Nat.log 2 n
  have hK1 : 1 ≤ K := Nat.log_pos (by norm_num) (by omega)
  have hcover : primesUpTo n ⊆ {2} ∪ (Icc 1 K).biUnion fun k =>
      (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hple : p ≤ n := (Finset.mem_Icc.mp hp'.1).2
    have hp2 : 2 ≤ p := hp'.2.two_le
    by_cases h : p = 2
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr h)
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨Nat.log 2 (p - 1), ?_, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨Nat.log_pos (by norm_num) (by omega), Nat.log_mono_right (by omega)⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp'.2⟩
        · have := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0); omega
        · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1); omega
  have hblock : ∀ k ∈ Icc 1 K,
      ∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / p ≤ 35 / (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    have h1 := sum_inv_primes_Ioc_le h2k (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
    have hratio : ((2 ^ (k + 1) : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) = 2 := by
      push_cast; rw [pow_succ]; field_simp
    have hlog2k : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
      push_cast; rw [Real.log_pow]
    rw [hratio, hlog2k] at h1
    have hlog2_lo : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_hi : Real.log 2 < (0.70 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    calc ∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / p
        ≤ (Real.log 2 + 22) / ((k : ℝ) * Real.log 2) := h1
      _ ≤ 22.70 / (0.69 * k) :=
          div_le_div₀ (by norm_num) (by linarith) (by positivity) (by nlinarith)
      _ ≤ 35 / k := by
          rw [show (22.70 : ℝ) / (0.69 * k) = (22.70 / 0.69) / k by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hk_pos.le
  have hharm : ∑ k ∈ Icc 1 K, (1 : ℝ) / k ≤ 1 + Real.log K := by
    have hsplit : Icc 1 K = insert 1 (Icc 2 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, sum_insert (by simp)]
    simp only [Nat.cast_one, div_one]
    have ht : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Icc 2 m, (1 : ℝ) / k ≤ Real.log m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
          rw [sum_Icc_succ_top (by omega : 2 ≤ m + 1)]
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
          have hstep : (1 : ℝ) / (m + 1 : ℕ) ≤ Real.log (m + 1 : ℕ) - Real.log m := by
            have hinv : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
            rw [Real.log_div hm_pos.ne' (by positivity)] at hinv
            push_cast
            have : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
            linarith
          linarith [ih, hstep]
    linarith [ht K hK1]
  have hlogK_le : Real.log (K : ℝ) ≤ Real.log (Real.log n) + 1 := by
    have h2K : (2 : ℝ) ^ K ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hKlog2 : (K : ℝ) * Real.log 2 ≤ Real.log n := by
      have := Real.log_le_log (by positivity) h2K; rwa [Real.log_pow] at this
    have hlog2_lo : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hKle : (K : ℝ) ≤ Real.log n / Real.log 2 := (le_div_iff₀ (by linarith)).mpr hKlog2
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    calc Real.log (K : ℝ) ≤ Real.log (Real.log n / Real.log 2) :=
            Real.log_le_log (by exact_mod_cast hK1) hKle
      _ = Real.log (Real.log n) - Real.log (Real.log 2) :=
            Real.log_div hlogn_pos.ne' (by linarith)
      _ ≤ Real.log (Real.log n) + 1 := by
            have h1 : (-1 : ℝ) ≤ Real.log (Real.log 2) := by
              rw [Real.le_log_iff_exp_le (by linarith)]
              have : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
                rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
                linarith [Real.add_one_le_exp (1 : ℝ)]
              linarith
            linarith
  have hsum_union : ∀ (s₁ s₂ : Finset ℕ) (f : ℕ → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
    intro s₁ s₂ f hf
    rw [← Finset.sum_union_inter]
    linarith [Finset.sum_nonneg (s := s₁ ∩ s₂) fun x _ => hf x]
  have hsum_biU : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ) (f : ℕ → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x ∈ s.biUnion t, f x ≤ ∑ k ∈ s, ∑ x ∈ t k, f x := by
    intro s t f hf
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact (hsum_union _ _ f hf).trans (by linarith)
  calc ∑ p ∈ primesUpTo n, (1 : ℝ) / p
      ≤ ∑ p ∈ {2} ∪ (Icc 1 K).biUnion fun k => (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
          (1 : ℝ) / p := sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
    _ ≤ ∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / p +
          ∑ p ∈ (Icc 1 K).biUnion fun k => (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
            (1 : ℝ) / p := hsum_union _ _ _ (fun _ => by positivity)
    _ ≤ 1 / 2 + ∑ k ∈ Icc 1 K, ∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / p := by
          simp only [sum_singleton, Nat.cast_ofNat]
          linarith [hsum_biU (Icc 1 K) (fun k => (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)
            (fun p => (1 : ℝ) / p) (fun _ => by positivity)]
    _ ≤ 1 / 2 + ∑ k ∈ Icc 1 K, 35 / (k : ℝ) := by gcongr with k hk; exact hblock k hk
    _ = 1 / 2 + 35 * ∑ k ∈ Icc 1 K, (1 : ℝ) / k := by
          congr 1; rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    _ ≤ 1 / 2 + 35 * (1 + Real.log K) := by gcongr
    _ ≤ 1 / 2 + 35 * (2 + Real.log (Real.log n)) := by linarith [hlogK_le]
    _ = 35 * Real.log (Real.log n) + 70.5 := by ring
    _ ≤ 50 * Real.log (Real.log n) + 100 := by
          have hll : 0 ≤ Real.log (Real.log (n : ℝ)) :=
            Real.log_nonneg (by
              have : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
              calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
                _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1)
                    (this.trans (by exact_mod_cast hn)))
          linarith

/-- Elementary bound `∑_{p prime ≤ n} 1 / p² ≤ 0.48`. -/
theorem sum_inv_sq_primes_le (n : ℕ) :
    ∑ p ∈ primesUpTo n, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 0.48 := by
  have hsub : primesUpTo n ⊆ {2, 3, 5, 7, 11} ∪ (Icc 6 (n + 6)).image (fun m => 2 * m + 1) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hprime := hp'.2
    have hple : p ≤ n := (Finset.mem_Icc.mp hp'.1).2
    by_cases h12 : p ≤ 12
    · apply Finset.mem_union_left
      have hp2 : 2 ≤ p := hprime.two_le
      by_contra hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hbad : p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 := by omega
      rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hprime.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩ with h | h <;> omega
      · rcases hprime.eq_one_or_self_of_dvd 2 ⟨3, rfl⟩ with h | h <;> omega
      · rcases hprime.eq_one_or_self_of_dvd 2 ⟨4, rfl⟩ with h | h <;> omega
      · rcases hprime.eq_one_or_self_of_dvd 3 ⟨3, rfl⟩ with h | h <;> omega
      · rcases hprime.eq_one_or_self_of_dvd 2 ⟨5, rfl⟩ with h | h <;> omega
      · rcases hprime.eq_one_or_self_of_dvd 2 ⟨6, rfl⟩ with h | h <;> omega
    · apply Finset.mem_union_right
      have hodd : p % 2 = 1 := by
        have := hprime.eq_two_or_odd; omega
      exact Finset.mem_image.mpr ⟨p / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have htail : ∑ m ∈ Icc 6 (n + 6), (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ 0.05 := by
    have hstep : ∀ m ∈ Icc 6 (n + 6),
        (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
      intro m hm
      have hm6 : 6 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmr : (6 : ℝ) ≤ m := by exact_mod_cast hm6
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hm1]
      have hd1 : (m : ℝ) - 1 ≠ 0 := by linarith
      have hd2 : (m : ℝ) ≠ 0 := by linarith
      have hdiff : (1 / 4 : ℝ) * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
          1 / (4 * (m : ℝ) * ((m : ℝ) - 1)) := by field_simp [hd1, hd2]; ring
      rw [hdiff]
      push_cast
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    have htele : ∀ k : ℕ, ∑ m ∈ Icc 6 (6 + k), (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
        1 / 5 - 1 / ((6 + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
          rw [show 6 + (k + 1) = (6 + k) + 1 by omega,
            sum_Icc_succ_top (by omega : 6 ≤ 6 + k + 1), ih]
          simp only [Nat.add_sub_cancel]; ring
    calc ∑ m ∈ Icc 6 (n + 6), (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2
        ≤ ∑ m ∈ Icc 6 (n + 6), (1 / 4 : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
            sum_le_sum hstep
      _ = (1 / 4 : ℝ) * ∑ m ∈ Icc 6 (6 + n), (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
            rw [← mul_sum, Nat.add_comm n 6]
      _ = (1 / 4 : ℝ) * (1 / 5 - 1 / ((6 + n : ℕ) : ℝ)) := by rw [htele n]
      _ ≤ 0.05 := by
            have : (0 : ℝ) ≤ 1 / ((6 + n : ℕ) : ℝ) := by positivity
            linarith
  have hsum_union : ∀ (s₁ s₂ : Finset ℕ) (f : ℕ → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
    intro s₁ s₂ f hf
    rw [← Finset.sum_union_inter]
    linarith [Finset.sum_nonneg (s := s₁ ∩ s₂) fun x _ => hf x]
  have hinj : Set.InjOn (fun m : ℕ => 2 * m + 1) (Icc 6 (n + 6) : Set ℕ) := by
    intro a _ b _ h; dsimp at h; omega
  let f (p : ℕ) : ℝ := (1 : ℝ) / (p : ℝ) ^ 2
  have hf_nn : ∀ p, 0 ≤ f p := fun p => by dsimp only [f]; positivity
  let S₀ : Finset ℕ := {2, 3, 5, 7, 11}
  let T : Finset ℕ := (Icc 6 (n + 6)).image (fun m => 2 * m + 1)
  have h1 : ∑ p ∈ primesUpTo n, f p ≤ ∑ p ∈ S₀ ∪ T, f p :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf_nn _
  have h2 : ∑ p ∈ S₀ ∪ T, f p ≤ ∑ p ∈ S₀, f p + ∑ p ∈ T, f p := hsum_union S₀ T f hf_nn
  have h3 : ∑ p ∈ T, f p = ∑ m ∈ Icc 6 (n + 6), (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
    exact Finset.sum_image hinj
  have hsmall : ∑ p ∈ S₀, f p ≤ 0.43 := by
    have hs : ∑ p ∈ S₀, f p = f 2 + (f 3 + (f 5 + (f 7 + f 11))) := by
      simp only [S₀]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hs]; simp only [f]; norm_num
  have h4 : ∑ p ∈ S₀, f p + ∑ m ∈ Icc 6 (n + 6), (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ 0.48 := by
    linarith [hsmall, htail]
  exact h1.trans (h2.trans (by rw [h3]; exact h4))

/-- Helper: `card_filter` bound for multiples of `d` in `[1, N]`. -/
theorem card_dvd_Icc_le (N d : ℕ) (hd : 0 < d) :
    (((Icc 1 N).filter fun n => d ∣ n).card : ℝ) ≤ (N : ℝ) / d := by
  have hcard : ((Icc 1 N).filter fun n => d ∣ n).card ≤ N / d := by
    have hinj : ∀ a ∈ (Icc 1 N).filter (fun n => d ∣ n), a / d ∈ Icc 1 (N / d) := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp ha'.1).1 ha'.2) hd,
        Nat.div_le_div_right (Finset.mem_Icc.mp ha'.1).2⟩
    calc ((Icc 1 N).filter fun n => d ∣ n).card
        ≤ (Icc 1 (N / d)).card := by
            apply card_le_card_of_injOn (fun a => a / d) hinj
            intro a ha b hb heq
            dsimp only at heq
            have h1 : d * (a / d) = a := Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
            have h2 : d * (b / d) = b := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
            rw [← h1, ← h2, heq]
      _ = N / d := by simp
  exact (Nat.cast_le.mpr hcard).trans (Nat.cast_div_le (α := ℝ))

/-- Count of multiples of `d` in `(a, b]` is at most `(b - a) / d + 1`. -/
theorem card_dvd_Ioc_le (a b d : ℕ) (hab : a ≤ b) (hd : 0 < d) :
    (((Ioc a b).filter fun n => d ∣ n).card : ℝ) ≤ ((b - a : ℕ) : ℝ) / d + 1 := by
  have hcard : ((Ioc a b).filter fun n => d ∣ n).card ≤ (b - a) / d + 1 := by
    have hinj : ∀ x ∈ (Ioc a b).filter (fun n => d ∣ n),
        x / d ∈ Ioc (a / d) (b / d) := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hxI := Finset.mem_Ioc.mp hx'.1
      have h1 : a < d * (x / d) := by rw [Nat.mul_div_cancel' hx'.2]; exact hxI.1
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hxI.2⟩
      by_contra hle
      push Not at hle
      have := Nat.mul_le_mul_left d hle
      have := Nat.mul_div_le a d
      omega
    have hsub : (Ioc (a / d) (b / d)).card = b / d - a / d := by simp
    have hle : b / d - a / d ≤ (b - a) / d + 1 := by
      have h1 := Nat.mul_div_le b d
      have h2 := Nat.lt_div_mul_add (a := a) hd
      rw [Nat.mul_comm (a / d) d] at h2
      have h3 : d * (b / d - a / d) < (b - a) + d := by
        rw [Nat.mul_sub]
        have := Nat.mul_le_mul_left d (Nat.div_le_div_right (c := d) hab)
        omega
      have h4 := Nat.div_le_div_right (c := d) h3.le
      rw [Nat.mul_div_cancel_left _ hd] at h4
      have h5 : (b - a + d) / d = (b - a) / d + 1 := by
        rw [Nat.add_div_right _ hd]
      omega
    calc ((Ioc a b).filter fun n => d ∣ n).card
        ≤ (Ioc (a / d) (b / d)).card := by
            apply card_le_card_of_injOn (fun x => x / d) hinj
            intro x hx y hy heq
            dsimp only at heq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2,
              ← Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2, heq]
      _ = b / d - a / d := hsub
      _ ≤ (b - a) / d + 1 := hle
  calc (((Ioc a b).filter fun n => d ∣ n).card : ℝ)
      ≤ (((b - a) / d + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = (((b - a) / d : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ ((b - a : ℕ) : ℝ) / d + 1 := by linarith [Nat.cast_div_le (α := ℝ) (m := b - a) (n := d)]

/-- Sum of `ω(n)` over `[1, N]` is at most `N * ∑_{p ≤ N} 1/p`. -/
theorem sum_omega_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ) ≤
      (N : ℝ) * ∑ p ∈ primesUpTo N, (1 : ℝ) / p := by
  have hswap : ∑ n ∈ Icc 1 N, n.primeFactors.card =
      ∑ p ∈ primesUpTo N, ((Icc 1 N).filter fun n => p ∣ n).card := by
    calc ∑ n ∈ Icc 1 N, n.primeFactors.card
        = ∑ n ∈ Icc 1 N, ∑ p ∈ primesUpTo N, if p ∣ n then 1 else 0 := by
            apply sum_congr rfl; intro n hn
            have hn_pos : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
            rw [← card_filter]; congr 1; ext p
            simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
            exact ⟨fun ⟨hp, hdvd, _⟩ =>
                ⟨⟨⟨hp.pos, (Nat.le_of_dvd (by omega) hdvd).trans (Finset.mem_Icc.mp hn).2⟩, hp⟩, hdvd⟩,
              fun ⟨⟨_, hp⟩, hdvd⟩ => ⟨hp, hdvd, hn_pos⟩⟩
      _ = ∑ p ∈ primesUpTo N, ∑ n ∈ Icc 1 N, if p ∣ n then 1 else 0 := sum_comm
      _ = ∑ p ∈ primesUpTo N, ((Icc 1 N).filter fun n => p ∣ n).card := by
            apply sum_congr rfl; intro p _; rw [card_filter]
  have hcast : ∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ) =
      ∑ p ∈ primesUpTo N, (((Icc 1 N).filter fun n => p ∣ n).card : ℝ) := by
    exact_mod_cast hswap
  rw [hcast, mul_sum]
  calc ∑ p ∈ primesUpTo N, (((Icc 1 N).filter fun n => p ∣ n).card : ℝ)
      ≤ ∑ p ∈ primesUpTo N, (N : ℝ) / p :=
          sum_le_sum fun p hp => card_dvd_Icc_le N p (Finset.mem_filter.mp hp).2.pos
    _ = ∑ p ∈ primesUpTo N, (N : ℝ) * ((1 : ℝ) / p) := by
          apply sum_congr rfl; intro p _; ring

end JSP000256
