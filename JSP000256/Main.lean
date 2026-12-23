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
public import JSP000256.Fourier

@[expose] public section

/-!
# Main Proof of JSP-000256 (Erdős Problem #305)

Proves `Dmax b ≤ C * b * (log b)^(1 + δ b)` with `δ b → 0`, matching the exact
statement of `FormalConjectures/ErdosProblems/305.lean` (`Erdos305.erdos_305`).
-/

open Filter Real Finset
open scoped BigOperators

namespace JSP000256

/-- Minimal largest denominator in an Egyptian fraction representation of `a / b`. -/
noncomputable def D (a b : ℕ) : ℕ :=
  sInf {B | ∃ E : Finset ℕ, 0 ∉ E ∧ (∀ n ∈ E, n ≤ B) ∧
    ∑ n ∈ E, (1 : ℚ) / n = a / b}

/-- `Dmax b = max_{1 ≤ a < b} D a b`. -/
noncomputable def Dmax (b : ℕ) : ℕ := (Finset.Ico 1 b).sup fun a ↦ D a b

/-- Helper: if `E` is a valid Egyptian representation of `a/b` with all elements `≤ B`, then `D a b ≤ B`. -/
private lemma D_le_of_rep {a b B : ℕ} {E : Finset ℕ}
    (h0 : 0 ∉ E) (hle : ∀ n ∈ E, n ≤ B) (hsum : ∑ n ∈ E, (1 : ℚ) / n = (a : ℚ) / b) :
    D a b ≤ B :=
  Nat.sInf_le ⟨E, h0, hle, hsum⟩

/-- Existence of a prime in `[L, 3 * L]` not dividing `b` (for large `L` and `b ≤ exp L`). -/
private lemma exists_prime_not_dvd_in_Ioc10 :
    ∀ᶠ L : ℕ in atTop, ∀ b : ℕ, 0 < b → (b.primeFactors.card : ℝ) <
      4 * (L : ℝ) / Real.log (10 * (L : ℝ)) →
      ∃ y ∈ (Ioc L (10 * L)).filter Nat.Prime, ¬ y ∣ b := by
  filter_upwards [eventually_card_primes_Ioc10_ge] with L hL b hb hcard
  set P := (Ioc L (10 * L)).filter Nat.Prime
  have hlt : b.primeFactors.card < P.card := by
    exact_mod_cast (lt_of_lt_of_le hcard hL)
  have hne : (P \ b.primeFactors).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_sdiff_add_card_inter P b.primeFactors
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := P) (s₂ := b.primeFactors))
    omega
  obtain ⟨y, hy⟩ := hne
  have ⟨hyP, hynot⟩ := Finset.mem_sdiff.mp hy
  refine ⟨y, hyP, fun hdvd => ?_⟩
  exact hynot (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hyP).2, hdvd, hb.ne'⟩)

/-- For large `b`, pick `N(b) = ⌈10 * (log b) * (log log b)^27⌉`. -/
noncomputable def NParam (b : ℕ) : ℕ :=
  ⌈(10 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27⌉₊

/-- Exponent excess `δ(b) = 28 * log(log(log b)) / log(log b)`. -/
noncomputable def deltaParam (b : ℕ) : ℝ :=
  if 16 ≤ b then (28 : ℝ) * Real.log (Real.log (Real.log b)) / Real.log (Real.log b) else 0

theorem tendsto_deltaParam_zero : Tendsto deltaParam atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun b : ℕ => (28 : ℝ) * (Real.log (Real.log (Real.log b)) / Real.log (Real.log b)))
      atTop (nhds 0) := by
    simpa using (h1.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).const_mul 28
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with b hb
  simp only [deltaParam, ite_eq_left hb]; ring

/-- Reduction (following Section 4 of Liu–Sawhney 2024):
eventually `Dmax b ≤ 2 * b * NParam b`. -/
private lemma eventually_prime_not_dvd_b :
    ∀ᶠ b : ℕ in atTop, ∀ L : ℕ, b / 1000000 ≤ L →
      ∃ y ∈ (Ioc L (10 * L)).filter Nat.Prime, ¬ y ∣ b ∧ y ≤ 10 * L := by
  have hL0 : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ b : ℕ, 0 < b →
      (b.primeFactors.card : ℝ) < 4 * (L : ℝ) / Real.log (10 * (L : ℝ)) →
      ∃ y ∈ (Ioc L (10 * L)).filter Nat.Prime, ¬ y ∣ b :=
    Filter.eventually_atTop.mp exists_prime_not_dvd_in_Ioc10
  obtain ⟨L₀, hL₀⟩ := hL0
  have hsmall : Tendsto (fun b : ℕ => (Real.log (b : ℝ) / Real.log 2) * Real.log (10 * (b : ℝ)) / (b : ℝ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun b : ℕ => (2 / Real.log 2) * ((Real.log (b : ℝ)) ^ 2 / b)) atTop (nhds 0) := by
      simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (2 / Real.log 2)
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with b hb
      have hlb : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb)
      have h2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      have h10b : 0 ≤ Real.log (10 * (b : ℝ)) := by
        have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
        exact Real.log_nonneg (by linarith only [hb1])
      exact div_nonneg (mul_nonneg (div_nonneg hlb h2) h10b) (Nat.cast_nonneg b)
    · filter_upwards [eventually_ge_atTop (10 : ℕ)] with b hb
      have hlog10b : Real.log (10 * (b : ℝ)) ≤ 2 * Real.log (b : ℝ) := by
        rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega))]
        have : Real.log (10 : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
        linarith
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hlogb : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
      calc (Real.log (b : ℝ) / Real.log 2) * Real.log (10 * (b : ℝ)) / b
          ≤ (Real.log (b : ℝ) / Real.log 2) * (2 * Real.log (b : ℝ)) / b := by gcongr
        _ = (2 / Real.log 2) * ((Real.log (b : ℝ)) ^ 2 / b) := by ring
  filter_upwards [eventually_ge_atTop (max (1000000 * L₀) 100000000),
    hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 1000000 by norm_num))] with b hb hsm L hL
  have hb_pos : 0 < b := by omega
  have hL_ge : L₀ ≤ L := by omega
  have hL_ge1 : (100 : ℝ) ≤ L := by
    have : 100000000 ≤ b := (le_max_right _ _).trans hb
    have : 100 ≤ b / 1000000 := by omega
    exact_mod_cast (this.trans hL)
  have hpf_le : (b.primeFactors.card : ℝ) ≤ Real.log (b : ℝ) / Real.log 2 := by
    have h2pf : 2 ^ b.primeFactors.card ≤ b := by
      have hind : ∀ T : Finset ℕ, (∀ p ∈ T, 2 ≤ p) → 2 ^ T.card ≤ ∏ p ∈ T, p := by
        intro T; induction T using Finset.induction with
        | empty => intro _; simp
        | insert a T ha ih =>
            intro hT
            rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
            exact Nat.mul_le_mul (hT a (Finset.mem_insert_self a T))
              (ih fun p hp => hT p (Finset.mem_insert_of_mem hp))
      exact (hind b.primeFactors fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
        (Nat.le_of_dvd hb_pos (Nat.prod_primeFactors_dvd b))
    have hlog := Real.log_le_log (by positivity) (show (2 : ℝ) ^ b.primeFactors.card ≤ b by exact_mod_cast h2pf)
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
  by_cases hLb : L ≤ b
  · have hlog10 : Real.log (10 * (L : ℝ)) ≤ Real.log (10 * (b : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show 10 * L ≤ 10 * b by omega))
    have hlog10_pos : 0 < Real.log (10 * (L : ℝ)) := Real.log_pos (by linarith)
    have hL_lb : (b : ℝ) / 2000000 ≤ (L : ℝ) := by
      have hdm : b < 1000000 * (b / 1000000 + 1) := by omega
      have hc : (b : ℝ) < 1000000 * ((b / 1000000 : ℕ) + 1) := by exact_mod_cast hdm
      have h1 : ((b / 1000000 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
      have hbig : (100000000 : ℝ) ≤ b := by exact_mod_cast ((le_max_right _ _).trans hb)
      linarith
    have h4L : Real.log (b : ℝ) / Real.log 2 < 4 * (L : ℝ) / Real.log (10 * (L : ℝ)) := by
      rw [lt_div_iff₀ hlog10_pos]
      have h1 : (Real.log (b : ℝ) / Real.log 2) * Real.log (10 * (L : ℝ)) ≤
          (Real.log (b : ℝ) / Real.log 2) * Real.log (10 * (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog10 (by positivity)
      have h2 : (Real.log (b : ℝ) / Real.log 2) * Real.log (10 * (b : ℝ)) < (b : ℝ) / 1000000 := by
        have := (div_lt_iff₀ (by exact_mod_cast hb_pos : (0 : ℝ) < b)).mp hsm
        linarith
      linarith [h1, h2, hL_lb]
    obtain ⟨y, hyP, hynot⟩ := hL₀ L hL_ge b hb_pos (lt_of_le_of_lt hpf_le h4L)
    exact ⟨y, hyP, hynot, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hyP).1).2⟩
  · push Not at hLb
    -- Any prime in (L, 2L] is > b, hence cannot divide b!
    obtain ⟨y, hypr, hLlt, hy2L⟩ := Nat.exists_prime_lt_and_le_two_mul L (by omega)
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hLlt, by omega⟩, hypr⟩, ?_, by omega⟩
    intro hdvd
    have := Nat.le_of_dvd hb_pos hdvd
    omega

private lemma eventually_NParam_lt_b :
    ∀ᶠ b : ℕ in atTop, NParam b < b / 1000000 := by
  have hlog_top : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_top : Tendsto (fun b : ℕ => Real.log (Real.log (b : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have h1 : Tendsto (fun b : ℕ => (20 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27 / b)
      atTop (nhds 0) := by
    have ha : Tendsto (fun x : ℝ => (Real.log x) ^ 28 / x) atTop (nhds 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop (28 : ℝ) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have ha' : Tendsto (fun b : ℕ => (20 : ℝ) * ((Real.log (b : ℝ)) ^ 28 / b)) atTop (nhds 0) := by
      simpa using (ha.comp tendsto_natCast_atTop_atTop).const_mul 20
    refine squeeze_zero' ?_ ?_ ha'
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with b hb
      have hll : 0 ≤ Real.log (Real.log (b : ℝ)) :=
        Real.log_nonneg (by
          have : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log b := Real.log_le_log (Real.exp_pos 1) (this.trans (by exact_mod_cast hb)))
      positivity
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with b hb
      have hlog_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
      have hll_le : Real.log (Real.log (b : ℝ)) ≤ Real.log (b : ℝ) := by
        linarith only [Real.log_le_sub_one_of_pos hlog_pos]
      have hpow : (Real.log (Real.log (b : ℝ))) ^ 27 ≤ (Real.log (b : ℝ)) ^ 27 :=
        pow_le_pow_left₀ (Real.log_nonneg (by
          have : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log b := Real.log_le_log (Real.exp_pos 1) (this.trans (by exact_mod_cast hb)))) hll_le 27
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      calc 20 * Real.log b * (Real.log (Real.log b)) ^ 27 / b
          ≤ 20 * Real.log b * (Real.log b) ^ 27 / b := by gcongr
        _ = 20 * ((Real.log b) ^ 28 / b) := by ring
  filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2000000 by norm_num)),
    hlog_top.eventually (eventually_ge_atTop (10 : ℝ)),
    hll_top.eventually (eventually_ge_atTop (2 : ℝ)),
    eventually_ge_atTop (10000000 : ℕ)] with b hsm hlb hllb hb
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hN_le : (NParam b : ℝ) ≤ 20 * Real.log b * (Real.log (Real.log b)) ^ 27 := by
    have hpos : 0 ≤ (10 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27 := by positivity
    have h1' : (1 : ℝ) ≤ (10 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27 := by
      have : (1 : ℝ) ≤ (Real.log (Real.log b)) ^ 27 := one_le_pow₀ (by linarith)
      nlinarith [hlb]
    have hlt := Nat.ceil_lt_add_one hpos
    change (NParam b : ℝ) < (10 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27 + 1 at hlt
    linarith only [hlt, h1']
  have hlt : (NParam b : ℝ) < (b : ℝ) / 2000000 := by
    have := (div_lt_iff₀ hb_pos).mp hsm; linarith
  have hge : (b : ℝ) / 2000000 ≤ (b / 1000000 : ℕ) := by
    have hdm : b < 1000000 * (b / 1000000 + 1) := by omega
    have hc : (b : ℝ) < 1000000 * ((b / 1000000 : ℕ) + 1) := by exact_mod_cast hdm
    have hb10 : (10000000 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  exact_mod_cast (lt_of_lt_of_le hlt hge)

theorem eventually_Dmax_le_mul_NParam :
    ∀ᶠ b : ℕ in atTop, Dmax b ≤ 2 * b * NParam b := by
  have hlog_top : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_top : Tendsto (fun b : ℕ => Real.log (Real.log (b : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hN_top : Tendsto NParam atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => by
      have hreal : Tendsto (fun b : ℕ => (10 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27) atTop atTop :=
        (hlog_top.const_mul_atTop (by norm_num : (0 : ℝ) < 10)).atTop_mul_atTop₀
          ((tendsto_pow_atTop (by norm_num : 27 ≠ 0)).comp hll_top)
      obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp (hreal.eventually (eventually_ge_atTop (m : ℝ)))
      exact ⟨b₀, fun b hb => by exact_mod_cast (hb₀ b hb).trans (Nat.le_ceil _)⟩
  have hS_ge_log : ∀ᶠ b : ℕ in atTop,
      2 * Real.log (10 * (b : ℝ)) ≤ (SParam (NParam b) : ℝ) := by
    -- log NParam b ≤ 2 * log log b eventually, so NParam b / (2 * (log NParam b)^26) ≥ 10 log b * (log log b)^27 / (2 * 2^26 * (log log b)^26) ≥ 2 log(10 b)!
    have hlogN_le : ∀ᶠ b : ℕ in atTop,
        Real.log (NParam b : ℝ) ≤ (1.1 : ℝ) * Real.log (Real.log (b : ℝ)) := by
      have h1 : Tendsto (fun x : ℝ => (Real.log 20 + 27 * Real.log (Real.log x)) / Real.log x)
          atTop (nhds 0) := by
        have ha : Tendsto (fun y : ℝ => Real.log y / y) atTop (nhds 0) := by
          simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
        have hb : Tendsto (fun y : ℝ => Real.log 20 / y) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h0 : Tendsto (fun y : ℝ => Real.log 20 / y + 27 * (Real.log y / y)) atTop (nhds 0) := by
          simpa using hb.add (ha.const_mul 27)
        exact (h0.comp Real.tendsto_log_atTop).congr fun x => by dsimp only [Function.comp]; ring
      filter_upwards [hlog_top.eventually (eventually_ge_atTop (10 : ℝ)),
        hll_top.eventually (eventually_ge_atTop (2 : ℝ)),
        (h1.comp hlog_top).eventually (gt_mem_nhds (show (0 : ℝ) < 0.1 by norm_num))] with b hlb hllb hsm
      have hN_le : (NParam b : ℝ) ≤ 20 * Real.log b * (Real.log (Real.log b)) ^ 27 := by
        have hpos : 0 ≤ (10 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27 := by positivity
        have h1' : (1 : ℝ) ≤ (10 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27 := by
          have : (1 : ℝ) ≤ (Real.log (Real.log b)) ^ 27 := one_le_pow₀ (by linarith)
          nlinarith [hlb]
        have hlt := Nat.ceil_lt_add_one hpos
        change (NParam b : ℝ) < (10 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27 + 1 at hlt
        linarith only [hlt, h1']
      have hposN : (0 : ℝ) < NParam b := by
        have : (10 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27 ≤ NParam b := Nat.le_ceil _
        have : (0 : ℝ) < (Real.log (Real.log b)) ^ 27 := by positivity
        nlinarith [hlb]
      calc Real.log (NParam b : ℝ)
          ≤ Real.log (20 * Real.log b * (Real.log (Real.log b)) ^ 27) := Real.log_le_log hposN hN_le
        _ = Real.log 20 + Real.log (Real.log b) + 27 * Real.log (Real.log (Real.log b)) := by
              rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by norm_num) (by linarith), Real.log_pow]; ring
        _ ≤ 1.1 * Real.log (Real.log b) := by
              have hll_pos : 0 < Real.log (Real.log (b : ℝ)) := by linarith
              have := (div_lt_iff₀ hll_pos).mp hsm
              nlinarith
    filter_upwards [hN_top.eventually eventually_SParam_ge, hlogN_le,
      hlog_top.eventually (eventually_ge_atTop (10 : ℝ)),
      hll_top.eventually (eventually_ge_atTop (200 : ℝ)),
      eventually_ge_atTop (10 : ℕ)] with b hSb hlogN hlb hllb hb10
    have hN_lb : 10 * Real.log b * (Real.log (Real.log b)) ^ 27 ≤ (NParam b : ℝ) := Nat.le_ceil _
    have hlogN_pos : 0 < Real.log (NParam b : ℝ) :=
      Real.log_pos (by
        have : (1 : ℝ) < 10 * Real.log b * (Real.log (Real.log b)) ^ 27 := by
          have : (1 : ℝ) ≤ (Real.log (Real.log b)) ^ 27 := one_le_pow₀ (by linarith)
          nlinarith [hlb]
        linarith)
    have hpow26 : (Real.log (NParam b : ℝ)) ^ 26 ≤ (1.1 : ℝ) ^ 26 * (Real.log (Real.log b)) ^ 26 := by
      calc (Real.log (NParam b : ℝ)) ^ 26
          ≤ ((1.1 : ℝ) * Real.log (Real.log b)) ^ 26 := pow_le_pow_left₀ hlogN_pos.le hlogN 26
        _ = (1.1 : ℝ) ^ 26 * (Real.log (Real.log b)) ^ 26 := by rw [mul_pow]
    have h11 : (1.1 : ℝ) ^ 26 ≤ 12 := by norm_num
    have hS_lb : (NParam b : ℝ) / (2 * (Real.log (NParam b : ℝ)) ^ 26) ≤ (SParam (NParam b) : ℝ) :=
      hSb.2.2.1
    have hratio : 2 * Real.log (10 * (b : ℝ)) ≤
        (NParam b : ℝ) / (2 * (Real.log (NParam b : ℝ)) ^ 26) := by
      rw [le_div_iff₀ (by positivity)]
      have hlog10b : Real.log (10 * (b : ℝ)) ≤ 2 * Real.log (b : ℝ) := by
        rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega))]
        have : Real.log (10 : ℝ) ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
        linarith [hlb]
      have hll_p : (0 : ℝ) ≤ (Real.log (Real.log (b : ℝ))) ^ 26 := by positivity
      have h1 : 2 * Real.log (10 * (b : ℝ)) * (2 * (Real.log (NParam b : ℝ)) ^ 26) ≤
          4 * (2 * Real.log b) * (12 * (Real.log (Real.log b)) ^ 26) := by
        have h1a : 2 * Real.log (10 * (b : ℝ)) ≤ 4 * Real.log (b : ℝ) := by linarith only [hlog10b]
        have h1b : 2 * (Real.log (NParam b : ℝ)) ^ 26 ≤ 24 * (Real.log (Real.log b)) ^ 26 := by
          have hm := mul_le_mul_of_nonneg_right h11 hll_p
          linarith only [hpow26, hm]
        have heq1 : 4 * Real.log (b : ℝ) * (24 * (Real.log (Real.log b)) ^ 26) =
            4 * (2 * Real.log b) * (12 * (Real.log (Real.log b)) ^ 26) := by ring
        have hm := mul_le_mul h1a h1b (by positivity) (by linarith only [hlb])
        linarith only [hm, heq1]
      have h2 : 4 * (2 * Real.log b) * (12 * (Real.log (Real.log b)) ^ 26) ≤
          10 * Real.log b * (Real.log (Real.log b)) ^ 27 := by
        have h96 : (96 : ℝ) ≤ 10 * Real.log (Real.log (b : ℝ)) := by linarith only [hllb]
        have hm := mul_le_mul_of_nonneg_right h96 (mul_nonneg (by linarith only [hlb] : (0 : ℝ) ≤ Real.log b) hll_p)
        have heq1 : 96 * (Real.log (b : ℝ) * (Real.log (Real.log b)) ^ 26) =
            4 * (2 * Real.log b) * (12 * (Real.log (Real.log b)) ^ 26) := by ring
        have heq2 : 10 * Real.log (Real.log (b : ℝ)) * (Real.log (b : ℝ) * (Real.log (Real.log b)) ^ 26) =
            10 * Real.log b * (Real.log (Real.log b)) ^ 27 := by ring
        linarith only [hm, heq1, heq2]
      linarith only [h1, h2, hN_lb]
    exact hratio.trans hS_lb
  have hL_y_ev := eventually_prime_not_dvd_b
  have hN_lt_b := eventually_NParam_lt_b
  -- Final assembly
  have hS_top : Tendsto (fun b : ℕ => SParam (NParam b)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => by
      obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
        ((hN_top.eventually eventually_SParam_ge).and (hN_top.eventually (eventually_ge_atTop (m * m))))
      exact ⟨b₀, fun b hb => by
        have h1 : Real.sqrt (NParam b : ℝ) ≤ (SParam (NParam b) : ℝ) := (hb₀ b hb).1.2.2.2.2
        have h2 : (m : ℝ) ≤ Real.sqrt (NParam b : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg m) (Nat.cast_nonneg _), sq]
          exact_mod_cast (hb₀ b hb).2
        exact_mod_cast h2.trans h1⟩
  -- Simpler: use `hS_top` directly on `eventually_primorial_ge`!
  have hprim_ev : ∀ᶠ b : ℕ in atTop,
      Real.exp ((3 / 5 : ℝ) * SParam (NParam b)) ≤ (primorial (SParam (NParam b)) : ℝ) :=
    hS_top.eventually eventually_primorial_ge
  filter_upwards [hN_top.eventually eventually_exists_unit_frac_smooth,
    hprim_ev, hS_ge_log, hL_y_ev, hN_lt_b,
    eventually_ge_atTop (10000000 : ℕ)] with b hrep hprim hSg hLy hNb hb
  unfold Dmax
  apply Finset.sup_le
  intro a ha
  have ⟨ha1, hab⟩ := Finset.mem_Ico.mp ha
  set N := NParam b
  set S := SParam N
  set Q := primorial S
  have hQ_pos : 0 < Q := primorial_pos S
  have hQ_r : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
  have hQ_ge_10b : (10 * (b : ℝ)) ≤ (Q : ℝ) := by
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    calc 10 * (b : ℝ) = Real.exp (Real.log (10 * (b : ℝ))) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((3 / 5 : ℝ) * S) := Real.exp_le_exp.mpr (by linarith [hSg])
      _ ≤ (Q : ℝ) := hprim
  -- Pick integer x such that Q/3 ≤ a*Q - x*b ≤ 2*Q/3
  have hb_pos : 0 < b := by omega
  have hb_r : (0 : ℝ) < b := by exact_mod_cast hb_pos
  set x : ℕ := ⌊((a : ℝ) * Q - Q / 3) / b⌋₊
  have hdiff_lo : (Q : ℝ) / 3 ≤ (a : ℝ) * Q - (x : ℝ) * b := by
    have hle : (x : ℝ) ≤ ((a : ℝ) * Q - Q / 3) / b := by
      apply Nat.floor_le
      have ha1r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      exact div_nonneg (by nlinarith) hb_r.le
    linarith [(le_div_iff₀ hb_r).mp hle]
  have hdiff_hi : (a : ℝ) * Q - (x : ℝ) * b ≤ 2 * (Q : ℝ) / 3 := by
    linarith [(div_lt_iff₀ hb_r).mp (Nat.lt_floor_add_one (((a : ℝ) * Q - Q / 3) / b)), hQ_ge_10b]
  have hxb_le : x * b ≤ a * Q := by
    exact_mod_cast (show (x : ℝ) * b ≤ (a : ℝ) * Q by linarith [hdiff_lo, hQ_r])
  set s₁ : ℕ := a * Q - x * b
  have hs₁_cast : (s₁ : ℝ) = (a : ℝ) * Q - (x : ℝ) * b := by
    rw [Nat.cast_sub hxb_le]; push_cast; ring
  obtain ⟨A, hA_sub, hA_sum⟩ := hrep s₁ (by linarith [hs₁_cast, hdiff_lo]) (by linarith [hs₁_cast, hdiff_hi])
  have ha_r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hab_r : (a : ℝ) ≤ (b : ℝ) - 1 := by
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    linarith
  have hx_pos : 0 < x := by
    have : (1 / 3 : ℝ) * (a : ℝ) * Q ≤ (x : ℝ) * b := by nlinarith [hdiff_hi, ha_r, hQ_r]
    exact_mod_cast pos_of_mul_pos_left (by nlinarith [ha_r, hQ_r] : (0 : ℝ) < (x : ℝ) * b) hb_r.le
  have hx_r : (0 : ℝ) < x := by exact_mod_cast hx_pos
  have hQx_lo : (b : ℝ) / a ≤ (Q : ℝ) / x := by
    rw [div_le_div_iff₀ (by linarith) hx_r]; nlinarith [hdiff_lo, hQ_r]
  have hQx_hi : (Q : ℝ) / x ≤ 3 * (b : ℝ) / a := by
    rw [div_le_div_iff₀ hx_r (by linarith)]; nlinarith [hdiff_hi, ha_r, hQ_r]
  -- Pick multiplier y with Q/20 ≤ y*x ≤ Q and y ≤ 2*b
  have hN_ge_2048 : 2048 ≤ N := by
    have hlogb : (9 : ℝ) ≤ Real.log (b : ℝ) := by
      have he : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
      have htmp : Real.exp 9 ≤ (10000 : ℝ) := by
        calc Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (2.72 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le he 9
          _ ≤ 10000 := by norm_num
      have h9 : Real.exp 9 ≤ (b : ℝ) :=
        htmp.trans (show (10000 : ℝ) ≤ b by exact_mod_cast (show 10000 ≤ b by omega))
      calc (9 : ℝ) = Real.log (Real.exp 9) := (Real.log_exp 9).symm
        _ ≤ Real.log b := Real.log_le_log (Real.exp_pos 9) h9
    have h27 : (2 : ℝ) ^ 27 ≤ (Real.log (Real.log (b : ℝ))) ^ 27 := by
      have hll2 : (2 : ℝ) ≤ Real.log (Real.log (b : ℝ)) := by
        have he : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
        have htmp : Real.exp 2 ≤ (9 : ℝ) := by
          calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he 2
            _ ≤ 9 := by norm_num
        have h2 : Real.exp 2 ≤ Real.log (b : ℝ) := htmp.trans hlogb
        calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ ≤ Real.log (Real.log b) := Real.log_le_log (Real.exp_pos 2) h2
      exact pow_le_pow_left₀ (by norm_num) hll2 27
    have hNlb : (10 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27 ≤ (N : ℝ) := Nat.le_ceil _
    have h2048 : (2048 : ℝ) ≤ N := by
      have h90 : (90 : ℝ) ≤ 10 * Real.log (b : ℝ) := by linarith only [hlogb]
      have hm := mul_le_mul h90 h27 (by norm_num) (by linarith only [h90])
      norm_num at hm; linarith only [hNlb, hm]
    exact_mod_cast h2048
  have hex_y : ∃ y : ℕ, (Q : ℝ) / 20 ≤ (y : ℝ) * x ∧ (y : ℝ) * x ≤ (Q : ℝ) ∧
      y ≤ 2 * b ∧ (∀ n ∈ A, y * N < b * n ∨ (y.Prime ∧ ¬ y ∣ b ∧ N < y)) := by
    by_cases ha4000 : 4000 < a
    · set y : ℕ := ⌈(Q : ℝ) / (20 * (x : ℝ))⌉₊
      have hy_lo : (Q : ℝ) / 20 ≤ (y : ℝ) * x := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 20 * x)).mp (Nat.le_ceil ((Q : ℝ) / (20 * (x : ℝ))))
        linarith
      have hceil_lt : (y : ℝ) < (Q : ℝ) / (20 * x) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hQ20x_hi : (Q : ℝ) / (20 * x) ≤ 3 * (b : ℝ) / (20 * a) := by
        calc (Q : ℝ) / (20 * x) = ((Q : ℝ) / x) / 20 := by ring
          _ ≤ (3 * (b : ℝ) / a) / 20 := div_le_div_of_nonneg_right hQx_hi (by norm_num)
          _ = 3 * (b : ℝ) / (20 * a) := by ring
      have hQ20x_pos : (0 : ℝ) < (Q : ℝ) / (20 * x) := by positivity
      by_cases hlt1 : (Q : ℝ) / (20 * x) < 1
      · have hy1 : y = 1 := by
          have h1 : (y : ℝ) < 2 := by linarith
          have h2 : (0 : ℝ) < y := by
            have := Nat.le_ceil ((Q : ℝ) / (20 * (x : ℝ))); linarith
          have : y < 2 := by exact_mod_cast h1
          have : 0 < y := by exact_mod_cast h2
          omega
        refine ⟨1, by simpa [hy1] using hy_lo, ?_, by omega, fun n hn => Or.inl ?_⟩
        · have hx_lt_Q : (x : ℝ) < Q := by
            have : (x : ℝ) * b ≤ (a : ℝ) * Q := by exact_mod_cast hxb_le
            nlinarith [hab_r, hQ_r, hb_r]
          simp only [Nat.cast_one, one_mul]; exact hx_lt_Q.le
        · have hn_ge : N / 1024 ≤ n := (Finset.mem_Icc.mp (hA_sub hn)).1
          have : N < b * (N / 1024) := by
            have : 1 ≤ N / 1024 := by omega
            have hdm : N < 1024 * (N / 1024 + 1) := by omega
            nlinarith only [this, hdm, hb]
          calc 1 * N = N := one_mul N
            _ < b * (N / 1024) := this
            _ ≤ b * n := Nat.mul_le_mul_left b hn_ge
      · push Not at hlt1
        have hy_le_2 : (y : ℝ) ≤ (Q : ℝ) / (10 * x) := by linarith only [hceil_lt, hlt1, show (Q : ℝ) / (10 * x) = 2 * ((Q : ℝ) / (20 * x)) by ring]
        have hyx_hi : (y : ℝ) * x ≤ (Q : ℝ) := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 10 * x)).mp hy_le_2
          linarith only [this, hQ_r]
        have hy_hi_b : (y : ℝ) ≤ 3 * (b : ℝ) / (10 * a) := by
          linarith only [hy_le_2, hQ20x_hi, show (Q : ℝ) / (10 * x) = 2 * ((Q : ℝ) / (20 * x)) by ring, show 3 * (b : ℝ) / (10 * a) = 2 * (3 * (b : ℝ) / (20 * a)) by ring]
        have hy_lt_b4096 : (y : ℝ) < (b : ℝ) / 4096 := by
          have ha_r' : (4000 : ℝ) < a := by exact_mod_cast ha4000
          have : 3 * (b : ℝ) / (10 * a) < (b : ℝ) / 4096 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [ha_r', hb_r]
          linarith only [hy_hi_b, this]
        refine ⟨y, hy_lo, hyx_hi, by exact_mod_cast (by linarith only [hy_lt_b4096, hb_r] : (y : ℝ) ≤ 2 * b), fun n hn => Or.inl ?_⟩
        have hn_ge : N / 1024 ≤ n := (Finset.mem_Icc.mp (hA_sub hn)).1
        have hdm : N < 1024 * (N / 1024 + 1) := by omega
        have hn_lb : (N : ℝ) / 2048 ≤ (n : ℝ) := by
          have hc : (N : ℝ) < 1024 * ((N / 1024 : ℕ) + 1) := by exact_mod_cast hdm
          have hn' : ((N / 1024 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn_ge
          have hN' : (2048 : ℝ) ≤ N := by exact_mod_cast hN_ge_2048
          linarith only [hc, hn', hN']
        have hlt_r : (y : ℝ) * (N : ℝ) < (b : ℝ) * (n : ℝ) := by
          have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
          have h1 := mul_lt_mul_of_pos_right hy_lt_b4096 hNpos
          have h2 := mul_le_mul_of_nonneg_left hn_lb hb_r.le
          have heq : (b : ℝ) / 4096 * (N : ℝ) = (b : ℝ) * ((N : ℝ) / 4096) := by ring
          have h42 : (b : ℝ) * ((N : ℝ) / 4096) ≤ (b : ℝ) * ((N : ℝ) / 2048) :=
            mul_le_mul_of_nonneg_left (by linarith only [hNpos]) hb_r.le
          linarith only [h1, h2, heq, h42]
        exact_mod_cast hlt_r
    · push Not at ha4000
      set L : ℕ := ⌊(Q : ℝ) / (15 * (x : ℝ))⌋₊
      have hQ15_lb : (b : ℝ) / 60000 ≤ (Q : ℝ) / (15 * x) := by
        have h1 : (b : ℝ) / (15 * a) ≤ (Q : ℝ) / (15 * x) := by
          calc (b : ℝ) / (15 * a) = ((b : ℝ) / a) / 15 := by ring
            _ ≤ ((Q : ℝ) / x) / 15 := div_le_div_of_nonneg_right hQx_lo (by norm_num)
            _ = (Q : ℝ) / (15 * x) := by ring
        have h2 : (b : ℝ) / 60000 ≤ (b : ℝ) / (15 * a) :=
          div_le_div_of_nonneg_left hb_r.le (by positivity) (by nlinarith [show (a : ℝ) ≤ 4000 by exact_mod_cast ha4000])
        exact h2.trans h1
      have hL_ge : b / 1000000 ≤ L := by
        have h1 : ((b / 1000000 : ℕ) : ℝ) ≤ (b : ℝ) / 1000000 := Nat.cast_div_le
        have h2 : (b : ℝ) / 1000000 ≤ (Q : ℝ) / (15 * x) := by
          have hb60 : (b : ℝ) / 1000000 ≤ (b : ℝ) / 60000 :=
            div_le_div_of_nonneg_left hb_r.le (by norm_num) (by norm_num)
          exact hb60.trans hQ15_lb
        exact Nat.le_floor (h1.trans h2)
      obtain ⟨y, hyP, hynot, hyhi⟩ := hLy L hL_ge
      have ⟨hyL1, _⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hyP).1
      have hprime_y : y.Prime := (Finset.mem_filter.mp hyP).2
      refine ⟨y, ?_, ?_, ?_, fun _ _ => Or.inr ⟨hprime_y, hynot, ?_⟩⟩
      · have hL_gt : (Q : ℝ) / (15 * x) - 1 < L := by linarith only [Nat.lt_floor_add_one ((Q : ℝ) / (15 * x))]
        have hLy' : (L : ℝ) < y := by exact_mod_cast hyL1
        have h1_small : (1 : ℝ) ≤ (Q : ℝ) / (60 * x) := by
          have hdiv4 : (b : ℝ) / 240000 ≤ (Q : ℝ) / (60 * x) := by
            have := div_le_div_of_nonneg_right hQ15_lb (by norm_num : (0 : ℝ) ≤ 4)
            linarith only [this, show (b : ℝ) / 60000 / 4 = (b : ℝ) / 240000 by ring,
              show (Q : ℝ) / (15 * x) / 4 = (Q : ℝ) / (60 * x) by ring]
          have hb10 : (10000000 : ℝ) ≤ b := by exact_mod_cast hb
          linarith only [hdiv4, hb10]
        have hQ20 : (Q : ℝ) / (20 * x) ≤ (y : ℝ) := by
          have hsub : (Q : ℝ) / (15 * x) - (Q : ℝ) / (60 * x) = (Q : ℝ) / (20 * x) := by ring
          linarith only [hL_gt, hLy', h1_small, hsub]
        have hm := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 20) hx_r)).mp hQ20
        linarith only [hm]
      · have hyr : (y : ℝ) ≤ 10 * (L : ℝ) := by exact_mod_cast hyhi
        have hLr : (L : ℝ) ≤ (Q : ℝ) / (15 * (x : ℝ)) :=
          Nat.floor_le (div_nonneg hQ_r.le (mul_nonneg (by norm_num) hx_r.le))
        have hmul10 := mul_le_mul_of_nonneg_left hLr (by norm_num : (0 : ℝ) ≤ 10)
        have h23 : (y : ℝ) ≤ 2 * (Q : ℝ) / (3 * x) := by
          linarith only [hyr, hmul10, show 10 * ((Q : ℝ) / (15 * x)) = 2 * (Q : ℝ) / (3 * x) by ring]
        have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hx_r)).mp h23
        linarith only [hm, hQ_r]
      · have hyr : (y : ℝ) ≤ 10 * (L : ℝ) := by exact_mod_cast hyhi
        have hLr : (L : ℝ) ≤ (Q : ℝ) / (15 * (x : ℝ)) :=
          Nat.floor_le (div_nonneg hQ_r.le (mul_nonneg (by norm_num) hx_r.le))
        have hmul10 := mul_le_mul_of_nonneg_left hLr (by norm_num : (0 : ℝ) ≤ 10)
        have h23 : (y : ℝ) ≤ 2 * (Q : ℝ) / (3 * x) := by
          linarith only [hyr, hmul10, show 10 * ((Q : ℝ) / (15 * x)) = 2 * (Q : ℝ) / (3 * x) by ring]
        have hyx : (y : ℝ) * x ≤ 2 * (Q : ℝ) / 3 := by
          have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hx_r)).mp h23
          linarith only [hm]
        have hy_ba : (y : ℝ) ≤ 2 * (b : ℝ) / a := by
          have h1 : (y : ℝ) ≤ (2 * (Q : ℝ) / 3) / x := (le_div_iff₀ hx_r).mpr hyx
          have h2 : (2 * (Q : ℝ) / 3) / x = (2 / 3 : ℝ) * ((Q : ℝ) / x) := by ring
          have h3 := mul_le_mul_of_nonneg_left hQx_hi (by norm_num : (0 : ℝ) ≤ 2 / 3)
          linarith only [h1, h2, h3, show (2 / 3 : ℝ) * (3 * (b : ℝ) / a) = 2 * (b : ℝ) / a by ring]
        have h2b : 2 * (b : ℝ) / a ≤ 2 * (b : ℝ) := div_le_self (by linarith only [hb_r]) ha_r
        exact_mod_cast (hy_ba.trans h2b)
      · have hyL : b / 1000000 < y := lt_of_le_of_lt hL_ge hyL1
        omega
  obtain ⟨y, hy_lo, hy_hi, hy_le_b, hy_disj⟩ := hex_y
  obtain ⟨B, hB_sub, hB_sum⟩ := hrep (y * x) (by push_cast; exact hy_lo) (by push_cast; exact hy_hi)
  have hy_pos : 0 < y := by
    exact_mod_cast pos_of_mul_pos_left (by linarith [hy_lo, hQ_r] : (0 : ℝ) < (y : ℝ) * x) hx_r.le
  set A_tilde : Finset ℕ := A.image (b * ·)
  set B_tilde : Finset ℕ := B.image (y * ·)
  have hdisj : Disjoint A_tilde B_tilde := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hzA
    obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hzB
    rcases hy_disj n hn with hlt | ⟨hprime_y, hndvd, hNy⟩
    · have hmN : m ≤ N := (Finset.mem_Icc.mp (hB_sub hm)).2
      have : y * m ≤ y * N := Nat.mul_le_mul_left y hmN
      omega
    · have hdvd_bn : y ∣ b * n := ⟨m, heq.symm⟩
      rcases hprime_y.dvd_mul.mp hdvd_bn with hyb | hyn
      · exact hndvd hyb
      · have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp (hA_sub hn)).1; omega
        have := (Nat.le_of_dvd hn_pos hyn).trans (Finset.mem_Icc.mp (hA_sub hn)).2
        omega
  have h0_not : 0 ∉ A_tilde ∪ B_tilde := by
    intro h0
    rcases Finset.mem_union.mp h0 with hA0 | hB0
    · obtain ⟨n, hn, heq⟩ := Finset.mem_image.mp hA0
      have : 0 < n := by have := (Finset.mem_Icc.mp (hA_sub hn)).1; omega
      exact (Nat.mul_pos hb_pos this).ne' heq
    · obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hB0
      have : 0 < m := by have := (Finset.mem_Icc.mp (hB_sub hm)).1; omega
      exact (Nat.mul_pos hy_pos this).ne' heq
  have hle_bN : ∀ z ∈ A_tilde ∪ B_tilde, z ≤ 2 * b * N := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzA | hzB
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hzA
      exact Nat.mul_le_mul (by omega : b ≤ 2 * b) (Finset.mem_Icc.mp (hA_sub hn)).2
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hzB
      exact Nat.mul_le_mul hy_le_b (Finset.mem_Icc.mp (hB_sub hm)).2
  have hsum_eq : ∑ z ∈ A_tilde ∪ B_tilde, (1 : ℚ) / z = (a : ℚ) / b := by
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun n₁ _ n₂ _ h => Nat.eq_of_mul_eq_mul_left hb_pos h),
      Finset.sum_image (fun m₁ _ m₂ _ h => Nat.eq_of_mul_eq_mul_left hy_pos h)]
    have h1 : ∑ n ∈ A, (1 : ℚ) / ((b * n : ℕ) : ℚ) = (1 / (b : ℚ)) * ∑ n ∈ A, (1 : ℚ) / n := by
      rw [Finset.mul_sum]; apply sum_congr rfl; intro n _; push_cast; ring
    have h2 : ∑ m ∈ B, (1 : ℚ) / ((y * m : ℕ) : ℚ) = (1 / (y : ℚ)) * ∑ m ∈ B, (1 : ℚ) / m := by
      rw [Finset.mul_sum]; apply sum_congr rfl; intro m _; push_cast; ring
    rw [h1, h2, hA_sum, hB_sum]
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
    have hy0 : (y : ℚ) ≠ 0 := by exact_mod_cast hy_pos.ne'
    have hQ0 : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    have hs₁_q : (s₁ : ℚ) = (a : ℚ) * Q - (x : ℚ) * b := by
      rw [Nat.cast_sub hxb_le]; push_cast; ring
    rw [hs₁_q]; push_cast; field_simp [hb0, hy0, hQ0]; ring
  exact D_le_of_rep h0_not hle_bN hsum_eq

/-- Main theorem of Erdős Problem #305: `Dmax b ≤ C * b * (log b)^(1 + δ b)` with `δ b → 0`. -/
theorem erdos_305_proof : ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
      (Dmax b : ℝ) ≤ C * b * (log b) ^ (1 + δ b) := by
  refine ⟨deltaParam, tendsto_deltaParam_zero, 40, by norm_num, ?_⟩
  have hlog_top : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_top : Tendsto (fun b : ℕ => Real.log (Real.log (b : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  filter_upwards [eventually_Dmax_le_mul_NParam,
    eventually_ge_atTop (16 : ℕ),
    hlog_top.eventually (eventually_ge_atTop (10 : ℝ)),
    hll_top.eventually (eventually_ge_atTop (2 : ℝ))] with b hDm hb16 hlb hllb
  have hN_le : (NParam b : ℝ) ≤ 20 * Real.log b * (Real.log (Real.log b)) ^ 27 := by
    have hpos : 0 ≤ (10 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27 := by positivity
    have h1' : (1 : ℝ) ≤ (10 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27 := by
      have : (1 : ℝ) ≤ (Real.log (Real.log b)) ^ 27 := one_le_pow₀ (by linarith)
      nlinarith [hlb]
    have hlt := Nat.ceil_lt_add_one hpos
    change (NParam b : ℝ) < (10 : ℝ) * Real.log b * (Real.log (Real.log b)) ^ 27 + 1 at hlt
    linarith only [hlt, h1']
  have hpow_eq : (Real.log (b : ℝ)) ^ (1 + deltaParam b) =
      Real.log (b : ℝ) * (Real.log (Real.log (b : ℝ))) ^ 28 := by
    have hlog_pos : 0 < Real.log (b : ℝ) := by linarith
    have hll_pos : 0 < Real.log (Real.log (b : ℝ)) := by linarith
    rw [Real.rpow_add hlog_pos, Real.rpow_one]
    congr 1
    simp only [deltaParam, ite_eq_left hb16]
    rw [Real.rpow_def_of_pos hlog_pos]
    rw [show Real.log (Real.log b) * (28 * Real.log (Real.log (Real.log b)) / Real.log (Real.log b)) =
        (28 : ℕ) * Real.log (Real.log (Real.log b)) by field_simp [hll_pos.ne']; push_cast; ring]
    rw [Real.exp_nat_mul, Real.exp_log hll_pos]
  have hpow_le : (Real.log (Real.log (b : ℝ))) ^ 27 ≤ (Real.log (Real.log (b : ℝ))) ^ 28 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  calc (Dmax b : ℝ) ≤ ((2 * b * NParam b : ℕ) : ℝ) := Nat.cast_le.mpr hDm
    _ = 2 * (b : ℝ) * (NParam b : ℝ) := by push_cast; ring
    _ ≤ 2 * (b : ℝ) * (20 * Real.log b * (Real.log (Real.log b)) ^ 27) := by gcongr
    _ ≤ 2 * (b : ℝ) * (20 * Real.log b * (Real.log (Real.log b)) ^ 28) := by gcongr
    _ = 40 * (b : ℝ) * (Real.log b) ^ (1 + deltaParam b) := by rw [hpow_eq]; ring

end JSP000256
