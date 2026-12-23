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
public import JSP000256.Smooth

@[expose] public section

/-!
# Elementary Fourier Analysis for Smooth-Denominator Unit Fractions (JSP-000256)

Clean-room proof of the smooth-denominator representation lemma: for sufficiently
large `N`, `S = SParam N = ⌊N / (log N)^26⌋`, `Q = primorial S`, and any integer
`s ∈ [Q/20, Q]`, there exists `B ⊆ [N/1024, N]` with `∑_{n ∈ B} 1/n = s/Q`.

Inspired by Sections 3–4 of Liu–Sawhney (`arXiv:2404.07113`), simplified to a
squarefree pool, prime-only primorial modulus `Q = primorial S`, constant
Bernoulli weights `p`, and pure elementary Chernoff / Chebyshev / Mertens bounds.
-/

open Finset Real Filter Complex
open scoped Nat BigOperators

namespace JSP000256

/-- Additive character `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  simp only [e, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  simp only [e, Complex.ofReal_intCast]
  have : (2 : ℂ) * Real.pi * Complex.I * k = k * (2 * Real.pi * Complex.I) := by ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp only [e]
  have : (2 : ℂ) * Real.pi * Complex.I * x = (2 * Real.pi * x : ℝ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma e_re_im (x : ℝ) :
    (e x).re = Real.cos (2 * Real.pi * x) ∧ (e x).im = Real.sin (2 * Real.pi * x) := by
  simp only [e]
  have : (2 : ℂ) * Real.pi * Complex.I * x = (2 * Real.pi * x : ℝ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I]
  constructor
  · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring

lemma e_pow_nat (x : ℝ) (n : ℕ) : e x ^ n = e ((n : ℝ) * x) := by
  induction n with
  | zero => simp [e_zero]
  | succ n ih => rw [pow_succ, ih, ← e_add]; congr 1; push_cast; ring

/-- Centered residue system `[-⌊Q/2⌋, Q - ⌊Q/2⌋)` of size `Q`. -/
def freqRange (Q : ℕ) : Finset ℤ :=
  Finset.Ico (-((Q : ℤ) / 2)) (-((Q : ℤ) / 2) + Q)

lemma card_freqRange (Q : ℕ) : (freqRange Q).card = Q := by
  simp [freqRange]

lemma abs_le_of_mem_freqRange {Q : ℕ} {h : ℤ} (hh : h ∈ freqRange Q) :
    |(h : ℝ)| ≤ (Q : ℝ) / 2 := by
  have ⟨h1, h2⟩ := Finset.mem_Ico.mp hh
  rw [abs_le]
  have h1r : -(((Q : ℤ) / 2 : ℤ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast h1
  have h2r : (h : ℝ) ≤ (Q : ℝ) - (((Q : ℤ) / 2 : ℤ) : ℝ) - 1 := by
    have : h ≤ -((Q : ℤ) / 2) + Q - 1 := by omega
    have hr : (h : ℝ) ≤ ((-((Q : ℤ) / 2) + Q - 1 : ℤ) : ℝ) := by exact_mod_cast this
    rw [Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_one] at hr
    linarith only [hr]
  have hdr : 2 * (((Q : ℤ) / 2 : ℤ) : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast (show (2 : ℤ) * ((Q : ℤ) / 2) ≤ (Q : ℤ) by omega)
  have hdr2 : (Q : ℝ) - 1 ≤ 2 * (((Q : ℤ) / 2 : ℤ) : ℝ) := by
    exact_mod_cast (show (Q : ℤ) - 1 ≤ (2 : ℤ) * ((Q : ℤ) / 2) by omega)
  constructor <;> linarith only [h1r, h2r, hdr, hdr2]

/-- Orthogonality of `e(h m / Q)` over `h ∈ freqRange Q`. -/
theorem sum_e_div_eq {Q : ℕ} (hQ : 0 < Q) (m : ℤ) :
    ∑ h ∈ freqRange Q, e ((h * m : ℝ) / Q) = if (Q : ℤ) ∣ m then (Q : ℂ) else 0 := by
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  set lo : ℤ := -((Q : ℤ) / 2)
  set r : ℂ := e ((m : ℝ) / Q)
  have hshift : ∑ h ∈ freqRange Q, e ((h * m : ℝ) / Q) =
      e ((lo * m : ℝ) / Q) * ∑ j ∈ range Q, r ^ j := by
    rw [freqRange, mul_sum]
    refine Finset.sum_bij (fun h _ => (h - lo).toNat) ?_ ?_ ?_ ?_
    · intro h hh; have ⟨h1, h2⟩ := Finset.mem_Ico.mp hh; exact Finset.mem_range.mpr (by omega)
    · intro h₁ hh₁ h₂ hh₂ heq
      have h1 := (Finset.mem_Ico.mp hh₁).1; have h2 := (Finset.mem_Ico.mp hh₂).1; omega
    · intro j hj; have hjQ := Finset.mem_range.mp hj
      exact ⟨lo + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro h hh
      have h1 := (Finset.mem_Ico.mp hh).1
      rw [e_pow_nat, ← e_add]; congr 1
      have hnat : ((h - lo).toNat : ℝ) = (h : ℝ) - (lo : ℝ) := by
        exact_mod_cast (show ((h - lo).toNat : ℤ) = h - lo by omega)
      rw [hnat]; ring
  rw [hshift]
  by_cases hdvd : (Q : ℤ) ∣ m
  · rw [ite_eq_left hdvd]; obtain ⟨k, rfl⟩ := hdvd
    have hr1 : r = 1 := by
      simp only [r]
      rw [show (((Q : ℤ) * k : ℤ) : ℝ) / Q = (k : ℝ) by push_cast; field_simp [hQ0], e_int]
    have hl1 : e ((lo : ℝ) * (((Q : ℤ) * k : ℤ) : ℝ) / (Q : ℝ)) = 1 := by
      rw [show (lo : ℝ) * (((Q : ℤ) * k : ℤ) : ℝ) / (Q : ℝ) = ((lo * k : ℤ) : ℝ) by push_cast; field_simp [hQ0], e_int]
    have hsum1 : ∑ j ∈ range Q, r ^ j = (Q : ℂ) := by simp [hr1]
    rw [Int.cast_mul, Int.cast_natCast] at hl1 ⊢
    rw [hl1, hsum1, one_mul]
  · rw [ite_eq_right hdvd]
    have hr_ne : r ≠ 1 := by
      intro hr1
      simp only [r, e, Complex.exp_eq_one_iff] at hr1
      obtain ⟨k, hk⟩ := hr1
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (m : ℝ) / Q = (k : ℝ) := by
        have hce : (2 : ℂ) * Real.pi * Complex.I * (((m : ℝ) / Q : ℝ) : ℂ) =
            (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) := by
          have hk' : (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ) =
              (k : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) := by
            simpa [mul_div_assoc] using hk
          push_cast
          calc (2 : ℂ) * Real.pi * Complex.I * ((m : ℂ) / (Q : ℂ))
              = (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ) := by ring
            _ = (k : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) := hk'
            _ = (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) := by ring
        exact_mod_cast (mul_left_cancel₀ h2piI hce)
      exact hdvd ⟨k, by exact_mod_cast (by field_simp [hQ0] at this; linarith : (m : ℝ) = (Q : ℝ) * k)⟩
    have hrQ : r ^ Q = 1 := by
      rw [e_pow_nat, show (Q : ℝ) * ((m : ℝ) / Q) = (m : ℝ) by field_simp [hQ0], e_int]
    rw [geom_sum_eq hr_ne, hrQ, sub_self, zero_div, mul_zero]

/-- Product Bernoulli weight `p^|B| (1-p)^(|A|-|B|)`. -/
def bernoulliWeight (A : Finset ℕ) (p : ℝ) (B : Finset ℕ) : ℝ :=
  p ^ B.card * (1 - p) ^ (A.card - B.card)

lemma bernoulliWeight_nonneg {A : Finset ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (B : Finset ℕ) :
    0 ≤ bernoulliWeight A p B :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- Exact Fourier transform of product Bernoulli weights over `A.powerset`. -/
theorem sum_bernoulliWeight_mul (A : Finset ℕ) (p : ℝ) (g : ℕ → ℂ) :
    ∑ B ∈ A.powerset, (bernoulliWeight A p B : ℂ) * (∏ n ∈ B, g n) =
      ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * g n) := by
  induction A using Finset.induction with
  | empty => simp [bernoulliWeight]
  | insert a A ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha]
      · have h1 : ∑ B ∈ A.powerset, (bernoulliWeight (insert a A) p B : ℂ) * (∏ n ∈ B, g n) =
            (1 - p : ℂ) * ∑ B ∈ A.powerset, (bernoulliWeight A p B : ℂ) * (∏ n ∈ B, g n) := by
          rw [mul_sum]; apply sum_congr rfl; intro B hB
          have hcard : B.card ≤ A.card := card_le_card (Finset.mem_powerset.mp hB)
          simp only [bernoulliWeight, card_insert_of_notMem ha]
          rw [show A.card + 1 - B.card = (A.card - B.card) + 1 by omega, pow_succ]
          push_cast; ring
        have h2 : ∑ B ∈ A.powerset.image (insert a),
            (bernoulliWeight (insert a A) p B : ℂ) * (∏ n ∈ B, g n) =
            (p : ℂ) * g a * ∑ B ∈ A.powerset, (bernoulliWeight A p B : ℂ) * (∏ n ∈ B, g n) := by
          rw [Finset.sum_image, mul_sum]
          · apply sum_congr rfl; intro B hB
            have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
            simp only [bernoulliWeight, card_insert_of_notMem ha, card_insert_of_notMem haB,
              prod_insert haB, Nat.add_sub_add_right, pow_succ]
            push_cast; ring
          · intro B₁ hB₁ B₂ hB₂ heq
            have ha1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁ h)
            have ha2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂ h)
            simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using
              congrArg (fun S => S.erase a) heq
        rw [h1, h2, ih]; ring
      · rw [Finset.disjoint_left]; intro B hB1 hB2
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB2
        exact ha (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self a C))

open scoped Classical in
/-- Exact Fourier identity for `P[R(B) - x/Q ∈ ℤ]` when every `n ∈ A` divides `Q`. -/
theorem prob_int_eq_fourier {A : Finset ℕ} {Q : ℕ} (hQ : 0 < Q)
    (hdvd : ∀ n ∈ A, n ∣ Q) (p : ℝ) (x : ℤ) :
    ∑ B ∈ A.powerset,
        (if ∃ k : ℤ, (∑ n ∈ B, (1 : ℚ) / n) - (x : ℚ) / Q = k then bernoulliWeight A p B else 0) =
      (1 / (Q : ℝ)) * ∑ h ∈ freqRange Q,
        (e (-((h * x : ℝ) / Q)) * ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))).re := by
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hQ0_q : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  let mOf (B : Finset ℕ) : ℤ := (∑ n ∈ B, ((Q / n : ℕ) : ℤ)) - x
  have hiff : ∀ B ∈ A.powerset,
      (∃ k : ℤ, (∑ n ∈ B, (1 : ℚ) / n) - (x : ℚ) / Q = k) ↔ (Q : ℤ) ∣ mOf B := by
    intro B hB
    have hsum_q : ∑ n ∈ B, (1 : ℚ) / n = (∑ n ∈ B, ((Q / n : ℕ) : ℚ)) / Q := by
      rw [sum_div]; apply sum_congr rfl; intro n hn
      have hdn := hdvd n (Finset.mem_powerset.mp hB hn)
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hdn hQ).ne'
      have hmul : (n : ℚ) * ((Q / n : ℕ) : ℚ) = (Q : ℚ) := by exact_mod_cast Nat.mul_div_cancel' hdn
      field_simp [hn0, hQ0_q]; linarith
    have hm_eq : (∑ n ∈ B, (1 : ℚ) / n) - (x : ℚ) / Q = (mOf B : ℚ) / Q := by
      rw [hsum_q]; simp only [mOf, Int.cast_sub, Int.cast_sum, Int.cast_natCast]; ring
    rw [hm_eq]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, by
        have hq : (mOf B : ℚ) = (Q : ℚ) * (k : ℚ) := by
          have := (div_eq_iff hQ0_q).mp hk; linarith
        exact_mod_cast hq⟩,
      fun ⟨k, hk⟩ => ⟨k, by
        have : (mOf B : ℚ) = Q * k := by exact_mod_cast hk
        exact (div_eq_iff hQ0_q).mpr (by linarith)⟩⟩
  have hc : (∑ B ∈ A.powerset,
        (if ∃ k : ℤ, (∑ n ∈ B, (1 : ℚ) / n) - (x : ℚ) / Q = k then (bernoulliWeight A p B : ℂ) else 0)) =
      (1 / (Q : ℂ)) * ∑ h ∈ freqRange Q,
        (e (-((h * x : ℝ) / Q)) * ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))) := by
    have h1 : ∀ B ∈ A.powerset,
        (if ∃ k : ℤ, (∑ n ∈ B, (1 : ℚ) / n) - (x : ℚ) / Q = k then (bernoulliWeight A p B : ℂ) else 0) =
          (1 / (Q : ℂ)) * ∑ h ∈ freqRange Q,
            (bernoulliWeight A p B : ℂ) * e ((h * mOf B : ℝ) / Q) := by
      intro B hB
      rw [← mul_sum, sum_e_div_eq hQ (mOf B)]
      by_cases h : (Q : ℤ) ∣ mOf B
      · rw [ite_eq_left ((hiff B hB).mpr h), ite_eq_left h]
        field_simp [show (Q : ℂ) ≠ 0 by exact_mod_cast hQ.ne']
      · rw [ite_eq_right (fun h' => h ((hiff B hB).mp h')), ite_eq_right h, mul_zero]; ring
    rw [sum_congr rfl h1, ← mul_sum, sum_comm]
    congr 1; apply sum_congr rfl; intro h _
    have hfac : ∀ B ∈ A.powerset,
        e ((h * mOf B : ℝ) / Q) = e (-((h * x : ℝ) / Q)) * ∏ n ∈ B, e ((h : ℝ) / n) := by
      intro B hB
      have hprod_e : ∏ n ∈ B, e ((h : ℝ) / n) = e (∑ n ∈ B, (h : ℝ) / n) := by
        induction B using Finset.induction with
        | empty => simp [e_zero]
        | insert a B ha ih =>
            have hB' : B ∈ A.powerset := Finset.mem_powerset.mpr
              ((Finset.subset_insert a B).trans (Finset.mem_powerset.mp hB))
            rw [prod_insert ha, sum_insert ha, ih hB', ← e_add]
      rw [hprod_e, ← e_add]; congr 1
      have hsum_r : ∑ n ∈ B, (h : ℝ) / n = (h : ℝ) * (∑ n ∈ B, ((Q / n : ℕ) : ℝ)) / Q := by
        rw [mul_sum, sum_div]; apply sum_congr rfl; intro n hn
        have hdn := hdvd n (Finset.mem_powerset.mp hB hn)
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hdn hQ).ne'
        have hmul : (n : ℝ) * ((Q / n : ℕ) : ℝ) = (Q : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdn
        field_simp [hn0, hQ0]
        calc (h : ℝ) * (Q : ℝ) = (h : ℝ) * ((n : ℝ) * ((Q / n : ℕ) : ℝ)) := by rw [hmul]
          _ = (h : ℝ) * (n : ℝ) * ((Q / n : ℕ) : ℝ) := by ring
      rw [hsum_r]; simp only [mOf, Int.cast_sub, Int.cast_sum, Int.cast_natCast]; ring
    calc ∑ B ∈ A.powerset, (bernoulliWeight A p B : ℂ) * e ((h * mOf B : ℝ) / Q)
        = e (-((h * x : ℝ) / Q)) * ∑ B ∈ A.powerset,
            (bernoulliWeight A p B : ℂ) * ∏ n ∈ B, e ((h : ℝ) / n) := by
            rw [mul_sum]; apply sum_congr rfl; intro B hB; rw [hfac B hB]; ring
      _ = e (-((h * x : ℝ) / Q)) * ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)) := by
            rw [sum_bernoulliWeight_mul]
  have hre := congrArg Complex.re hc
  have hlhs_re : (∑ B ∈ A.powerset,
      (if ∃ k : ℤ, (∑ n ∈ B, (1 : ℚ) / n) - (x : ℚ) / Q = k then (bernoulliWeight A p B : ℂ) else 0)).re =
      ∑ B ∈ A.powerset,
        (if ∃ k : ℤ, (∑ n ∈ B, (1 : ℚ) / n) - (x : ℚ) / Q = k then bernoulliWeight A p B else 0) := by
    rw [Complex.re_sum]; apply sum_congr rfl; intro B _; split_ifs <;> simp
  have hrhs_re : ((1 / (Q : ℂ)) * ∑ h ∈ freqRange Q,
      (e (-((h * x : ℝ) / Q)) * ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)))).re =
      (1 / (Q : ℝ)) * ∑ h ∈ freqRange Q,
        (e (-((h * x : ℝ) / Q)) * ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))).re := by
    rw [show (1 / (Q : ℂ)) = ((1 / (Q : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
  linarith [hre, hlhs_re, hrhs_re]

/-- `‖(1 - q) + q e(x)‖ ≤ 1 - 8 q (1 - q) x²` for `|x| ≤ 1/2`, `q ∈ [0, 1]`. -/
theorem norm_bernoulli_e_le {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : |x| ≤ 1 / 2) :
    ‖(1 - q : ℂ) + (q : ℂ) * e x‖ ≤ 1 - 8 * q * (1 - q) * x ^ 2 := by
  have hcos : Real.cos (2 * Real.pi * x) ≤ 1 - 8 * x ^ 2 := by
    have hsin_eq : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * |x|) ^ 2 := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul']
      have hsq : Real.sin (Real.pi * |x|) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
        rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      rw [hsq, ← Real.cos_sq_add_sin_sq (Real.pi * x)]; ring
    have hpi_x : Real.pi * |x| ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨mul_nonneg Real.pi_pos.le (abs_nonneg x), by nlinarith [Real.pi_pos, hx]⟩
    have hjordan : 2 * |x| ≤ Real.sin (Real.pi * |x|) := by
      have h := Real.mul_le_sin hpi_x.1 hpi_x.2
      calc 2 * |x| = 2 / Real.pi * (Real.pi * |x|) := by field_simp [Real.pi_ne_zero]
        _ ≤ Real.sin (Real.pi * |x|) := h
    have hsq : 4 * x ^ 2 ≤ Real.sin (Real.pi * |x|) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hjordan 2
      nlinarith [sq_abs x]
    linarith [hsin_eq, hsq]
  have hnorm_sq : ‖(1 - q : ℂ) + (q : ℂ) * e x‖ ^ 2 ≤ (1 - 8 * q * (1 - q) * x ^ 2) ^ 2 := by
    have ⟨hre, him⟩ := e_re_im x
    have hns : ‖(1 - q : ℂ) + (q : ℂ) * e x‖ ^ 2 =
        (1 - q + q * Real.cos (2 * Real.pi * x)) ^ 2 + (q * Real.sin (2 * Real.pi * x)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hre, him]; ring
    rw [hns]
    have hpyth := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    have hid : (1 - q + q * Real.cos (2 * Real.pi * x)) ^ 2 + (q * Real.sin (2 * Real.pi * x)) ^ 2 =
        1 - 2 * q * (1 - q) * (1 - Real.cos (2 * Real.pi * x)) := by
      calc (1 - q + q * Real.cos (2 * Real.pi * x)) ^ 2 + (q * Real.sin (2 * Real.pi * x)) ^ 2
          = (1 - q) ^ 2 + 2 * q * (1 - q) * Real.cos (2 * Real.pi * x) +
              q ^ 2 * (Real.sin (2 * Real.pi * x) ^ 2 + Real.cos (2 * Real.pi * x) ^ 2) := by ring
        _ = (1 - q) ^ 2 + 2 * q * (1 - q) * Real.cos (2 * Real.pi * x) + q ^ 2 * 1 := by rw [hpyth]
        _ = 1 - 2 * q * (1 - q) * (1 - Real.cos (2 * Real.pi * x)) := by ring
    rw [hid]
    have h1 : 8 * x ^ 2 ≤ 1 - Real.cos (2 * Real.pi * x) := by linarith only [hcos]
    have hqq : 0 ≤ q * (1 - q) := mul_nonneg hq0 (by linarith only [hq1])
    have hmul : 16 * q * (1 - q) * x ^ 2 ≤ 2 * q * (1 - q) * (1 - Real.cos (2 * Real.pi * x)) := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * q * (1 - q) by linarith only [hqq])
      linarith only [this]
    have hsq := sq_nonneg (8 * q * (1 - q) * x ^ 2)
    nlinarith only [hmul, hsq]
  have hrhs_nn : 0 ≤ 1 - 8 * q * (1 - q) * x ^ 2 := by
    have hqprod : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
    have hqnn : 0 ≤ q * (1 - q) := mul_nonneg hq0 (by linarith only [hq1])
    have hxsq : x ^ 2 ≤ 1 / 4 := by
      have hab : |x| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs] at hab; linarith only [hab]
    nlinarith [mul_le_mul hqprod hxsq (sq_nonneg x) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  nlinarith [norm_nonneg ((1 - q : ℂ) + (q : ℂ) * e x), hrhs_nn, hnorm_sq]

/-- Elementary `|cos u - (1 - u²/2)| ≤ 4 |u|³` and `|sin u - u| ≤ 4 |u|³` for all `u : ℝ`. -/
private lemma cos_sin_taylor_cubic (u : ℝ) :
    |Real.cos u - (1 - u ^ 2 / 2)| ≤ 4 * |u| ^ 3 ∧ |Real.sin u - u| ≤ 4 * |u| ^ 3 := by
  have h1 : ‖Complex.exp (u * Complex.I) - (1 + (u * Complex.I) + (u * Complex.I) ^ 2 / 2)‖ ≤
      4 * |u| ^ 3 := by
    by_cases hu : |u| ≤ 1
    · have hb := Complex.exp_bound (x := u * Complex.I) (by simpa using hu) (n := 3) (by norm_num)
      rw [show ‖(u : ℂ) * Complex.I‖ = |u| by simp] at hb
      have hsum : ∑ m ∈ range 3, (u * Complex.I) ^ m / (m ! : ℂ) =
          1 + (u * Complex.I) + (u * Complex.I) ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [hsum] at hb
      have hfac : |u| ^ 3 * ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) ≤ 4 * |u| ^ 3 := by
        have hcoef : (Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3) = 4 / 18 := by norm_num [Nat.factorial]
        rw [hcoef]; nlinarith only [pow_nonneg (abs_nonneg u) 3]
      exact hb.trans (by norm_num [Nat.factorial] at hfac ⊢; exact hfac)
    · push Not at hu
      have htri := norm_sub_le (Complex.exp (u * Complex.I))
        (1 + (u * Complex.I) + (u * Complex.I) ^ 2 / 2)
      have he : ‖Complex.exp (u * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I u
      have hpoly : ‖1 + (u * Complex.I) + (u * Complex.I) ^ 2 / 2‖ ≤ 1 + |u| + |u| ^ 2 / 2 := by
        calc ‖1 + (u * Complex.I) + (u * Complex.I) ^ 2 / 2‖
            ≤ ‖1 + (u * Complex.I)‖ + ‖(u * Complex.I) ^ 2 / 2‖ := norm_add_le _ _
          _ ≤ (‖(1 : ℂ)‖ + ‖(u : ℂ) * Complex.I‖) + ‖(u * Complex.I) ^ 2‖ / 2 := by
                gcongr
                · exact norm_add_le _ _
                · simp
          _ = 1 + |u| + |u| ^ 2 / 2 := by simp [norm_pow]
      nlinarith [htri, he, hpoly, sq_nonneg |u|]
  have hre_eq : (Complex.exp (u * Complex.I) - (1 + (u * Complex.I) + (u * Complex.I) ^ 2 / 2)).re =
      Real.cos u - (1 - u ^ 2 / 2) := by
    rw [Complex.exp_ofReal_mul_I]
    simp [sq, Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
  have him_eq : (Complex.exp (u * Complex.I) - (1 + (u * Complex.I) + (u * Complex.I) ^ 2 / 2)).im =
      Real.sin u - u := by
    rw [Complex.exp_ofReal_mul_I]
    simp [sq, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [← hre_eq]; exact (Complex.abs_re_le_norm _).trans h1
  · rw [← him_eq]; exact (Complex.abs_im_le_norm _).trans h1

/-- Major-arc phase Taylor bound: for `q ∈ [0, 1]` and `|z| ≤ 1/10`,
`‖e(-qz)(1 - q + q e(z)) - exp(-2π²q(1-q)z²)‖ ≤ 5000 |z|³`. -/
theorem phase_taylor_bound {q z : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz : |z| ≤ 1 / 10) :
    ‖e (-q * z) * ((1 - q : ℂ) + (q : ℂ) * e z) -
      (Real.exp (-2 * Real.pi ^ 2 * q * (1 - q) * z ^ 2) : ℂ)‖ ≤ 5000 * |z| ^ 3 := by
  have hrew : e (-q * z) * ((1 - q : ℂ) + (q : ℂ) * e z) =
      (1 - q : ℂ) * e (-q * z) + (q : ℂ) * e ((1 - q) * z) := by
    rw [mul_add, mul_left_comm (e (-q * z)), ← e_add, show -q * z + z = (1 - q) * z by ring]; ring
  rw [hrew]
  set u := 2 * Real.pi * (-q * z)
  set v := 2 * Real.pi * ((1 - q) * z)
  set t := 2 * Real.pi ^ 2 * q * (1 - q) * z ^ 2
  have h1q : 0 ≤ 1 - q := by linarith only [hq1]
  have ⟨hcu, hsu⟩ := cos_sin_taylor_cubic u
  have ⟨hcv, hsv⟩ := cos_sin_taylor_cubic v
  have hpi_le : Real.pi ≤ 3.15 := by linarith only [Real.pi_lt_d2]
  have hu_le : |u| ≤ 2 * Real.pi * |z| := by
    have : |u| = q * (2 * Real.pi * |z|) := by
      simp only [u, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hq0]; ring
    rw [this]; exact (mul_le_mul_of_nonneg_right hq1 (by positivity)).trans_eq (one_mul _)
  have hv_le : |v| ≤ 2 * Real.pi * |z| := by
    have : |v| = (1 - q) * (2 * Real.pi * |z|) := by
      simp only [v, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg h1q]; ring
    rw [this]; exact (mul_le_mul_of_nonneg_right (by linarith only [hq0]) (by positivity)).trans_eq (one_mul _)
  have h2pi3 : (2 * Real.pi) ^ 3 ≤ 251 := by
    have h1 := pow_le_pow_left₀ (by linarith only [Real.pi_pos]) (by linarith only [hpi_le] : 2 * Real.pi ≤ 6.3) 3
    have h63 : (6.3 : ℝ) ^ 3 ≤ 251 := by norm_num
    linarith only [h1, h63]
  have hu3 : |u| ^ 3 ≤ 251 * |z| ^ 3 :=
    (pow_le_pow_left₀ (abs_nonneg u) hu_le 3).trans (by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right h2pi3 (pow_nonneg (abs_nonneg z) 3))
  have hv3 : |v| ^ 3 ≤ 251 * |z| ^ 3 :=
    (pow_le_pow_left₀ (abs_nonneg v) hv_le 3).trans (by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right h2pi3 (pow_nonneg (abs_nonneg z) 3))
  have hre_main : (1 - q) * (1 - u ^ 2 / 2) + q * (1 - v ^ 2 / 2) = 1 - t := by
    simp only [u, v, t]; ring
  have him_main : (1 - q) * u + q * v = 0 := by simp only [u, v]; ring
  have hexp_err : |Real.exp (-t) - (1 - t)| ≤ t ^ 2 := by
    have ht0 : 0 ≤ t := by simp only [t]; positivity
    have ht1 : t ≤ 1 := by
      have hqp : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
      have hz2 : z ^ 2 ≤ 1 / 100 := by
        have := pow_le_pow_left₀ (abs_nonneg z) hz 2; rw [sq_abs] at this; linarith only [this]
      have hpi2 : Real.pi ^ 2 ≤ 10 := by
        have h1 := pow_le_pow_left₀ Real.pi_pos.le hpi_le 2
        have h2 : (3.15 : ℝ) ^ 2 ≤ 10 := by norm_num
        linarith only [h1, h2]
      have : t = (2 * Real.pi ^ 2) * (q * (1 - q)) * z ^ 2 := by simp only [t]; ring
      rw [this]
      have h1 : (2 * Real.pi ^ 2) * (q * (1 - q)) ≤ 20 * (1 / 4) :=
        mul_le_mul (by linarith only [hpi2]) hqp (mul_nonneg hq0 h1q) (by norm_num)
      have h2 := mul_le_mul h1 hz2 (sq_nonneg z) (by norm_num)
      linarith only [h2]
    have hb := Real.exp_bound (x := -t) (by simpa [abs_of_nonneg ht0] using ht1) (n := 2) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg ht0] at hb
    have hb2 : |Real.exp (-t) - (1 - t)| ≤ t ^ 2 * (3 / 4) := by
      have hrew : (1 + -t) = 1 - t := by ring
      have hcoef : t ^ 2 * ((3 : ℝ) / (2 * 2)) = t ^ 2 * (3 / 4) := by ring
      rw [hrew, hcoef] at hb; exact hb
    have ht2nn : 0 ≤ t ^ 2 := sq_nonneg t
    linarith only [hb2, ht2nn]
  have ht2 : t ^ 2 ≤ 250 * |z| ^ 3 := by
    have hqprod : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
    have hpi2 : Real.pi ^ 2 ≤ 10 := by
      have h1 := pow_le_pow_left₀ Real.pi_pos.le hpi_le 2
      have h2 : (3.15 : ℝ) ^ 2 ≤ 10 := by norm_num
      linarith only [h1, h2]
    have ht_le : t ≤ 5 * |z| ^ 2 := by
      have : t = (2 * Real.pi ^ 2) * (q * (1 - q)) * z ^ 2 := by simp only [t]; ring
      rw [this, sq_abs]
      have h1 : (2 * Real.pi ^ 2) * (q * (1 - q)) ≤ 20 * (1 / 4) :=
        mul_le_mul (by linarith only [hpi2]) hqprod (mul_nonneg hq0 h1q) (by norm_num)
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg z)).trans_eq (by ring)
    calc t ^ 2 ≤ (5 * |z| ^ 2) ^ 2 := pow_le_pow_left₀ (by simp only [t]; positivity) ht_le 2
      _ = 25 * |z| * |z| ^ 3 := by ring
      _ ≤ 250 * |z| ^ 3 := by
          have : 25 * |z| ≤ 250 := by linarith only [hz]
          exact mul_le_mul_of_nonneg_right this (pow_nonneg (abs_nonneg z) 3)
  set W : ℂ := (1 - q : ℂ) * e (-q * z) + (q : ℂ) * e ((1 - q) * z) - (Real.exp (-t) : ℂ)
  have ⟨hreu, himu⟩ := e_re_im (-q * z)
  have ⟨hrev, himv⟩ := e_re_im ((1 - q) * z)
  have hW_re : |W.re| ≤ 1300 * |z| ^ 3 := by
    have heq : W.re = (1 - q) * (Real.cos u - (1 - u ^ 2 / 2)) +
        q * (Real.cos v - (1 - v ^ 2 / 2)) - (Real.exp (-t) - (1 - t)) := by
      have hre1 : W.re = (1 - q) * Real.cos u + q * Real.cos v - Real.exp (-t) := by
        simp only [W, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, hreu, himu, hrev, himv]
        have h1 : 2 * Real.pi * (-q * z) = u := rfl
        have h2 : 2 * Real.pi * ((1 - q) * z) = v := rfl
        rw [h1, h2]; ring
      rw [hre1]; linarith only [hre_main]
    have htri1 := abs_sub ((1 - q) * (Real.cos u - (1 - u ^ 2 / 2)) +
      q * (Real.cos v - (1 - v ^ 2 / 2))) (Real.exp (-t) - (1 - t))
    have htri2 := abs_add_le ((1 - q) * (Real.cos u - (1 - u ^ 2 / 2)))
      (q * (Real.cos v - (1 - v ^ 2 / 2)))
    rw [abs_mul, abs_of_nonneg h1q, abs_mul, abs_of_nonneg hq0] at htri2
    have hA : (1 - q) * |Real.cos u - (1 - u ^ 2 / 2)| ≤ (1 - q) * (4 * (251 * |z| ^ 3)) :=
      mul_le_mul_of_nonneg_left (hcu.trans (by linarith only [hu3])) h1q
    have hB : q * |Real.cos v - (1 - v ^ 2 / 2)| ≤ q * (4 * (251 * |z| ^ 3)) :=
      mul_le_mul_of_nonneg_left (hcv.trans (by linarith only [hv3])) hq0
    have hAB : (1 - q) * (4 * (251 * |z| ^ 3)) + q * (4 * (251 * |z| ^ 3)) = 1004 * |z| ^ 3 := by ring
    have hC : |Real.exp (-t) - (1 - t)| ≤ 250 * |z| ^ 3 := hexp_err.trans ht2
    have hz3nn : 0 ≤ |z| ^ 3 := pow_nonneg (abs_nonneg z) 3
    have htri : |W.re| ≤ (1 - q) * |Real.cos u - (1 - u ^ 2 / 2)| +
        q * |Real.cos v - (1 - v ^ 2 / 2)| + |Real.exp (-t) - (1 - t)| := by
      rw [heq]; linarith only [htri1, htri2]
    linarith only [htri, hA, hB, hAB, hC, hz3nn]
  have hW_im : |W.im| ≤ 1100 * |z| ^ 3 := by
    have heq : W.im = (1 - q) * (Real.sin u - u) + q * (Real.sin v - v) := by
      have him1 : W.im = (1 - q) * Real.sin u + q * Real.sin v := by
        simp only [W, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.sub_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, hreu, himu, hrev, himv]
        have h1 : 2 * Real.pi * (-q * z) = u := rfl
        have h2 : 2 * Real.pi * ((1 - q) * z) = v := rfl
        rw [h1, h2]; ring
      rw [him1]; linarith only [him_main]
    have htri := abs_add_le ((1 - q) * (Real.sin u - u)) (q * (Real.sin v - v))
    rw [abs_mul, abs_of_nonneg h1q, abs_mul, abs_of_nonneg hq0] at htri
    have hA : (1 - q) * |Real.sin u - u| ≤ (1 - q) * (4 * (251 * |z| ^ 3)) :=
      mul_le_mul_of_nonneg_left (hsu.trans (by linarith only [hu3])) h1q
    have hB : q * |Real.sin v - v| ≤ q * (4 * (251 * |z| ^ 3)) :=
      mul_le_mul_of_nonneg_left (hsv.trans (by linarith only [hv3])) hq0
    have hAB : (1 - q) * (4 * (251 * |z| ^ 3)) + q * (4 * (251 * |z| ^ 3)) = 1004 * |z| ^ 3 := by ring
    have hz3nn : 0 ≤ |z| ^ 3 := pow_nonneg (abs_nonneg z) 3
    have htri' : |W.im| ≤ (1 - q) * |Real.sin u - u| + q * |Real.sin v - v| := by
      rw [heq]; exact htri
    linarith only [htri', hA, hB, hAB, hz3nn]
  have hnorm_le : ‖W‖ ≤ |W.re| + |W.im| := Complex.norm_le_abs_re_add_abs_im W
  have hfinal : |W.re| + |W.im| ≤ 5000 * |z| ^ 3 := by
    linarith only [hW_re, hW_im, pow_nonneg (abs_nonneg z) 3]
  have hgoal_eq : W = (1 - q : ℂ) * e (-q * z) + (q : ℂ) * e ((1 - q) * z) -
      (Real.exp (-2 * Real.pi ^ 2 * q * (1 - q) * z ^ 2) : ℂ) := by
    simp only [W, t]; congr 3; ring
  rw [← hgoal_eq]
  exact hnorm_le.trans hfinal

/-- Product perturbation lemma: `‖∏ (1 + wᵢ) - 1‖ ≤ exp (∑ ‖wᵢ‖) - 1`. -/
lemma norm_prod_one_add_sub_one_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + w i)) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖w i‖) - 1 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      set P := ∏ i ∈ s, (1 + w i)
      rw [show (1 + w a) * P - 1 = w a * (P - 1) + w a + (P - 1) by ring]
      have htri : ‖w a * (P - 1) + w a + (P - 1)‖ ≤ ‖w a‖ * ‖P - 1‖ + ‖w a‖ + ‖P - 1‖ := by
        calc ‖w a * (P - 1) + w a + (P - 1)‖
            ≤ ‖w a * (P - 1) + w a‖ + ‖P - 1‖ := norm_add_le _ _
          _ ≤ ‖w a * (P - 1)‖ + ‖w a‖ + ‖P - 1‖ := by gcongr; exact norm_add_le _ _
          _ = ‖w a‖ * ‖P - 1‖ + ‖w a‖ + ‖P - 1‖ := by rw [norm_mul]
      have h1 : ‖w a‖ ≤ Real.exp ‖w a‖ - 1 := by linarith [Real.add_one_le_exp ‖w a‖]
      have h2 : 0 ≤ Real.exp (∑ i ∈ s, ‖w i‖) - 1 := by
        linarith [Real.one_le_exp (Finset.sum_nonneg (s := s) fun i _ => norm_nonneg (w i))]
      have hexp_eq : Real.exp (‖w a‖ + ∑ i ∈ s, ‖w i‖) - 1 =
          (Real.exp ‖w a‖ - 1) * (Real.exp (∑ i ∈ s, ‖w i‖) - 1) +
          (Real.exp ‖w a‖ - 1) + (Real.exp (∑ i ∈ s, ‖w i‖) - 1) := by
        rw [Real.exp_add]; ring
      rw [hexp_eq]
      nlinarith [htri, ih, h1, h2, norm_nonneg (w a), norm_nonneg (P - 1)]

/-- Elementary Bernoulli MGF bound: `1 - p + p * exp u ≤ exp (p * u + u²)` for `p ∈ [0,1]`, `|u| ≤ 1`. -/
private lemma bernoulli_mgf_le {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu : |u| ≤ 1) :
    1 - p + p * Real.exp u ≤ Real.exp (p * u + u ^ 2) := by
  have he : Real.exp u ≤ 1 + u + u ^ 2 := by
    have hb := Real.exp_bound (x := u) hu (n := 2) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    nlinarith [(abs_le.mp hb).2, sq_abs u, sq_nonneg u]
  have h1 : 1 - p + p * Real.exp u ≤ 1 + (p * u + u ^ 2) := by
    nlinarith [hp0, hp1, he, sq_nonneg u]
  have h2 : 1 + (p * u + u ^ 2) ≤ Real.exp (p * u + u ^ 2) := by
    linarith only [Real.add_one_le_exp (p * u + u ^ 2)]
  exact h1.trans h2

/-- Chernoff tail bound for independent Bernoulli sums `R(B) = ∑_{n ∈ B} 1/n`. -/
theorem bernoulli_tail_le {A : Finset ℕ} {p lam : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : 0 < lam)
    (hsmall : ∀ n ∈ A, 0 < n ∧ lam / (n : ℝ) ≤ 1) :
    ∑ B ∈ A.powerset,
        (if 1 ≤ |∑ n ∈ B, (1 : ℝ) / n - p * recipSum A| then bernoulliWeight A p B else 0) ≤
      2 * Real.exp (-lam + lam ^ 2 * ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ^ 2) := by
  have hmgf : ∀ s : ℝ, |s| = lam →
      ∑ B ∈ A.powerset, bernoulliWeight A p B * Real.exp (s * (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A)) ≤
        Real.exp (lam ^ 2 * ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ^ 2) := by
    intro s hs
    have hprod : ∑ B ∈ A.powerset, bernoulliWeight A p B * Real.exp (s * ∑ n ∈ B, (1 : ℝ) / n) =
        ∏ n ∈ A, (1 - p + p * Real.exp (s / n)) := by
      have hc := congrArg Complex.re (sum_bernoulliWeight_mul A p (fun n => (Real.exp (s / n) : ℂ)))
      have hl : (∑ B ∈ A.powerset, (bernoulliWeight A p B : ℂ) *
          ∏ n ∈ B, (Real.exp (s / n) : ℂ)).re =
          ∑ B ∈ A.powerset, bernoulliWeight A p B * Real.exp (s * ∑ n ∈ B, (1 : ℝ) / n) := by
        rw [Complex.re_sum]; apply sum_congr rfl; intro B _
        rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
        congr 1; rw [← Real.exp_sum, mul_sum]; congr 1; apply sum_congr rfl; intro n _; ring
      have hr : (∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * (Real.exp (s / n) : ℂ))).re =
          ∏ n ∈ A, (1 - p + p * Real.exp (s / n)) := by
        have : ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * (Real.exp (s / n) : ℂ)) =
            ((∏ n ∈ A, (1 - p + p * Real.exp (s / n)) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      rw [← hr, ← hl]; exact hc
    calc ∑ B ∈ A.powerset, bernoulliWeight A p B *
            Real.exp (s * (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A))
        = Real.exp (-s * p * recipSum A) *
            ∑ B ∈ A.powerset, bernoulliWeight A p B * Real.exp (s * ∑ n ∈ B, (1 : ℝ) / n) := by
            rw [mul_sum]; apply sum_congr rfl; intro B _
            rw [show s * (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A) =
              -s * p * recipSum A + s * ∑ n ∈ B, (1 : ℝ) / n by ring, Real.exp_add]; ring
      _ = Real.exp (-s * p * recipSum A) * ∏ n ∈ A, (1 - p + p * Real.exp (s / n)) := by rw [hprod]
      _ ≤ Real.exp (-s * p * recipSum A) * ∏ n ∈ A, Real.exp (p * (s / n) + (s / n) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            have hle_prod : ∀ S : Finset ℕ, S ⊆ A →
                ∏ n ∈ S, (1 - p + p * Real.exp (s / n)) ≤ ∏ n ∈ S, Real.exp (p * (s / n) + (s / n) ^ 2) := by
              intro S
              induction S using Finset.induction with
              | empty => intro _; simp
              | insert a S ha ih =>
                  intro hsub
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  have ha_mem : a ∈ A := hsub (Finset.mem_insert_self a S)
                  have ⟨ha_pos, hsa⟩ := hsmall a ha_mem
                  have habs_sa : |s / (a : ℝ)| ≤ 1 := by
                    rw [abs_div, hs, abs_of_pos (Nat.cast_pos.mpr ha_pos)]; exact hsa
                  have h1 := bernoulli_mgf_le hp0 hp1 habs_sa
                  have h2 := ih ((Finset.subset_insert a S).trans hsub)
                  exact mul_le_mul h1 h2
                    (Finset.prod_nonneg fun n _ => add_nonneg (by linarith only [hp1]) (mul_nonneg hp0 (Real.exp_pos _).le))
                    (Real.exp_pos _).le
            exact hle_prod A (Finset.Subset.refl A)
      _ = Real.exp (-s * p * recipSum A + ∑ n ∈ A, (p * (s / n) + (s / n) ^ 2)) := by
            rw [← Real.exp_sum, ← Real.exp_add]
      _ = Real.exp (lam ^ 2 * ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ^ 2) := by
            congr 1
            have h1 : ∑ n ∈ A, p * (s / n) = s * p * recipSum A := by
              rw [recipSum, mul_sum]; apply sum_congr rfl; intro n _; ring
            have h2 : ∑ n ∈ A, (s / n) ^ 2 = lam ^ 2 * ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ^ 2 := by
              rw [mul_sum]; apply sum_congr rfl; intro n _
              rw [div_pow, show s ^ 2 = lam ^ 2 by rw [← sq_abs s, hs]]; ring
            rw [sum_add_distrib, h1, h2]; ring
  have hside : ∀ sgn : ℝ, |sgn| = 1 →
      ∑ B ∈ A.powerset,
        (if 1 ≤ sgn * (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A) then bernoulliWeight A p B else 0) ≤
      Real.exp (-lam + lam ^ 2 * ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ^ 2) := by
    intro sgn hsgn
    have h1 : Real.exp lam * ∑ B ∈ A.powerset,
        (if 1 ≤ sgn * (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A) then bernoulliWeight A p B else 0) ≤
        ∑ B ∈ A.powerset, bernoulliWeight A p B *
          Real.exp ((sgn * lam) * (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A)) := by
      rw [mul_sum]; apply sum_le_sum; intro B _
      have hw := bernoulliWeight_nonneg (A := A) hp0 hp1 B
      split_ifs with h
      · rw [mul_comm (Real.exp lam)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hw
      · simp [mul_nonneg hw (Real.exp_pos _).le]
    have h2 := hmgf (sgn * lam) (by rw [abs_mul, hsgn, one_mul, abs_of_pos hlam])
    rw [Real.exp_add, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos lam)]
    exact h1.trans h2
  have hsplit : ∑ B ∈ A.powerset,
      (if 1 ≤ |∑ n ∈ B, (1 : ℝ) / n - p * recipSum A| then bernoulliWeight A p B else 0) ≤
      ∑ B ∈ A.powerset,
        (if 1 ≤ 1 * (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A) then bernoulliWeight A p B else 0) +
      ∑ B ∈ A.powerset,
        (if 1 ≤ (-1) * (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A) then bernoulliWeight A p B else 0) := by
    rw [← sum_add_distrib]; apply sum_le_sum; intro B _
    have hw := bernoulliWeight_nonneg (A := A) hp0 hp1 B
    by_cases h : 1 ≤ |∑ n ∈ B, (1 : ℝ) / n - p * recipSum A|
    · rw [ite_eq_left h]
      rcases le_or_gt 0 (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A) with hnn | hlt
      · rw [abs_of_nonneg hnn] at h; rw [ite_eq_left (by linarith)]
        have : 0 ≤ if 1 ≤ (-1) * (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A) then bernoulliWeight A p B else 0 := by
          split_ifs <;> linarith
        linarith
      · rw [abs_of_neg hlt] at h; rw [ite_eq_left (by linarith : 1 ≤ (-1) * (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A))]
        have : 0 ≤ if 1 ≤ 1 * (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A) then bernoulliWeight A p B else 0 := by
          split_ifs <;> linarith
        linarith
    · rw [ite_eq_right h]
      have h1 : 0 ≤ if 1 ≤ 1 * (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A) then bernoulliWeight A p B else 0 := by
        split_ifs <;> linarith
      have h2 : 0 ≤ if 1 ≤ -1 * (∑ n ∈ B, (1 : ℝ) / n - p * recipSum A) then bernoulliWeight A p B else 0 := by
        split_ifs <;> linarith
      linarith
  linarith [hsplit, hside 1 (by norm_num), hside (-1) (by norm_num)]

/-- Centered residue of `h` modulo `n` in `(-n/2, n/2]`. -/
private def centeredMod (h : ℤ) (n : ℕ) : ℤ :=
  let r := h % (n : ℤ)
  if 2 * r ≤ (n : ℤ) then r else r - (n : ℤ)

private lemma centeredMod_spec {h : ℤ} {n : ℕ} (hn : 0 < n) :
    (n : ℤ) ∣ h - centeredMod h n ∧ |(centeredMod h n : ℝ)| ≤ (n : ℝ) / 2 := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hmod_nn : 0 ≤ h % (n : ℤ) := Int.emod_nonneg h hn0.ne'
  have hmod_lt : h % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos h hn0
  simp only [centeredMod]
  split_ifs with hle
  · refine ⟨⟨h / (n : ℤ), by
        have hdm := Int.mul_ediv_add_emod h (n : ℤ)
        have hsub : h - h % (n : ℤ) = (n : ℤ) * (h / (n : ℤ)) := by linarith
        exact hsub⟩, ?_⟩
    rw [abs_le]
    have : 2 * ((h % (n : ℤ) : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    have : (0 : ℝ) ≤ ((h % (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hmod_nn
    constructor <;> linarith
  · refine ⟨⟨h / (n : ℤ) + 1, by
        have hdm := Int.mul_ediv_add_emod h (n : ℤ)
        ring_nf at hdm ⊢; linarith⟩, ?_⟩
    rw [abs_le]
    have h1 : (n : ℝ) < 2 * ((h % (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast (show (n : ℤ) < 2 * (h % (n : ℤ)) by omega)
    have h2 : ((h % (n : ℤ) : ℤ) : ℝ) < (n : ℝ) := by exact_mod_cast hmod_lt
    push_cast; constructor <;> linarith

private lemma e_eq_centeredMod (h : ℤ) {n : ℕ} (hn : 0 < n) :
    e ((h : ℝ) / n) = e ((centeredMod h n : ℝ) / n) := by
  obtain ⟨⟨k, hk⟩, _⟩ := centeredMod_spec (h := h) hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : (h : ℝ) - (centeredMod h n : ℝ) = (n : ℝ) * (k : ℝ) := by exact_mod_cast hk
  rw [show (h : ℝ) / n = (centeredMod h n : ℝ) / n + (k : ℝ) by field_simp [hn0]; linarith,
    e_add, e_int, mul_one]

/-- Helper: given a set of primes of card `> t.primeFactors.card`, pick one coprime to `t`. -/
private lemma exists_prime_coprime_of_card_gt {S : Finset ℕ} {t : ℕ} (ht : 0 < t)
    (hcard : t.primeFactors.card < S.card) (hpr : ∀ p ∈ S, p.Prime) :
    ∃ p ∈ S, p.Coprime t := by
  have hne : (S \ t.primeFactors).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_sdiff_add_card_inter S t.primeFactors
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := t.primeFactors))
    omega
  obtain ⟨p, hp⟩ := hne
  have ⟨hpS, hpnot⟩ := Finset.mem_sdiff.mp hp
  exact ⟨p, hpS, (hpr p hpS).coprime_iff_not_dvd.mpr fun hdvd =>
    hpnot (Nat.mem_primeFactors.mpr ⟨hpr p hpS, hdvd, ht.ne'⟩)⟩

/-- Helper: count of integers `x ∈ (-Q, Q)` divisible by `d > 0` is at most `2 * Q / d + 1`. -/
private lemma card_int_dvd_le (Q d : ℕ) (hd : 0 < d) :
    (((Finset.Ioo (-(Q : ℤ)) (Q : ℤ)).filter fun x : ℤ => (d : ℤ) ∣ x).card : ℝ) ≤
      2 * (Q : ℝ) / (d : ℝ) + 1 := by
  have hd0 : (0 : ℤ) < d := by exact_mod_cast hd
  have hcard : ((Finset.Ioo (-(Q : ℤ)) (Q : ℤ)).filter fun x : ℤ => (d : ℤ) ∣ x).card ≤
      2 * (Q / d) + 1 := by
    have hinj : ∀ x ∈ (Finset.Ioo (-(Q : ℤ)) (Q : ℤ)).filter (fun x : ℤ => (d : ℤ) ∣ x),
        x / (d : ℤ) ∈ Finset.Icc (-((Q / d : ℕ) : ℤ)) ((Q / d : ℕ) : ℤ) := by
      intro x hx
      have ⟨hxI, k, hk⟩ := Finset.mem_filter.mp hx
      have ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hxI
      have hdiv : x / (d : ℤ) = k := by rw [hk, Int.mul_ediv_cancel_left _ hd0.ne']
      rw [hdiv]
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have h1 : (Q : ℤ) < (d : ℤ) * ((Q / d : ℕ) : ℤ) + (d : ℤ) := by
          have := Nat.lt_div_mul_add (a := Q) hd
          exact_mod_cast (show Q < d * (Q / d) + d by rw [Nat.mul_comm]; exact this)
        have h2 : (d : ℤ) * k ≤ -((d : ℤ) * ((Q / d : ℕ) : ℤ) + (d : ℤ)) := by nlinarith
        omega
      · by_contra hgt; push Not at hgt
        have h1 : (Q : ℤ) < (d : ℤ) * ((Q / d : ℕ) : ℤ) + (d : ℤ) := by
          have := Nat.lt_div_mul_add (a := Q) hd
          exact_mod_cast (show Q < d * (Q / d) + d by rw [Nat.mul_comm]; exact this)
        have h2 : (d : ℤ) * ((Q / d : ℕ) : ℤ) + (d : ℤ) ≤ (d : ℤ) * k := by nlinarith
        omega
    calc ((Finset.Ioo (-(Q : ℤ)) (Q : ℤ)).filter fun x : ℤ => (d : ℤ) ∣ x).card
        ≤ (Finset.Icc (-((Q / d : ℕ) : ℤ)) ((Q / d : ℕ) : ℤ)).card := by
            apply Finset.card_le_card_of_injOn (fun x : ℤ => x / (d : ℤ)) hinj
            intro x₁ hx₁ x₂ hx₂ heq; dsimp only at heq
            obtain ⟨k₁, hk₁⟩ := (Finset.mem_filter.mp hx₁).2
            obtain ⟨k₂, hk₂⟩ := (Finset.mem_filter.mp hx₂).2
            rw [hk₁, hk₂, Int.mul_ediv_cancel_left _ hd0.ne', Int.mul_ediv_cancel_left _ hd0.ne'] at heq
            rw [hk₁, hk₂, heq]
      _ = 2 * (Q / d) + 1 := by simp; omega
  have h1 : (((Q / d : ℕ) : ℝ)) ≤ (Q : ℝ) / d := Nat.cast_div_le
  have h2 : (((2 * (Q / d) + 1 : ℕ) : ℝ)) = 2 * ((Q / d : ℕ) : ℝ) + 1 := by push_cast; ring
  have h0 : (((Finset.Ioo (-(Q : ℤ)) (Q : ℤ)).filter fun x : ℤ => (d : ℤ) ∣ x).card : ℝ) ≤
      (((2 * (Q / d) + 1 : ℕ) : ℝ)) := Nat.cast_le.mpr hcard
  have h1' : 2 * ((Q / d : ℕ) : ℝ) ≤ 2 * ((Q : ℝ) / d) := by linarith only [h1]
  have h3 : 2 * ((Q : ℝ) / d) = 2 * (Q : ℝ) / d := by ring
  linarith only [h0, h1', h2, h3]

/-- Helper: count of `h : ℤ` with `|(x - h : ℝ)| < K / 2` is at most `K + 1`. -/
private lemma card_int_near_le (x : ℤ) (K : ℕ) :
    ((Finset.Icc (x - (K : ℤ)) (x + (K : ℤ))).filter fun h : ℤ => |(x - h : ℝ)| < (K : ℝ) / 2).card ≤
      K + 1 := by
  have hsub : (Finset.Icc (x - (K : ℤ)) (x + (K : ℤ))).filter (fun h : ℤ => |(x - h : ℝ)| < (K : ℝ) / 2) ⊆
      Finset.Icc (x - ((K / 2 : ℕ) : ℤ)) (x + ((K / 2 : ℕ) : ℤ)) := by
    intro h hh
    have hlt := (Finset.mem_filter.mp hh).2
    rw [abs_lt] at hlt
    have hd : 2 * (x - h) < (K : ℤ) := by
      exact_mod_cast (show (2 * (x - h : ℤ) : ℝ) < (K : ℝ) by push_cast; linarith)
    have hd' : -((K : ℤ)) < 2 * (x - h) := by
      exact_mod_cast (show -((K : ℝ)) < (2 * (x - h : ℤ) : ℝ) by push_cast; linarith)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc _ ≤ (Finset.Icc (x - ((K / 2 : ℕ) : ℤ)) (x + ((K / 2 : ℕ) : ℤ))).card := Finset.card_le_card hsub
    _ ≤ K + 1 := by simp; omega

/-- Helper: `∏_{p ∈ S} p` divides `m : ℤ` when every `p ∈ S` is prime and divides `m`. -/
private lemma prod_primes_dvd_int {S : Finset ℕ} {m : ℤ} (hpr : ∀ p ∈ S, p.Prime)
    (hdvd : ∀ p ∈ S, (p : ℤ) ∣ m) : ((∏ p ∈ S, p : ℕ) : ℤ) ∣ m := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.prod_insert ha, Nat.cast_mul]
      have ha_p : a.Prime := hpr a (Finset.mem_insert_self a S)
      have hcop : a.Coprime (∏ p ∈ S, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_p : p.Prime := hpr p (Finset.mem_insert_of_mem hp)
        exact (Nat.coprime_primes ha_p hp_p).mpr (fun heq => ha (heq ▸ hp))
      have hcop_z : IsCoprime (a : ℤ) ((∏ p ∈ S, p : ℕ) : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr hcop
      exact hcop_z.mul_dvd (hdvd a (Finset.mem_insert_self a S))
        (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
          (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private lemma inner_major_arc_ge {A : Finset ℕ} {N s Q : ℕ} {p : ℝ}
    (hQ_pos : 0 < Q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmean : p * recipSum A = (s : ℝ) / Q)
    (hM1000 : (1000 : ℝ) ≤ (N : ℝ) / 2048)
    (hM_le_n_all : ∀ n ∈ A, (N : ℝ) / 2048 ≤ (n : ℝ))
    (hA_card_le : (A.card : ℝ) ≤ (N : ℝ))
    (hsmall_err : 10000 * (N : ℝ) * ((N : ℝ) / 2048) ^ (-(6 / 5 : ℝ)) ≤ 1 / 6) :
    (1 : ℝ) ≤ ∑ h ∈ (freqRange Q).filter (fun h : ℤ => |(h : ℝ)| ≤ ((N : ℝ) / 2048) ^ (3 / 5 : ℝ)),
      (e (-((h * (s : ℤ) : ℝ) / Q)) * ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))).re := by
  set M_r : ℝ := (N : ℝ) / 2048
  set H1 : ℝ := M_r ^ (3 / 5 : ℝ)
  have hM_pos : 0 < M_r := by linarith only [hM1000]
  have hH1_nn : 0 ≤ H1 := Real.rpow_nonneg hM_pos.le (3 / 5 : ℝ)
  let term (h : ℤ) : ℝ :=
    (e (-((h * (s : ℤ) : ℝ) / Q)) * ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))).re
  have h0_mem : (0 : ℤ) ∈ (freqRange Q).filter (fun h : ℤ => |(h : ℝ)| ≤ H1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
      simp only [Int.cast_zero, abs_zero]; exact hH1_nn⟩
  have hterm_nn : ∀ h ∈ (freqRange Q).filter (fun h : ℤ => |(h : ℝ)| ≤ H1), 0 ≤ term h := by
    intro h hh
    have hhl : |(h : ℝ)| ≤ H1 := (Finset.mem_filter.mp hh).2
    have hcancel : e (-((h * (s : ℤ) : ℝ) / Q)) * ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)) =
        ∏ n ∈ A, (e (-p * ((h : ℝ) / n)) * ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))) := by
      rw [Finset.prod_mul_distrib]; congr 1
      have hp_e : ∀ T : Finset ℕ, ∏ n ∈ T, e (-p * ((h : ℝ) / n)) = e (∑ n ∈ T, -p * ((h : ℝ) / n)) := by
        intro T
        induction T using Finset.induction with
        | empty => simp [e_zero]
        | insert a T ha ih => rw [prod_insert ha, sum_insert ha, ih, ← e_add]
      rw [hp_e A]; congr 1
      have : ∑ n ∈ A, -p * ((h : ℝ) / n) = -(h : ℝ) * (p * recipSum A) := by
        rw [recipSum, mul_sum, mul_sum]; apply sum_congr rfl; intro n _; ring
      rw [this, hmean, Int.cast_natCast]; ring
    let g (n : ℕ) : ℝ := Real.exp (-2 * Real.pi ^ 2 * p * (1 - p) * ((h : ℝ) / n) ^ 2)
    let G : ℝ := ∏ n ∈ A, g n
    have hG_pos : 0 < G := Finset.prod_pos fun _ _ => Real.exp_pos _
    let w (n : ℕ) : ℂ :=
      (e (-p * ((h : ℝ) / n)) * ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))) / (g n : ℂ) - 1
    have hfac : ∏ n ∈ A, (e (-p * ((h : ℝ) / n)) * ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))) =
        (G : ℂ) * ∏ n ∈ A, (1 + w n) := by
      rw [show (G : ℂ) = ∏ n ∈ A, (g n : ℂ) from Complex.ofReal_prod A g, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro n _
      have hgn : (g n : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
      simp only [w]; field_simp [hgn]; ring
    have hexp_n05 : (1 / 2 : ℝ) ≤ Real.exp (-0.05) := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (Real.exp_pos _) ?_
      have := Real.exp_bound (x := (0.05 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith only [(abs_le.mp this).2]
    have hw_sum : ∑ n ∈ A, ‖w n‖ ≤ 1 / 6 := by
      have hwn : ∀ n ∈ A, ‖w n‖ ≤ 10000 * M_r ^ (-(6 / 5 : ℝ)) := by
        intro n hn
        have hM_le_n : M_r ≤ (n : ℝ) := hM_le_n_all n hn
        have hn_pos_r : (0 : ℝ) < n := lt_of_lt_of_le hM_pos hM_le_n
        have hz : |(h : ℝ) / n| ≤ 1 / 10 := by
          rw [abs_div, abs_of_pos hn_pos_r]
          have h1 : |(h : ℝ)| / n ≤ H1 / M_r := div_le_div₀ hH1_nn hhl hM_pos hM_le_n
          have h2 : H1 / M_r = M_r ^ (-(2 / 5 : ℝ)) := by
            change M_r ^ (3 / 5 : ℝ) / M_r = M_r ^ (-(2 / 5 : ℝ))
            conv_lhs => arg 2; rw [← Real.rpow_one M_r]
            rw [← Real.rpow_sub hM_pos]; norm_num
          have h3 : M_r ^ (-(2 / 5 : ℝ)) ≤ 1 / 10 := by
            rw [Real.rpow_neg hM_pos.le]
            have h10 : (10 : ℝ) ≤ M_r ^ (2 / 5 : ℝ) := by
              calc (10 : ℝ) ≤ (1000 : ℝ) ^ (2 / 5 : ℝ) := by
                    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 5),
                      ← Real.rpow_mul (by norm_num)]; norm_num
                _ ≤ M_r ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) hM1000 (by norm_num)
            rw [one_div]; exact inv_anti₀ (by norm_num) h10
          exact h1.trans (h2.symm ▸ h3)
        have htb := phase_taylor_bound hp0 hp1 hz
        have hg_lo : (1 / 2 : ℝ) ≤ g n := by
          have hqprod : p * (1 - p) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p - 1 / 2)]
          have hpi_le : Real.pi ≤ 3.15 := by linarith only [Real.pi_lt_d2]
          have hpi2 : Real.pi ^ 2 ≤ 10 := by
            have h1 := pow_le_pow_left₀ Real.pi_pos.le hpi_le 2
            linarith only [h1, (by norm_num : (3.15 : ℝ) ^ 2 ≤ 10)]
          have hzsq : ((h : ℝ) / n) ^ 2 ≤ 1 / 100 := by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) hz 2; rw [sq_abs] at h1; linarith only [h1]
          have hprod1 : (2 * Real.pi ^ 2) * (p * (1 - p)) ≤ 20 * (1 / 4) :=
            mul_le_mul (by linarith only [hpi2]) hqprod (mul_nonneg hp0 (by linarith only [hp1])) (by norm_num)
          have hprod2 := mul_le_mul hprod1 hzsq (sq_nonneg _) (by norm_num)
          have heq_t : 2 * Real.pi ^ 2 * p * (1 - p) * ((h : ℝ) / n) ^ 2 =
              (2 * Real.pi ^ 2) * (p * (1 - p)) * ((h : ℝ) / n) ^ 2 := by ring
          exact hexp_n05.trans (Real.exp_le_exp.mpr (by linarith only [hprod2, heq_t]))
        have hz3 : |(h : ℝ) / n| ^ 3 ≤ M_r ^ (-(6 / 5 : ℝ)) := by
          rw [abs_div, abs_of_pos hn_pos_r]
          have h1 : |(h : ℝ)| / n ≤ H1 / M_r := div_le_div₀ hH1_nn hhl hM_pos hM_le_n
          have h2 : (H1 / M_r) ^ 3 = M_r ^ (-(6 / 5 : ℝ)) := by
            change (M_r ^ (3 / 5 : ℝ) / M_r) ^ 3 = M_r ^ (-(6 / 5 : ℝ))
            conv_lhs => arg 1; arg 2; rw [← Real.rpow_one M_r]
            rw [← Real.rpow_sub hM_pos, ← Real.rpow_natCast _ 3,
              ← Real.rpow_mul hM_pos.le]; norm_num
          exact (pow_le_pow_left₀ (by positivity) h1 3).trans_eq h2
        have hgn_pos : 0 < g n := Real.exp_pos _
        have hgn_ne : (g n : ℂ) ≠ 0 := by exact_mod_cast hgn_pos.ne'
        have hw_eq : w n =
            (e (-p * ((h : ℝ) / n)) * ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)) - (g n : ℂ)) / (g n : ℂ) := by
          show (e (-p * ((h : ℝ) / n)) * ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))) / (g n : ℂ) - 1 = _
          field_simp [hgn_ne]
        rw [hw_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hgn_pos.le]
        have hdiv := div_le_div₀ (by positivity) htb (by norm_num : (0 : ℝ) < 1 / 2) hg_lo
        linarith only [hdiv, hz3]
      calc ∑ n ∈ A, ‖w n‖
          ≤ ∑ _n ∈ A, (10000 * M_r ^ (-(6 / 5 : ℝ))) := sum_le_sum hwn
        _ = (A.card : ℝ) * (10000 * M_r ^ (-(6 / 5 : ℝ))) := by simp
        _ ≤ (N : ℝ) * (10000 * M_r ^ (-(6 / 5 : ℝ))) :=
              mul_le_mul_of_nonneg_right hA_card_le (by positivity)
        _ = 10000 * (N : ℝ) * M_r ^ (-(6 / 5 : ℝ)) := by ring
        _ ≤ 1 / 6 := hsmall_err
    have hpert := norm_prod_one_add_sub_one_le A w
    have hexp_half : Real.exp (∑ n ∈ A, ‖w n‖) - 1 ≤ 1 / 2 := by
      have h1 : Real.exp (1 / 6 : ℝ) ≤ 3 / 2 := by
        have := Real.exp_bound (x := (1 / 6 : ℝ)) (by norm_num) (n := 2) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith only [(abs_le.mp this).2]
      linarith only [Real.exp_le_exp.mpr hw_sum, h1]
    have hre_prod : (1 / 2 : ℝ) ≤ (∏ n ∈ A, (1 + w n)).re := by
      have hre := Complex.abs_re_le_norm ((∏ n ∈ A, (1 + w n)) - 1)
      simp only [Complex.sub_re, Complex.one_re] at hre
      linarith only [(abs_le.mp (hre.trans (hpert.trans hexp_half))).1]
    have hterm_eq : term h = G * (∏ n ∈ A, (1 + w n)).re := by
      show (e (-((h * (s : ℤ) : ℝ) / Q)) * ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))).re = _
      rw [hcancel, hfac, Complex.re_ofReal_mul]
    rw [hterm_eq]
    exact mul_nonneg hG_pos.le (by linarith only [hre_prod])
  have h0_eq : term 0 = 1 := by simp [term, e_zero]
  linarith only [single_le_sum hterm_nn h0_mem, h0_eq]

private lemma outer_major_arc_le {A : Finset ℕ} {N s Q : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_prod : (1 / 145 : ℝ) ≤ p * (1 - p))
    (hN_pos : 0 < (N : ℝ)) (hA_hi : ∀ n ∈ A, (n : ℝ) ≤ (N : ℝ))
    (hA_card_lo : 0.5 * (N : ℝ) ≤ (A.card : ℝ))
    (hM1000 : (1000 : ℝ) ≤ (N : ℝ) / 2048)
    (hM_le_n_all : ∀ n ∈ A, (N : ℝ) / 2048 ≤ (n : ℝ))
    (hmtail : ((N : ℝ) / 2048) * Real.exp (-(1 / 38 : ℝ) * (((N : ℝ) / 2048) ^ (3 / 5 : ℝ)) ^ 2 / (N : ℝ)) ≤ 1 / 24) :
    -(1 / 12 : ℝ) ≤
      ∑ h ∈ (freqRange Q).filter (fun h : ℤ => ((N : ℝ) / 2048) ^ (3 / 5 : ℝ) < |(h : ℝ)| ∧ |(h : ℝ)| ≤ (N : ℝ) / 2048 / 2),
        (e (-((h * (s : ℤ) : ℝ) / Q)) * ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))).re := by
  set M_r : ℝ := (N : ℝ) / 2048
  set H1 : ℝ := M_r ^ (3 / 5 : ℝ)
  set H2 : ℝ := M_r / 2
  set S_out : Finset ℤ := (freqRange Q).filter fun h : ℤ => H1 < |(h : ℝ)| ∧ |(h : ℝ)| ≤ H2
  have hM_pos : 0 < M_r := by linarith only [hM1000]
  have hH1_nn : 0 ≤ H1 := Real.rpow_nonneg hM_pos.le (3 / 5 : ℝ)
  let term (h : ℤ) : ℝ :=
    (e (-((h * (s : ℤ) : ℝ) / Q)) * ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))).re
  have hterm_norm : ∀ h : ℤ, |term h| ≤ ∏ n ∈ A, ‖(1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)‖ := fun h =>
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_e, one_mul, norm_prod])
  have hterm_b : ∀ h ∈ S_out, |term h| ≤ Real.exp (-(1 / 38 : ℝ) * H1 ^ 2 / (N : ℝ)) := by
    intro h hh
    have ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hh).2
    have hfac_b : ∀ n ∈ A,
        ‖(1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)‖ ≤ Real.exp (-(1 / 19 : ℝ) * H1 ^ 2 / (N : ℝ) ^ 2) := by
      intro n hn
      have hM_le_n : M_r ≤ (n : ℝ) := hM_le_n_all n hn
      have hn_pos_r : (0 : ℝ) < n := lt_of_lt_of_le hM_pos hM_le_n
      have hhz : |(h : ℝ) / n| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hn_pos_r]
        exact (div_le_div₀ (by change 0 ≤ M_r / 2; linarith only [hM_pos] : 0 ≤ H2) hhi hM_pos hM_le_n).trans_eq
          (by change M_r / 2 / M_r = 1 / 2; field_simp [hM_pos.ne'])
      have hsq : H1 ^ 2 / (N : ℝ) ^ 2 ≤ ((h : ℝ) / n) ^ 2 := by
        rw [div_pow]
        have h1 : H1 / N ≤ |(h : ℝ)| / n := div_le_div₀ (abs_nonneg _) hlo.le hn_pos_r (hA_hi n hn)
        have h2 := pow_le_pow_left₀ (div_nonneg hH1_nn hN_pos.le) h1 2
        rwa [div_pow, div_pow, sq_abs] at h2
      have h19 : (1 / 19 : ℝ) ≤ 8 * p * (1 - p) := by linarith only [hp_prod]
      have hmul := mul_le_mul h19 hsq (div_nonneg (sq_nonneg H1) (sq_nonneg _)) (by nlinarith only [h19])
      calc ‖(1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)‖
          ≤ 1 - 8 * p * (1 - p) * ((h : ℝ) / n) ^ 2 := norm_bernoulli_e_le hp0 hp1 hhz
        _ ≤ Real.exp (-8 * p * (1 - p) * ((h : ℝ) / n) ^ 2) := by
              linarith only [Real.add_one_le_exp (-8 * p * (1 - p) * ((h : ℝ) / n) ^ 2)]
        _ ≤ Real.exp (-(1 / 19 : ℝ) * H1 ^ 2 / (N : ℝ) ^ 2) := by
              apply Real.exp_le_exp.mpr
              have hr : -(1 / 19 : ℝ) * H1 ^ 2 / (N : ℝ) ^ 2 = -((1 / 19 : ℝ) * (H1 ^ 2 / (N : ℝ) ^ 2)) := by ring
              have hl : -8 * p * (1 - p) * ((h : ℝ) / n) ^ 2 = -(8 * p * (1 - p) * ((h : ℝ) / n) ^ 2) := by ring
              linarith only [hmul, hr, hl]
    have hprod_le : ∏ n ∈ A, ‖(1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)‖ ≤
        ∏ _n ∈ A, Real.exp (-(1 / 19 : ℝ) * H1 ^ 2 / (N : ℝ) ^ 2) := by
      have hind : ∀ T : Finset ℕ, T ⊆ A →
          ∏ n ∈ T, ‖(1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)‖ ≤
            ∏ _n ∈ T, Real.exp (-(1 / 19 : ℝ) * H1 ^ 2 / (N : ℝ) ^ 2) := by
        intro T
        induction T using Finset.induction with
        | empty => intro _; simp
        | insert a T ha ih =>
            intro hsub
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hfac_b a (hsub (Finset.mem_insert_self a T)))
              (ih ((Finset.subset_insert a T).trans hsub))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
      exact hind A (Finset.Subset.refl A)
    calc |term h| ≤ ∏ n ∈ A, ‖(1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)‖ := hterm_norm h
      _ ≤ ∏ _n ∈ A, Real.exp (-(1 / 19 : ℝ) * H1 ^ 2 / (N : ℝ) ^ 2) := hprod_le
      _ = Real.exp ((A.card : ℝ) * (-(1 / 19 : ℝ) * H1 ^ 2 / (N : ℝ) ^ 2)) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp (-(1 / 38 : ℝ) * H1 ^ 2 / (N : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have h1 := mul_le_mul_of_nonpos_right hA_card_lo
              (show -(1 / 19 : ℝ) * H1 ^ 2 / (N : ℝ) ^ 2 ≤ 0 by
                have hp : 0 ≤ (1 / 19 : ℝ) * H1 ^ 2 / (N : ℝ) ^ 2 := by positivity
                have hn : -(1 / 19 : ℝ) * H1 ^ 2 / (N : ℝ) ^ 2 = -((1 / 19 : ℝ) * H1 ^ 2 / (N : ℝ) ^ 2) := by ring
                linarith only [hp, hn])
            have h2 : 0.5 * (N : ℝ) * (-(1 / 19 : ℝ) * H1 ^ 2 / (N : ℝ) ^ 2) =
                -(1 / 38 : ℝ) * H1 ^ 2 / (N : ℝ) := by field_simp [hN_pos.ne']; ring
            linarith only [h1, h2]
  have hcard_out : (S_out.card : ℝ) ≤ 2 * M_r := by
    have hsub : S_out ⊆ Finset.Icc (-(⌊H2⌋₊ : ℤ)) (⌊H2⌋₊ : ℤ) := by
      intro h hh
      have hhi := (Finset.mem_filter.mp hh).2.2
      have hna : (h.natAbs : ℝ) = |(h : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have habs : h.natAbs ≤ ⌊H2⌋₊ := Nat.le_floor (hna ▸ hhi)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 : (S_out.card : ℝ) ≤ 2 * (⌊H2⌋₊ : ℝ) + 1 := by
      have := Finset.card_le_card hsub
      have hc : (Finset.Icc (-(⌊H2⌋₊ : ℤ)) (⌊H2⌋₊ : ℤ)).card = 2 * ⌊H2⌋₊ + 1 := by simp; omega
      exact_mod_cast (this.trans_eq hc)
    have h2 : (⌊H2⌋₊ : ℝ) ≤ H2 := Nat.floor_le (by positivity)
    have hH2_eq : 2 * H2 = M_r := by change 2 * (M_r / 2) = M_r; ring
    linarith only [h1, h2, hH2_eq, hM1000]
  have habs_sum : |∑ h ∈ S_out, term h| ≤ 1 / 12 := by
    calc |∑ h ∈ S_out, term h|
        ≤ ∑ h ∈ S_out, |term h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ S_out, Real.exp (-(1 / 38 : ℝ) * H1 ^ 2 / (N : ℝ)) := sum_le_sum hterm_b
      _ = (S_out.card : ℝ) * Real.exp (-(1 / 38 : ℝ) * H1 ^ 2 / (N : ℝ)) := by simp
      _ ≤ (2 * M_r) * Real.exp (-(1 / 38 : ℝ) * H1 ^ 2 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_out (Real.exp_pos _).le
      _ ≤ 2 * (1 / 24 : ℝ) := by linarith only [hmtail]
      _ = 1 / 12 := by norm_num
  linarith only [(abs_le.mp habs_sum).1]

private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa := hf a (Finset.mem_insert_self a t)
      have hfga := hfg a (Finset.mem_insert_self a t)
      exact mul_le_mul hfga
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (hfa.trans hfga)

private lemma real_prod_le_prod_of_subset {ι : Type*} [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, i ∉ s → f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  rw [← Finset.union_sdiff_of_subset hst, Finset.prod_union Finset.disjoint_sdiff]
  have hle1 : ∏ i ∈ t \ s, f i ≤ 1 := by
    have : ∏ i ∈ t \ s, f i ≤ ∏ _i ∈ t \ s, (1 : ℝ) :=
      real_prod_le_prod (fun i hi => h0 i (Finset.mem_sdiff.mp hi).1)
        (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)
    simpa using this
  have hnn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (hst hi)
  exact mul_le_of_le_one_right hnn hle1

private lemma minor_pick_r {N L₀ q p' : ℕ}
    (hN_pos : (0 : ℝ) < N)
    (hlog_ge : (1000 : ℝ) ≤ Real.log (N : ℝ))
    (hL0_le_log : (10 * (L₀ : ℝ)) ≤ Real.log (N : ℝ))
    (hS : 2 ≤ SParam N ∧ SParam N ≤ N ∧
      (N : ℝ) / (2 * (Real.log N) ^ 26) ≤ (SParam N : ℝ) ∧
      (SParam N : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 26 ∧
      Real.sqrt (N : ℝ) ≤ (SParam N : ℝ))
    (hK : (N : ℝ) / (2 * (Real.log N) ^ 6) ≤ (KParam N : ℝ) ∧
      (KParam N : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 6 ∧
      (Real.log N) ^ 6 ≤ (SParam N : ℝ))
    (hL : (Real.log (N : ℝ)) ^ 2 ≤ (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) ∧
      (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 2 ∧
      4 * (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) / Real.log (10 * (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ)) ≤
        (((Ioc ⌈(Real.log (N : ℝ)) ^ 2⌉₊ (10 * ⌈(Real.log (N : ℝ)) ^ 2⌉₊)).filter Nat.Prime).card : ℝ))
    (hPa_5 : (Real.log (N : ℝ)) ^ 17 ≤ (SParam N : ℝ) / 1000)
    (hL₀ : ∀ L : ℕ, L₀ ≤ L → ∀ t : ℕ, 0 < t → t.primeFactors.card ≤ 3 →
      ∃ y ∈ (Ioc L (10 * L)).filter Nat.Prime, y.Coprime t)
    (hq_pr : q.Prime) (hp'_pr : p'.Prime) (hp'_ne_q : p' ≠ q)
    (hp'_gt100 : 100 < p') (hp'_le_S : p' ≤ SParam N)
    (hqp'_le : ((q * p' : ℕ) : ℝ) ≤ (KParam N : ℝ) / (200 * (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ))) :
    ∃ r : ℕ, 0 < r ∧ Squarefree (q * (p' * r)) ∧
      (∀ u ∈ (p' * r).primeFactors, 100 < u ∧ u ≤ SParam N) ∧
      (q * (p' * r)).primeFactors.card ≤ 4 ∧
      2 * KParam N ≤ q * (p' * r) ∧
      ((q * (p' * r) : ℕ) : ℝ) ≤ 20 * Real.log (N : ℝ) * (KParam N : ℝ) := by
  set S := SParam N
  set K := KParam N
  set L : ℕ := ⌈(Real.log (N : ℝ)) ^ 2⌉₊
  have hPa : True ∧ True ∧ True ∧ True ∧ (Real.log (N : ℝ)) ^ 17 ≤ (S : ℝ) / 1000 :=
    ⟨trivial, trivial, trivial, trivial, hPa_5⟩
  have hqp'_pos : 0 < q * p' := Nat.mul_pos hq_pr.pos hp'_pr.pos
  have hqp'_pf : (q * p').primeFactors.card ≤ 2 := by
    rw [Nat.primeFactors_mul hq_pr.ne_zero hp'_pr.ne_zero]
    exact (card_union_le _ _).trans (by rw [hq_pr.primeFactors, hp'_pr.primeFactors]; simp)
  have hL0_S : L₀ ≤ S / 10 := by
    have hlog17 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 17 :=
      le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num : 17 ≠ 0)
    have h1 : (10 * L₀ : ℝ) ≤ (S : ℝ) := by
      linarith only [hL0_le_log, hlog17, hPa.2.2.2.2, Nat.cast_nonneg (α := ℝ) S]
    have h2 : 10 * L₀ ≤ S := by exact_mod_cast h1
    omega
  have h100_S : 100 ≤ S / 10 := by
    have hlog17 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 17 :=
      le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num : 17 ≠ 0)
    have h1 : (1000 : ℝ) ≤ (S : ℝ) := by
      linarith only [hlog_ge, hlog17, hPa.2.2.2.2, Nat.cast_nonneg (α := ℝ) S]
    have h2 : 1000 ≤ S := by exact_mod_cast h1
    omega
  have hqp'_lt_K : q * p' ≤ K := by
    have hL1 : (1 : ℝ) ≤ L := by nlinarith only [hL.1, hlog_ge]
    have h200 : (1 : ℝ) ≤ 200 * (L : ℝ) := by linarith only [hL1]
    have hle_r : ((q * p' : ℕ) : ℝ) ≤ (K : ℝ) :=
      hqp'_le.trans (div_le_self (Nat.cast_nonneg K) h200)
    exact_mod_cast hle_r
  have hL_r1_lo : 2 * K / (q * p') ≥ 200 := by
    have hL1 : (1 : ℝ) ≤ L := by nlinarith only [hL.1, hlog_ge]
    have hmul := (le_div_iff₀ (show (0 : ℝ) < 200 * L by linarith only [hL1])).mp hqp'_le
    have h200r : (200 : ℝ) * ((q * p' : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
      nlinarith only [hmul, hL1, Nat.cast_nonneg (α := ℝ) (q * p')]
    have h200n : 200 * (q * p') ≤ 2 * K := by exact_mod_cast h200r
    exact (Nat.le_div_iff_mul_le hqp'_pos).mpr h200n
  by_cases hcase : 20 * K / (q * p') ≤ S
  · set Lr := 2 * K / (q * p')
    have hLr_ge : max L₀ 100 ≤ Lr := by
      have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL.1
      have hqp'_rpos : (0 : ℝ) < ((q * p' : ℕ) : ℝ) := by exact_mod_cast hqp'_pos
      have h1 : 400 * (L : ℝ) ≤ 2 * (K : ℝ) / ((q * p' : ℕ) : ℝ) := by
        have hm := (le_div_iff₀ (show (0 : ℝ) < 200 * L by linarith only [hLpos])).mp hqp'_le
        exact (le_div_iff₀ hqp'_rpos).mpr (by linarith only [hm])
      have hL0_Lr : L₀ ≤ Lr := by
        have hdm : 2 * K < (q * p') * (Lr + 1) := Nat.lt_mul_div_succ (2 * K) hqp'_pos
        have hc : 2 * (K : ℝ) < ((q * p' : ℕ) : ℝ) * ((Lr : ℝ) + 1) := by exact_mod_cast hdm
        have h2 : 2 * (K : ℝ) / ((q * p' : ℕ) : ℝ) < (Lr : ℝ) + 1 :=
          (div_lt_iff₀ hqp'_rpos).mpr (by linarith only [hc])
        have hL_ge2 : (L₀ : ℝ) ≤ L := by
          have ha : (L₀ : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hL0_le_log, Nat.cast_nonneg (α := ℝ) L₀]
          have hb : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 :=
            le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num : 2 ≠ 0)
          linarith only [hL.1, ha, hb]
        have hlt_r : (L₀ : ℝ) < (Lr : ℝ) + 1 := by linarith only [h1, h2, hL_ge2, hLpos]
        have hlt_n : L₀ < Lr + 1 := by exact_mod_cast hlt_r
        omega
      exact max_le hL0_Lr (by omega)
    obtain ⟨r₁, hr₁P, hr₁_cop⟩ := hL₀ Lr ((le_max_left _ _).trans hLr_ge) (q * p') hqp'_pos (by omega)
    have ⟨hr₁_gt, hr₁_le⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁P).1
    have hr₁_pr : r₁.Prime := (Finset.mem_filter.mp hr₁P).2
    have h10Lr_le : 10 * Lr ≤ S := by
      have h1 : 10 * (2 * K / (q * p')) ≤ 20 * K / (q * p') := by
        have : 10 * (q * p' * (2 * K / (q * p'))) ≤ 20 * K := by
          have := Nat.mul_div_le (2 * K) (q * p'); omega
        exact (Nat.le_div_iff_mul_le hqp'_pos).mpr (by linarith)
      omega
    refine ⟨r₁, hr₁_pr.pos, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show q * (p' * r₁) = (q * p') * r₁ by ring]
      have hsq_qp' : Squarefree (q * p') :=
        (Nat.squarefree_mul ((Nat.coprime_primes hq_pr hp'_pr).mpr hp'_ne_q.symm)).mpr
          ⟨hq_pr.squarefree, hp'_pr.squarefree⟩
      exact (Nat.squarefree_mul hr₁_cop.symm).mpr ⟨hsq_qp', hr₁_pr.squarefree⟩
    · intro u hu
      rw [Nat.primeFactors_mul hp'_pr.ne_zero hr₁_pr.ne_zero, Finset.mem_union] at hu
      rcases hu with h1 | h2
      · rw [hp'_pr.primeFactors, Finset.mem_singleton] at h1; subst h1
        exact ⟨hp'_gt100, hp'_le_S⟩
      · rw [hr₁_pr.primeFactors, Finset.mem_singleton] at h2; subst h2
        exact ⟨by omega, hr₁_le.trans h10Lr_le⟩
    · rw [show q * (p' * r₁) = (q * p') * r₁ by ring,
        Nat.primeFactors_mul hqp'_pos.ne' hr₁_pr.ne_zero]
      exact (card_union_le _ _).trans (by rw [hr₁_pr.primeFactors]; simp; omega)
    · have hdm : 2 * K < (q * p') * (Lr + 1) := Nat.lt_mul_div_succ (2 * K) hqp'_pos
      have hle1 : (q * p') * (Lr + 1) ≤ q * (p' * r₁) := by
        rw [show q * (p' * r₁) = (q * p') * r₁ by ring]; exact Nat.mul_le_mul_left _ hr₁_gt
      omega
    · have h1 : q * (p' * r₁) ≤ 10 * ((q * p') * Lr) := by
        rw [show q * (p' * r₁) = (q * p') * r₁ by ring]
        exact (Nat.mul_le_mul_left _ hr₁_le).trans_eq (by ring)
      have h2 : (q * p') * Lr ≤ 2 * K := Nat.mul_div_le (2 * K) (q * p')
      have h20 : q * (p' * r₁) ≤ 20 * K := by omega
      have h20r : ((q * (p' * r₁) : ℕ) : ℝ) ≤ 20 * (K : ℝ) := by exact_mod_cast h20
      have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hlog_ge]
      have hm := mul_le_mul_of_nonneg_left hlog1 (show (0 : ℝ) ≤ 20 * K by positivity)
      linarith only [h20r, hm]
  · -- S < 20 * K / (q * p'): pick r₁ ∈ (S/10, S], then if needed r₂ ∈ (L₂, 10 L₂] with L₂ = max (2*K/d₁) (max L₀ 100)
    push Not at hcase
    obtain ⟨r₁, hr₁P, hr₁_cop⟩ := hL₀ (S / 10) hL0_S (q * p') hqp'_pos (by omega)
    have ⟨hr₁_gt, hr₁_le10⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁P).1
    have hr₁_pr : r₁.Prime := (Finset.mem_filter.mp hr₁P).2
    have hr₁_le_S : r₁ ≤ S := hr₁_le10.trans (Nat.mul_div_le S 10)
    have hqpr₁_hi : q * (p' * r₁) ≤ 20 * K := by
      have h1 : (q * p') * r₁ ≤ (q * p') * S := Nat.mul_le_mul_left _ hr₁_le_S
      have h3 : S * (q * p') ≤ 20 * K := (Nat.le_div_iff_mul_le hqp'_pos).mp hcase.le
      rw [Nat.mul_comm] at h3
      rw [← Nat.mul_assoc]
      exact h1.trans h3
    have hsq_qpr₁ : Squarefree (q * (p' * r₁)) := by
      rw [show q * (p' * r₁) = (q * p') * r₁ by ring]
      have hsq_qp' : Squarefree (q * p') :=
        (Nat.squarefree_mul ((Nat.coprime_primes hq_pr hp'_pr).mpr hp'_ne_q.symm)).mpr
          ⟨hq_pr.squarefree, hp'_pr.squarefree⟩
      exact (Nat.squarefree_mul hr₁_cop.symm).mpr ⟨hsq_qp', hr₁_pr.squarefree⟩
    by_cases hge2K : 2 * K ≤ q * (p' * r₁)
    · refine ⟨r₁, hr₁_pr.pos, hsq_qpr₁, ?_, ?_, hge2K, ?_⟩
      · intro u hu
        rw [Nat.primeFactors_mul hp'_pr.ne_zero hr₁_pr.ne_zero, Finset.mem_union] at hu
        rcases hu with h1 | h2
        · rw [hp'_pr.primeFactors, Finset.mem_singleton] at h1; subst h1
          exact ⟨hp'_gt100, hp'_le_S⟩
        · rw [hr₁_pr.primeFactors, Finset.mem_singleton] at h2; subst h2
          exact ⟨by omega, hr₁_le_S⟩
      · rw [show q * (p' * r₁) = (q * p') * r₁ by ring,
          Nat.primeFactors_mul hqp'_pos.ne' hr₁_pr.ne_zero]
        exact (card_union_le _ _).trans (by rw [hr₁_pr.primeFactors]; simp; omega)
      · have h20r : ((q * (p' * r₁) : ℕ) : ℝ) ≤ 20 * (K : ℝ) := by exact_mod_cast hqpr₁_hi
        have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hlog_ge]
        have hm := mul_le_mul_of_nonneg_left hlog1 (show (0 : ℝ) ≤ 20 * K by positivity)
        linarith only [h20r, hm]
    · -- Pick r₂ ∈ (L₂, 10 L₂] with L₂ = max (2*K / d₁) (max L₀ 100)
      set d₁ := q * (p' * r₁)
      have hd₁_pos : 0 < d₁ := Nat.mul_pos hq_pr.pos (Nat.mul_pos hp'_pr.pos hr₁_pr.pos)
      have hd₁_pf : d₁.primeFactors.card ≤ 3 := by
        rw [show d₁ = (q * p') * r₁ by ring, Nat.primeFactors_mul hqp'_pos.ne' hr₁_pr.ne_zero]
        exact (card_union_le _ _).trans (by rw [hr₁_pr.primeFactors]; simp; omega)
      set M₀ := max L₀ 100
      set L₂ := max (2 * K / d₁) M₀
      have hM₀_le : 10 * (M₀ : ℝ) ≤ Real.log (N : ℝ) := by
        push_cast [M₀]
        rcases le_total (L₀ : ℝ) 100 with h | h
        · rw [max_eq_right h]; linarith [hlog_ge]
        · rw [max_eq_left h]; linarith [hL0_le_log]
      have h10L₂_le_S : 10 * L₂ ≤ S := by
        have hSpos : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
        have hqp'_rpos : (0 : ℝ) < ((q * p' : ℕ) : ℝ) := by exact_mod_cast hqp'_pos
        have h10_div : 10 * (2 * K / d₁) ≤ S := by
          have hd₁_lb : ((q * p' : ℕ) : ℝ) * ((S : ℝ) / 20) ≤ (d₁ : ℝ) := by
            have hdm : S < 10 * (S / 10 + 1) := by omega
            have hr₁_lb : (S : ℝ) / 20 ≤ (r₁ : ℝ) := by
              have h1 : (S : ℝ) < 10 * ((S / 10 : ℕ) + 1) := by exact_mod_cast hdm
              have h2 : ((S / 10 : ℕ) : ℝ) + 1 ≤ r₁ := by exact_mod_cast hr₁_gt
              have h3 : (1000 : ℝ) ≤ S := by exact_mod_cast (show 1000 ≤ S by omega)
              linarith only [h1, h2, h3]
            have hd₁_eq : (d₁ : ℝ) = ((q * p' : ℕ) : ℝ) * (r₁ : ℝ) := by simp only [d₁]; push_cast; ring
            rw [hd₁_eq]
            exact mul_le_mul_of_nonneg_left hr₁_lb hqp'_rpos.le
          have hL₂_hi : (10 : ℝ) * ((2 * K / d₁ : ℕ) : ℝ) ≤
              400 * (K : ℝ) / (((q * p' : ℕ) : ℝ) * (S : ℝ)) := by
            have h1 : ((2 * K / d₁ : ℕ) : ℝ) ≤ 2 * (K : ℝ) / (d₁ : ℝ) := by
              have hc : ((2 * K / d₁ : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) / (d₁ : ℝ) := Nat.cast_div_le
              simpa [Nat.cast_mul] using hc
            have h2 : 2 * (K : ℝ) / (d₁ : ℝ) ≤ 2 * (K : ℝ) / (((q * p' : ℕ) : ℝ) * ((S : ℝ) / 20)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hd₁_lb
            have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num : (0 : ℝ) ≤ 10)
            have heq : (10 : ℝ) * (2 * (K : ℝ) / (((q * p' : ℕ) : ℝ) * ((S : ℝ) / 20))) =
                400 * (K : ℝ) / (((q * p' : ℕ) : ℝ) * (S : ℝ)) := by
              field_simp [hqp'_rpos.ne', hSpos.ne']; ring
            linarith only [hmul, heq]
          have hbound : 400 * (K : ℝ) / (((q * p' : ℕ) : ℝ) * (S : ℝ)) ≤ (S : ℝ) := by
            rw [div_le_iff₀ (mul_pos hqp'_rpos hSpos)]
            have h1 : (400 : ℝ) * (K : ℝ) ≤ (S : ℝ) ^ 2 := by
              have hK_le_N : 400 * (K : ℝ) ≤ (N : ℝ) := by
                have h6 : (400 : ℝ) ≤ (Real.log (N : ℝ)) ^ 6 := by
                  have := pow_le_pow_left₀ (by norm_num) hlog_ge 6; norm_num at this; linarith only [this]
                have hKl := (le_div_iff₀ (by positivity : (0 : ℝ) < (Real.log (N : ℝ)) ^ 6)).mp hK.2.1
                have hm := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) K)
                linarith only [hKl, hm]
              have hN_le_S2 : (N : ℝ) ≤ (S : ℝ) ^ 2 := by
                have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hS.2.2.2.2 2
                rwa [Real.sq_sqrt hN_pos.le] at hsq
              linarith only [hK_le_N, hN_le_S2]
            have hqp1 : (1 : ℝ) ≤ ((q * p' : ℕ) : ℝ) := by exact_mod_cast hqp'_pos
            have hmul := mul_le_mul_of_nonneg_right hqp1 (sq_nonneg (S : ℝ))
            have heq : (S : ℝ) * (((q * p' : ℕ) : ℝ) * (S : ℝ)) = ((q * p' : ℕ) : ℝ) * (S : ℝ) ^ 2 := by ring
            linarith only [h1, hmul, heq]
          exact_mod_cast (hL₂_hi.trans hbound)
        have hM₀_S : 10 * M₀ ≤ S := by
          have hlog17 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 17 :=
            le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num : 17 ≠ 0)
          have hr : ((10 * M₀ : ℕ) : ℝ) ≤ (S : ℝ) := by
            push_cast; linarith only [hM₀_le, hlog17, hPa.2.2.2.2, hSpos]
          exact_mod_cast hr
        rcases le_total (2 * K / d₁) M₀ with hle | hge
        · rw [show L₂ = M₀ from max_eq_right hle]; exact hM₀_S
        · rw [show L₂ = 2 * K / d₁ from max_eq_left hge]; exact h10_div
      have hL₂_ge_L0 : L₀ ≤ L₂ := (le_max_left L₀ 100).trans (le_max_right _ _)
      have hL₂_ge_100 : 100 ≤ L₂ := (le_max_right L₀ 100).trans (le_max_right _ _)
      obtain ⟨r₂, hr₂P, hr₂_cop⟩ := hL₀ L₂ hL₂_ge_L0 d₁ hd₁_pos hd₁_pf
      have ⟨hr₂_gt, hr₂_le⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₂P).1
      have hr₂_pr : r₂.Prime := (Finset.mem_filter.mp hr₂P).2
      refine ⟨r₁ * r₂, Nat.mul_pos hr₁_pr.pos hr₂_pr.pos, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show q * (p' * (r₁ * r₂)) = d₁ * r₂ by simp only [d₁]; ring]
        exact (Nat.squarefree_mul hr₂_cop.symm).mpr ⟨hsq_qpr₁, hr₂_pr.squarefree⟩
      · intro u hu
        rw [show p' * (r₁ * r₂) = (p' * r₁) * r₂ by ring,
          Nat.primeFactors_mul (Nat.mul_pos hp'_pr.pos hr₁_pr.pos).ne' hr₂_pr.ne_zero,
          Finset.mem_union] at hu
        rcases hu with h1 | h2
        · rw [Nat.primeFactors_mul hp'_pr.ne_zero hr₁_pr.ne_zero, Finset.mem_union] at h1
          rcases h1 with ha | hb
          · rw [hp'_pr.primeFactors, Finset.mem_singleton] at ha; subst ha; exact ⟨hp'_gt100, hp'_le_S⟩
          · rw [hr₁_pr.primeFactors, Finset.mem_singleton] at hb; subst hb; exact ⟨by omega, hr₁_le_S⟩
        · rw [hr₂_pr.primeFactors, Finset.mem_singleton] at h2; subst h2
          exact ⟨by omega, hr₂_le.trans h10L₂_le_S⟩
      · rw [show q * (p' * (r₁ * r₂)) = d₁ * r₂ by simp only [d₁]; ring,
          Nat.primeFactors_mul hd₁_pos.ne' hr₂_pr.ne_zero, hr₂_pr.primeFactors]
        have hu : (d₁.primeFactors ∪ {r₂}).card ≤ d₁.primeFactors.card + ({r₂} : Finset ℕ).card :=
          card_union_le d₁.primeFactors {r₂}
        rw [Finset.card_singleton] at hu
        exact hu.trans (Nat.add_le_add_right hd₁_pf 1)
      · have hdm : 2 * K < d₁ * (2 * K / d₁ + 1) := Nat.lt_mul_div_succ (2 * K) hd₁_pos
        have hle_r₂ : 2 * K / d₁ + 1 ≤ r₂ := by
          have : 2 * K / d₁ ≤ L₂ := le_max_left _ _; omega
        have hmul : d₁ * (2 * K / d₁ + 1) ≤ d₁ * r₂ := Nat.mul_le_mul_left _ hle_r₂
        rw [show q * (p' * (r₁ * r₂)) = d₁ * r₂ by simp only [d₁]; ring]
        exact (lt_of_lt_of_le hdm hmul).le
      · rw [show q * (p' * (r₁ * r₂)) = d₁ * r₂ by simp only [d₁]; ring]
        rcases le_or_gt (2 * K / d₁) M₀ with hle | hgt
        · have hL₂_eq : L₂ = M₀ := max_eq_right hle
          have hr₂_M₀ : (r₂ : ℝ) ≤ Real.log (N : ℝ) := by
            have : (r₂ : ℝ) ≤ 10 * (M₀ : ℝ) := by exact_mod_cast (hL₂_eq ▸ hr₂_le)
            linarith only [this, hM₀_le]
          have hd₁_r : (d₁ : ℝ) ≤ 20 * (K : ℝ) := by exact_mod_cast hqpr₁_hi
          push_cast
          exact mul_le_mul hd₁_r hr₂_M₀ (Nat.cast_nonneg r₂) (by positivity) |>.trans_eq (by ring)
        · have hL₂_eq : L₂ = 2 * K / d₁ := max_eq_left hgt.le
          have h1 : d₁ * r₂ ≤ 10 * (d₁ * (2 * K / d₁)) :=
            (Nat.mul_le_mul_left _ (hL₂_eq ▸ hr₂_le)).trans_eq (by ring)
          have h2 : d₁ * (2 * K / d₁) ≤ 2 * K := Nat.mul_div_le (2 * K) d₁
          have h20 : d₁ * r₂ ≤ 20 * K := by omega
          have h20r : ((d₁ * r₂ : ℕ) : ℝ) ≤ 20 * (K : ℝ) := by exact_mod_cast h20
          have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hlog_ge]
          have hm := mul_le_mul_of_nonneg_left hlog1 (show (0 : ℝ) ≤ 20 * K by positivity)
          linarith only [h20r, hm]

private lemma minor_get_x {N q p' r p : ℕ} {h : ℤ}
    (hN_pos : (0 : ℝ) < N)
    (hlog_ge : (1000 : ℝ) ≤ Real.log (N : ℝ))
    (hlog_pos : 0 < Real.log (N : ℝ))
    (hN : 100000000 ≤ N)
    (hM_le_n_all : ∀ n ∈ smoothSet N (SParam N) (BParam N), (N : ℝ) / 2048 ≤ (n : ℝ))
    (hK : (N : ℝ) / (2 * (Real.log N) ^ 6) ≤ (KParam N : ℝ) ∧
      (KParam N : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 6 ∧
      (Real.log N) ^ 6 ≤ (SParam N : ℝ))
    (hex_mult : ∀ q t : ℕ,
      q.Prime → Squarefree (q * t) →
      (∀ u ∈ t.primeFactors, 100 < u) →
      2 * KParam N ≤ q * t → q * t ≤ N / 10000 →
      (∀ u ∈ (q * t).primeFactors, u ≤ SParam N) →
      (q * t).primeFactors.card ≤ 5 →
      ∃ n ∈ smoothSet N (SParam N) (BParam N), q * t ∣ n ∧ N / 2 < n)
    (hL : (Real.log (N : ℝ)) ^ 2 ≤ (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) ∧
      (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 2 ∧
      4 * (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) / Real.log (10 * (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ)) ≤
        (((Ioc ⌈(Real.log (N : ℝ)) ^ 2⌉₊ (10 * ⌈(Real.log (N : ℝ)) ^ 2⌉₊)).filter Nat.Prime).card : ℝ))
    (hPa_5 : (Real.log (N : ℝ)) ^ 17 ≤ (SParam N : ℝ) / 1000)
    (hq_pr : q.Prime) (hq_le_S : q ≤ SParam N)
    (hp'_pr : p'.Prime) (hr_pos : 0 < r)
    (hsq_qpr : Squarefree (q * (p' * r)))
    (hpr_bds : ∀ u ∈ (p' * r).primeFactors, 100 < u ∧ u ≤ SParam N)
    (hqpr_pf : (q * (p' * r)).primeFactors.card ≤ 4)
    (hqpr_lo : 2 * KParam N ≤ q * (p' * r))
    (hqpr_hi : ((q * (p' * r) : ℕ) : ℝ) ≤ 20 * Real.log (N : ℝ) * (KParam N : ℝ))
    (hpP : p ∈ (Ioc ⌈(Real.log (N : ℝ)) ^ 2⌉₊ (10 * ⌈(Real.log (N : ℝ)) ^ 2⌉₊)).filter Nat.Prime)
    (hp_cop : p.Coprime (q * (p' * r)))
    (hp_avoid : ∀ n ∈ (smoothSet N (SParam N) (BParam N)).filter
      (fun n => q * p' ∣ n ∧ (KParam N : ℝ) / 2 ≤ |(centeredMod h n : ℝ)|), ¬ (p ∣ n)) :
    ∃ x : ℤ, |(x - h : ℝ)| < (KParam N : ℝ) / 2 ∧
      ((q * (p' * r) : ℕ) : ℤ) ∣ x ∧ (p : ℤ) ∣ x := by
  set S := SParam N
  set K := KParam N
  set B := BParam N
  set A := smoothSet N S B
  set M_r : ℝ := (N : ℝ) / 2048
  set L : ℕ := ⌈(Real.log (N : ℝ)) ^ 2⌉₊
  set d_q := q * (p' * r)
  have hPa : True ∧ True ∧ True ∧ True ∧ (Real.log (N : ℝ)) ^ 17 ≤ (S : ℝ) / 1000 :=
    ⟨trivial, trivial, trivial, trivial, hPa_5⟩
  let badQ (h' : ℤ) (q' : ℕ) : Finset ℕ :=
    A.filter fun n => q' ∣ n ∧ (K : ℝ) / 2 ≤ |(centeredMod h' n : ℝ)|
  have ⟨hp_gt, hp_le⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1
  have hp_pr : p.Prime := (Finset.mem_filter.mp hpP).2
  have hp_gt100 : 100 < p := by
    have hsq : (1000 : ℝ) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hlog_ge 2
    have h1000 : (1000 : ℝ) ≤ (L : ℝ) := by linarith only [hL.1, hsq]
    have h1000n : 1000 ≤ L := by exact_mod_cast h1000
    omega
  have hp_le_S : p ≤ S := by
    have hp10L : (p : ℝ) ≤ 10 * (L : ℝ) := by exact_mod_cast hp_le
    have hp20 : (p : ℝ) ≤ 20 * (Real.log (N : ℝ)) ^ 2 := by linarith only [hp10L, hL.2.1]
    have hpow15 : (20 : ℝ) ≤ (Real.log (N : ℝ)) ^ 15 := by
      have h1 : (20 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hlog_ge]
      exact h1.trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num : 15 ≠ 0))
    have hm := mul_le_mul_of_nonneg_right hpow15 (sq_nonneg (Real.log (N : ℝ)))
    have heq : (Real.log (N : ℝ)) ^ 15 * (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ 17 := by ring
    have hpS : (p : ℝ) ≤ (S : ℝ) := by linarith only [hp20, hm, heq, hPa.2.2.2.2, Nat.cast_nonneg (α := ℝ) S]
    exact_mod_cast hpS
  have hsq_full : Squarefree (q * ((p' * r) * p)) := by
    rw [show q * ((p' * r) * p) = d_q * p by simp only [d_q]; ring]
    exact (Nat.squarefree_mul hp_cop.symm).mpr ⟨hsq_qpr, hp_pr.squarefree⟩
  have hd_hi : q * ((p' * r) * p) ≤ N / 10000 := by
    have h1 : ((q * ((p' * r) * p) : ℕ) : ℝ) ≤ (20 * Real.log (N : ℝ) * (K : ℝ)) * (20 * (Real.log (N : ℝ)) ^ 2) := by
      have hp_r : (p : ℝ) ≤ 20 * (Real.log (N : ℝ)) ^ 2 := by
        linarith [show (p : ℝ) ≤ 10 * L by exact_mod_cast hp_le, hL.2.1]
      have hd_r : ((q * (p' * r) : ℕ) : ℝ) ≤ 20 * Real.log (N : ℝ) * (K : ℝ) := hqpr_hi
      have heq_mul : ((q * ((p' * r) * p) : ℕ) : ℝ) = ((q * (p' * r) : ℕ) : ℝ) * (p : ℝ) := by
        push_cast; ring
      rw [heq_mul]
      exact mul_le_mul hd_r hp_r (by positivity) (by positivity)
    have h2 : (20 * Real.log (N : ℝ) * (K : ℝ)) * (20 * (Real.log (N : ℝ)) ^ 2) ≤ (N : ℝ) / 20000 := by
      have hK_hi : (K : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 6 := hK.2.1
      calc (20 * Real.log (N : ℝ) * (K : ℝ)) * (20 * (Real.log (N : ℝ)) ^ 2)
          ≤ 400 * (Real.log (N : ℝ)) ^ 3 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 6) := by
              have : (20 * Real.log (N : ℝ) * (K : ℝ)) * (20 * (Real.log (N : ℝ)) ^ 2) =
                400 * (Real.log (N : ℝ)) ^ 3 * (K : ℝ) := by ring
              rw [this]; gcongr
        _ = (400 / (Real.log (N : ℝ)) ^ 3) * (N : ℝ) := by
              have hne : Real.log (N : ℝ) ≠ 0 := hlog_pos.ne'
              field_simp [hne]
        _ ≤ (N : ℝ) / 20000 := by
              have h8 : (8000000 : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := by
                have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hlog_ge 3
                have hc : (1000 : ℝ) ^ 3 = 1000000000 := by norm_num
                linarith only [h3, hc]
              rw [show (N : ℝ) / 20000 = (1 / 20000) * N by ring]
              apply mul_le_mul_of_nonneg_right _ hN_pos.le
              rw [div_le_div_iff₀ (pow_pos hlog_pos 3) (by norm_num : (0 : ℝ) < 20000)]
              linarith only [h8]
    have h3 : (N : ℝ) / 20000 ≤ (N / 10000 : ℕ) := by
      have hdm : N < 10000 * (N / 10000 + 1) := by omega
      have hc : (N : ℝ) < 10000 * ((N / 10000 : ℕ) + 1) := by exact_mod_cast hdm
      have hNb : (100000000 : ℝ) ≤ N := by exact_mod_cast hN
      linarith only [hc, hNb]
    exact_mod_cast (h1.trans (h2.trans h3))
  have hpf_4 : (q * ((p' * r) * p)).primeFactors.card ≤ 5 := by
    rw [show q * ((p' * r) * p) = d_q * p by simp only [d_q]; ring,
      Nat.primeFactors_mul (Nat.mul_pos hq_pr.pos (Nat.mul_pos hp'_pr.pos hr_pos)).ne' hp_pr.ne_zero,
      hp_pr.primeFactors]
    have hu : (d_q.primeFactors ∪ {p}).card ≤ d_q.primeFactors.card + ({p} : Finset ℕ).card :=
      card_union_le d_q.primeFactors {p}
    rw [Finset.card_singleton] at hu
    exact hu.trans (Nat.add_le_add_right hqpr_pf 1)
  have hsm_all : ∀ u ∈ (q * ((p' * r) * p)).primeFactors, u ≤ S := by
    intro u hu
    rw [show q * ((p' * r) * p) = q * (p' * r) * p by ring,
      Nat.primeFactors_mul (Nat.mul_pos hq_pr.pos (Nat.mul_pos hp'_pr.pos hr_pos)).ne' hp_pr.ne_zero, Finset.mem_union] at hu
    rcases hu with h1 | h2
    · rw [Nat.primeFactors_mul hq_pr.ne_zero (Nat.mul_pos hp'_pr.pos hr_pos).ne_zero,
        Finset.mem_union] at h1
      rcases h1 with ha | hb
      · rw [hq_pr.primeFactors, Finset.mem_singleton] at ha; subst ha; exact hq_le_S
      · exact (hpr_bds u hb).2
    · rw [hp_pr.primeFactors, Finset.mem_singleton] at h2; subst h2; exact hp_le_S
  have hgt100_all : ∀ u ∈ ((p' * r) * p).primeFactors, 100 < u := by
    intro u hu
    rw [Nat.primeFactors_mul (Nat.mul_pos hp'_pr.pos hr_pos).ne' hp_pr.ne_zero, Finset.mem_union] at hu
    rcases hu with h1 | h2
    · exact (hpr_bds u h1).1
    · rw [hp_pr.primeFactors, Finset.mem_singleton] at h2; subst h2; exact hp_gt100
  obtain ⟨n, hnA, hdn, _⟩ := hex_mult q ((p' * r) * p) hq_pr hsq_full hgt100_all
    (by
      have : d_q ≤ q * ((p' * r) * p) := by
        rw [show q * ((p' * r) * p) = d_q * p by simp only [d_q]; ring]
        exact Nat.le_mul_of_pos_right _ hp_pr.pos
      omega)
    hd_hi hsm_all hpf_4
  have hnot_bad : |(centeredMod h n : ℝ)| < (K : ℝ) / 2 := by
    by_contra hge; push Not at hge
    have hmem : n ∈ badQ h (q * p') := Finset.mem_filter.mpr
      ⟨hnA, (show q * p' ∣ d_q by simp only [d_q]; exact ⟨r, by ring⟩).trans
        ((show d_q ∣ q * ((p' * r) * p) by simp only [d_q]; exact ⟨p, by ring⟩).trans hdn), hge⟩
    exact hp_avoid n hmem ((show p ∣ q * ((p' * r) * p) by exact ⟨d_q, by simp only [d_q]; ring⟩).trans hdn)
  have hn_pos : 0 < n := by
    have hle := hM_le_n_all n hnA
    have hMr : 0 < M_r := by change 0 < (N : ℝ) / 2048; linarith only [hN_pos]
    exact_mod_cast (lt_of_lt_of_le hMr hle)
  have ⟨hdvd_sub, _⟩ := centeredMod_spec (h := h) hn_pos
  refine ⟨h - centeredMod h n, by simpa only [Int.cast_sub, sub_sub_cancel_left, abs_neg] using hnot_bad, ?_, ?_⟩
  · exact (Int.natCast_dvd_natCast.mpr ((show d_q ∣ q * ((p' * r) * p) by
      simp only [d_q]; exact ⟨p, by ring⟩).trans hdn)).trans hdvd_sub
  · exact (Int.natCast_dvd_natCast.mpr ((show p ∣ q * ((p' * r) * p) by
      exact ⟨d_q, by simp only [d_q]; ring⟩).trans hdn)).trans hdvd_sub

private lemma minor_for_q {N L₀ q : ℕ} {h : ℤ}
    (hN_pos : (0 : ℝ) < N)
    (hlog_ge : (1000 : ℝ) ≤ Real.log (N : ℝ))
    (hlog_pos : 0 < Real.log (N : ℝ))
    (hL0_le_log : (10 * (L₀ : ℝ)) ≤ Real.log (N : ℝ))
    (hN : 100000000 ≤ N)
    (hll10 : (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hM_le_n_all : ∀ n ∈ smoothSet N (SParam N) (BParam N), (N : ℝ) / 2048 ≤ (n : ℝ))
    (hS : 2 ≤ SParam N ∧ SParam N ≤ N ∧
      (N : ℝ) / (2 * (Real.log N) ^ 26) ≤ (SParam N : ℝ) ∧
      (SParam N : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 26 ∧
      Real.sqrt (N : ℝ) ≤ (SParam N : ℝ))
    (hK : (N : ℝ) / (2 * (Real.log N) ^ 6) ≤ (KParam N : ℝ) ∧
      (KParam N : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 6 ∧
      (Real.log N) ^ 6 ≤ (SParam N : ℝ))
    (hex_mult : ∀ q t : ℕ,
      q.Prime → Squarefree (q * t) →
      (∀ u ∈ t.primeFactors, 100 < u) →
      2 * KParam N ≤ q * t → q * t ≤ N / 10000 →
      (∀ u ∈ (q * t).primeFactors, u ≤ SParam N) →
      (q * t).primeFactors.card ≤ 5 →
      ∃ n ∈ smoothSet N (SParam N) (BParam N), q * t ∣ n ∧ N / 2 < n)
    (hL : (Real.log (N : ℝ)) ^ 2 ≤ (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) ∧
      (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 2 ∧
      4 * (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) / Real.log (10 * (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ)) ≤
        (((Ioc ⌈(Real.log (N : ℝ)) ^ 2⌉₊ (10 * ⌈(Real.log (N : ℝ)) ^ 2⌉₊)).filter Nat.Prime).card : ℝ))
    (hPa : 40 * Real.log (N : ℝ) ≤
        4 * (Real.log (N : ℝ)) ^ 2 / Real.log (20 * (Real.log (N : ℝ)) ^ 2) ∧
      (Real.log (N : ℝ)) ^ 19 ≤ (KParam N : ℝ) ∧
      4000 * (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 6 / 10 ∧
      10000000000000000000000000 * (Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (N : ℝ)) ^ 13 ≤
        (Real.log (N : ℝ)) ^ 17 ∧
      (Real.log (N : ℝ)) ^ 17 ≤ (SParam N : ℝ) / 1000)
    (hprX : ∀ X : ℕ, (Real.log (N : ℝ)) ^ 10 ≤ (X : ℝ) →
      (3 / 5 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤ ((primesUpTo X).card : ℝ))
    (hL₀ : ∀ L : ℕ, L₀ ≤ L → ∀ t : ℕ, 0 < t → t.primeFactors.card ≤ 3 →
      ∃ y ∈ (Ioc L (10 * L)).filter Nat.Prime, y.Coprime t)
    (hq_pr : q.Prime)
    (hq_le_S : q ≤ SParam N)
    (hbad_lt : (((smoothSet N (SParam N) (BParam N)).filter
      (fun n => q ∣ n ∧ (KParam N : ℝ) / 2 ≤ |(centeredMod h n : ℝ)|)).card : ℝ) <
      4000 * (BParam N : ℝ) * (Real.log (N : ℝ)) ^ 13) :
    let P_set : Finset ℕ := (Ioc ⌈(Real.log (N : ℝ)) ^ 2⌉₊ (10 * ⌈(Real.log (N : ℝ)) ^ 2⌉₊)).filter Nat.Prime
    ∃ (x_q : ℤ) (P_q : Finset ℕ),
      |(x_q - h : ℝ)| < (KParam N : ℝ) / 2 ∧ (q : ℤ) ∣ x_q ∧ P_q ⊆ P_set ∧
      (0.9 : ℝ) * (P_set.card : ℝ) ≤ (P_q.card : ℝ) ∧
      ∀ r ∈ P_q, (r : ℤ) ∣ x_q := by
  intro P_set
  set S := SParam N
  set K := KParam N
  set B := BParam N
  set A := smoothSet N S B
  set M_r : ℝ := (N : ℝ) / 2048
  set t_par : ℝ := 4000 * (B : ℝ) * (Real.log (N : ℝ)) ^ 13
  set L : ℕ := ⌈(Real.log (N : ℝ)) ^ 2⌉₊
  have hB_pos : 0 < B := by
    have : (1000000 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ B := Nat.le_ceil _
    exact_mod_cast (by linarith only [this, hll10] : (0 : ℝ) < B)
  have hB_pos_r : (0 : ℝ) < B := by exact_mod_cast hB_pos
  have hB_le : (B : ℝ) ≤ 1100000 * Real.log (Real.log (N : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (1000000 : ℝ) * Real.log (Real.log (N : ℝ)) by linarith only [hll10])
    change (B : ℝ) < 1000000 * Real.log (Real.log (N : ℝ)) + 1 at hlt
    linarith only [hlt, hll10]
  have hP_card_lb : 40 * Real.log (N : ℝ) ≤ (P_set.card : ℝ) := by
    have hlogL_pos : 0 < Real.log (10 * (L : ℝ)) := Real.log_pos (by nlinarith only [hL.1, hlog_ge])
    have hnum : 4 * (Real.log (N : ℝ)) ^ 2 ≤ 4 * (L : ℝ) := by linarith only [hL.1]
    have hden : Real.log (10 * (L : ℝ)) ≤ Real.log (20 * (Real.log (N : ℝ)) ^ 2) :=
      Real.log_le_log (by positivity) (by linarith only [hL.2.1])
    have h1 : 4 * (Real.log (N : ℝ)) ^ 2 / Real.log (20 * (Real.log (N : ℝ)) ^ 2) ≤
        4 * (L : ℝ) / Real.log (10 * (L : ℝ)) :=
      div_le_div₀ (by linarith only [hL.1, sq_nonneg (Real.log (N : ℝ))]) hnum hlogL_pos hden
    exact hPa.1.trans (h1.trans hL.2.2)
  have hP_card_ge100 : (100 : ℝ) ≤ (P_set.card : ℝ) := by linarith only [hP_card_lb, hlog_ge]
  let badQ (h' : ℤ) (q' : ℕ) : Finset ℕ :=
    A.filter fun n => q' ∣ n ∧ (K : ℝ) / 2 ≤ |(centeredMod h' n : ℝ)|
  have hbad_lt' : ((badQ h q).card : ℝ) < t_par := hbad_lt
  set target : ℝ := (P_set.card : ℝ) / (100 * (B : ℝ))
  have htarget_pos : 0 < target := by positivity
  set X : ℕ := ⌈200 * (B : ℝ) * t_par * (Real.log (N : ℝ)) / target⌉₊
  have hX_le_17 : (X : ℝ) ≤ (Real.log (N : ℝ)) ^ 17 := by
    have h1 : 200 * (B : ℝ) * t_par * Real.log (N : ℝ) / target ≤
        3000000000000000000000000 * (Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (N : ℝ)) ^ 13 := by
      have htd : (0.4 : ℝ) * Real.log (N : ℝ) / B ≤ target := by
        simp only [target]
        have h1' := div_le_div_of_nonneg_right hP_card_lb (by positivity : (0 : ℝ) ≤ 100 * B)
        have h2' : 40 * Real.log (N : ℝ) / (100 * (B : ℝ)) = 0.4 * Real.log (N : ℝ) / (B : ℝ) := by ring
        linarith only [h1', h2']
      have hnum : 200 * (B : ℝ) * t_par * Real.log (N : ℝ) =
          800000 * (B : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 14 := by simp only [t_par]; ring
      rw [hnum]
      have hstep1 : 800000 * (B : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 14 / target ≤
          800000 * (B : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 14 / (0.4 * Real.log (N : ℝ) / B) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) htd
      have hstep2 : 800000 * (B : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 14 / (0.4 * Real.log (N : ℝ) / B) =
          2000000 * (B : ℝ) ^ 3 * (Real.log (N : ℝ)) ^ 13 := by
        field_simp [hlog_pos.ne', hB_pos_r.ne']; norm_num
      have hB3 : (B : ℝ) ^ 3 ≤ (1100000 : ℝ) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 3 := by
        calc (B : ℝ) ^ 3 ≤ (1100000 * Real.log (Real.log (N : ℝ))) ^ 3 :=
              pow_le_pow_left₀ hB_pos_r.le hB_le 3
          _ = _ := by rw [mul_pow]
      have hll_nn : 0 ≤ (Real.log (Real.log (N : ℝ))) ^ 3 := pow_nonneg (by linarith only [hll10]) 3
      have hl_nn : 0 ≤ (Real.log (N : ℝ)) ^ 13 := pow_nonneg hlog_pos.le 13
      have hprod_nn : 0 ≤ (Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (N : ℝ)) ^ 13 := mul_nonneg hll_nn hl_nn
      calc _ ≤ 2000000 * (B : ℝ) ^ 3 * (Real.log (N : ℝ)) ^ 13 := hstep1.trans_eq hstep2
        _ ≤ 2000000 * ((1100000 : ℝ) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 3) * (Real.log (N : ℝ)) ^ 13 := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB3 (by norm_num)) hl_nn
        _ ≤ _ := by
              have hc : (2000000 : ℝ) * (1100000 : ℝ) ^ 3 = 2662000000000000000000000 := by norm_num
              have heq1 : 2000000 * ((1100000 : ℝ) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 3) * (Real.log (N : ℝ)) ^ 13 =
                  (2662000000000000000000000 : ℝ) * ((Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (N : ℝ)) ^ 13) := by
                linarith only [show 2000000 * ((1100000 : ℝ) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 3) * (Real.log (N : ℝ)) ^ 13 =
                  (2000000 * (1100000 : ℝ) ^ 3) * ((Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (N : ℝ)) ^ 13) by ring,
                  congrArg (· * ((Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (N : ℝ)) ^ 13)) hc]
              nlinarith only [heq1, hprod_nn]
    have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ 200 * (B : ℝ) * t_par * Real.log (N : ℝ) / target by positivity)
    have hprod_ge1 : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (N : ℝ)) ^ 13 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hll10])) (one_le_pow₀ (by linarith only [hlog_ge]))
    linarith only [hceil_lt, h1, hPa.2.2.2.1, hprod_ge1]
  have hX_lb10 : (Real.log (N : ℝ)) ^ 10 ≤ (X : ℝ) := by
    have h1 : (Real.log (N : ℝ)) ^ 10 ≤ 200 * (B : ℝ) * t_par * Real.log (N : ℝ) / target := by
      rw [le_div_iff₀ htarget_pos]
      simp only [t_par]
      have hP_le : (P_set.card : ℝ) ≤ 20 * (Real.log (N : ℝ)) ^ 2 := by
        have hc : P_set.card ≤ 10 * L := (card_le_card (filter_subset _ _)).trans (by simp; omega)
        have hcr : (P_set.card : ℝ) ≤ 10 * (L : ℝ) := by exact_mod_cast hc
        linarith only [hcr, hL.2.1]
      have htar_le : target ≤ (Real.log (N : ℝ)) ^ 2 / (5 * (B : ℝ)) := by
        simp only [target]
        have hd := div_le_div_of_nonneg_right hP_le (by positivity : (0 : ℝ) ≤ 100 * B)
        have heq : 20 * (Real.log (N : ℝ)) ^ 2 / (100 * (B : ℝ)) = (Real.log (N : ℝ)) ^ 2 / (5 * (B : ℝ)) := by ring
        linarith only [hd, heq]
      calc (Real.log (N : ℝ)) ^ 10 * target
          ≤ (Real.log (N : ℝ)) ^ 10 * ((Real.log (N : ℝ)) ^ 2 / (5 * (B : ℝ))) :=
              mul_le_mul_of_nonneg_left htar_le (by positivity)
        _ ≤ 200 * (B : ℝ) * (4000 * (B : ℝ) * (Real.log (N : ℝ)) ^ 13) * Real.log (N : ℝ) := by
              have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
              have hpow : (Real.log (N : ℝ)) ^ 12 ≤ (Real.log (N : ℝ)) ^ 14 :=
                pow_le_pow_right₀ (by linarith only [hlog_ge]) (by norm_num)
              have hdiv : (Real.log (N : ℝ)) ^ 10 * ((Real.log (N : ℝ)) ^ 2 / (5 * (B : ℝ))) ≤
                  (Real.log (N : ℝ)) ^ 12 := by
                rw [show (Real.log (N : ℝ)) ^ 10 * ((Real.log (N : ℝ)) ^ 2 / (5 * (B : ℝ))) =
                    (Real.log (N : ℝ)) ^ 12 / (5 * (B : ℝ)) by ring]
                exact div_le_self (by positivity) (by linarith only [hB1])
              have hcoef : (1 : ℝ) ≤ 800000 * (B : ℝ) ^ 2 := by nlinarith only [hB1]
              have hmul := mul_le_mul hcoef hpow (by positivity) (by positivity)
              have heq : 200 * (B : ℝ) * (4000 * (B : ℝ) * (Real.log (N : ℝ)) ^ 13) * Real.log (N : ℝ) =
                  800000 * (B : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 14 := by ring
              linarith only [hdiv, hmul, heq]
    exact h1.trans (Nat.le_ceil _)
  -- Pick p' ∈ (Ioc 100 X).filter Nat.Prime, p' ≠ q, with |badQ h (q * p')| ≤ target
  set P' := ((Ioc 100 X).filter Nat.Prime).erase q
  have hP'_gt : (B : ℝ) * t_par / target < (P'.card : ℝ) := by
    have hlogX : Real.log (X : ℝ) ≤ 17 * Real.log (Real.log (N : ℝ)) := by
      have := Real.log_le_log (by positivity) hX_le_17
      rwa [Real.log_pow] at this
    have hlogX_le : Real.log (X : ℝ) ≤ 17 * Real.log (N : ℝ) := by
      have := Real.log_le_sub_one_of_pos hlog_pos; linarith only [this, hlogX]
    have hpr_lo := hprX X hX_lb10
    have hsub : primesUpTo X \ (primesUpTo 100 ∪ {q}) ⊆ P' := by
      intro r hr
      have ⟨hrX, hnot⟩ := Finset.mem_sdiff.mp hr
      have hr' := Finset.mem_filter.mp hrX
      have hrI := Finset.mem_Icc.mp hr'.1
      refine Finset.mem_erase.mpr ⟨fun heq => hnot (Finset.mem_union_right _ (by simp [heq])),
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hrI.2⟩, hr'.2⟩⟩
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr'.2.pos, hle⟩, hr'.2⟩))
    have hdrop : (primesUpTo 100 ∪ {q}).card ≤ 101 := by
      have h1 : (primesUpTo 100).card ≤ 100 := (card_le_card (filter_subset _ _)).trans (by simp)
      exact (card_union_le _ _).trans (by simp; omega)
    have hP'_lb : (3 / 5 : ℝ) * (X : ℝ) / Real.log (X : ℝ) - 101 ≤ (P'.card : ℝ) := by
      have h2 := card_le_card hsub
      have h3 : (primesUpTo X).card ≤ P'.card + 101 := by
        have := card_sdiff_add_card_inter (primesUpTo X) (primesUpTo 100 ∪ {q})
        have := card_le_card (inter_subset_right (s₁ := primesUpTo X) (s₂ := primesUpTo 100 ∪ {q}))
        omega
      have h3r : ((primesUpTo X).card : ℝ) ≤ (P'.card : ℝ) + 101 := by exact_mod_cast h3
      linarith [hpr_lo, h3r]
    have hX_lb : 200 * (B : ℝ) * t_par * Real.log (N : ℝ) / target ≤ (X : ℝ) := Nat.le_ceil _
    have hlogX_pos : 0 < Real.log (X : ℝ) :=
      Real.log_pos (lt_of_lt_of_le (by have : (1 : ℝ) < (Real.log (N : ℝ)) ^ 10 := one_lt_pow₀ (by linarith) (by norm_num); exact this) hX_lb10)
    have hmain : 5 * (B : ℝ) * t_par / target ≤ (3 / 5 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
      have := div_le_div_of_nonneg_left (show 0 ≤ (3 / 5 : ℝ) * (X : ℝ) by positivity) hlogX_pos hlogX_le
      have h2 : (3 / 5 : ℝ) * (200 * (B : ℝ) * t_par * Real.log (N : ℝ) / target) / (17 * Real.log (N : ℝ)) =
          (120 / 17 : ℝ) * ((B : ℝ) * t_par / target) := by field_simp [hlog_pos.ne']; ring
      calc 5 * (B : ℝ) * t_par / target
          = 5 * ((B : ℝ) * t_par / target) := by ring
        _ ≤ (120 / 17 : ℝ) * ((B : ℝ) * t_par / target) := by
              have hnn : 0 ≤ (B : ℝ) * t_par / target := by positivity
              linarith only [hnn]
        _ = (3 / 5 : ℝ) * (200 * (B : ℝ) * t_par * Real.log (N : ℝ) / target) / (17 * Real.log (N : ℝ)) := h2.symm
        _ ≤ (3 / 5 : ℝ) * (X : ℝ) / (17 * Real.log (N : ℝ)) := by gcongr
        _ ≤ (3 / 5 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := this
    have hbt_big : 100 ≤ (B : ℝ) * t_par / target := by
      rw [le_div_iff₀ htarget_pos]
      have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB_pos
      have htar_le : target ≤ (Real.log (N : ℝ)) ^ 2 := by
        have hP_le : (P_set.card : ℝ) ≤ 20 * (Real.log (N : ℝ)) ^ 2 := by
          have hc : P_set.card ≤ 10 * L := (card_le_card (filter_subset _ _)).trans (by simp; omega)
          have hcr : (P_set.card : ℝ) ≤ 10 * (L : ℝ) := by exact_mod_cast hc
          linarith only [hcr, hL.2.1]
        have h100 : 20 * (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 * (100 * (B : ℝ)) := by
          nlinarith only [hB1, sq_nonneg (Real.log (N : ℝ))]
        exact (div_le_iff₀ (show (0 : ℝ) < 100 * B by positivity)).mpr (hP_le.trans h100)
      have hpow : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 13 :=
        pow_le_pow_right₀ (by linarith only [hlog_ge]) (by norm_num)
      have hcoef : (100 : ℝ) ≤ 4000 * (B : ℝ) ^ 2 := by nlinarith only [hB1]
      have hmul := mul_le_mul hcoef hpow (by positivity) (by positivity)
      have heq : (B : ℝ) * t_par = 4000 * (B : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 13 := by
        change (B : ℝ) * (4000 * (B : ℝ) * (Real.log (N : ℝ)) ^ 13) = _
        ring
      have h100t : 100 * target ≤ 100 * (Real.log (N : ℝ)) ^ 2 := by linarith only [htar_le]
      linarith only [h100t, hmul, heq]
    linarith only [hP'_lb, hmain, hbt_big, show 5 * (B : ℝ) * t_par / target = 5 * ((B : ℝ) * t_par / target) by ring]
  have hex_p' : ∃ p' ∈ P', ((badQ h (q * p')).card : ℝ) ≤ target := by
    by_contra hall; push Not at hall
    have hlo : (P'.card : ℝ) * target < ∑ p' ∈ P', ((badQ h (q * p')).card : ℝ) := by
      have hne : P'.Nonempty := by
        rw [← Finset.card_pos]
        have hpos : (0 : ℝ) < P'.card := lt_of_le_of_lt (by positivity) hP'_gt
        exact_mod_cast hpos
      calc (P'.card : ℝ) * target = ∑ _p' ∈ P', target := by simp
        _ < ∑ p' ∈ P', ((badQ h (q * p')).card : ℝ) := Finset.sum_lt_sum_of_nonempty hne hall
    have hhi : ∑ p' ∈ P', ((badQ h (q * p')).card : ℝ) ≤ (B : ℝ) * ((badQ h q).card : ℝ) := by
      have hswap : ∑ p' ∈ P', (badQ h (q * p')).card =
          ∑ n ∈ badQ h q, (P'.filter fun p' => p' ∣ n).card := by
        calc ∑ p' ∈ P', (badQ h (q * p')).card
            = ∑ p' ∈ P', ∑ n ∈ badQ h q, if p' ∣ n then 1 else 0 := by
                apply sum_congr rfl; intro p' _
                have hp'_pr : p'.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp ‹_›).2).2
                have hp'_ne : p' ≠ q := (Finset.mem_erase.mp ‹_›).1
                have hcop : q.Coprime p' := (Nat.coprime_primes hq_pr hp'_pr).mpr hp'_ne.symm
                rw [← card_filter]; congr 1; ext n
                simp only [badQ, Finset.mem_filter]
                exact ⟨fun ⟨hnA, hd, hhn⟩ => ⟨⟨hnA, dvd_of_mul_right_dvd hd, hhn⟩, dvd_of_mul_left_dvd hd⟩,
                  fun ⟨⟨hnA, hdq, hhn⟩, hdp⟩ => ⟨hnA, hcop.mul_dvd_of_dvd_of_dvd hdq hdp, hhn⟩⟩
          _ = ∑ n ∈ badQ h q, ∑ p' ∈ P', if p' ∣ n then 1 else 0 := sum_comm
          _ = ∑ n ∈ badQ h q, (P'.filter fun p' => p' ∣ n).card := by
                apply sum_congr rfl; intro n _; rw [card_filter]
      have hswap_r : ∑ p' ∈ P', ((badQ h (q * p')).card : ℝ) =
          ∑ n ∈ badQ h q, ((P'.filter fun p' => p' ∣ n).card : ℝ) := by exact_mod_cast hswap
      rw [hswap_r]
      calc ∑ n ∈ badQ h q, ((P'.filter fun p' => p' ∣ n).card : ℝ)
          ≤ ∑ _n ∈ badQ h q, (B : ℝ) := by
              apply sum_le_sum; intro n hn
              have hnA := (Finset.mem_filter.mp hn).1
              have hn_pos : n ≠ 0 := by
                have := hM_le_n_all n hnA; intro h0; simp [h0] at this; linarith [show 0 < M_r by positivity]
              have hsub : P'.filter (fun p' => p' ∣ n) ⊆ n.primeFactors := by
                intro p' hp'
                have ⟨hp'P, hd⟩ := Finset.mem_filter.mp hp'
                exact Nat.mem_primeFactors.mpr
                  ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp hp'P).2).2, hd, hn_pos⟩
              exact_mod_cast (card_le_card hsub).trans (Finset.mem_filter.mp hnA).2.2.2
        _ = (B : ℝ) * ((badQ h q).card : ℝ) := by simp; ring
    have := (div_lt_iff₀ htarget_pos).mp hP'_gt
    nlinarith [hlo, hhi, hbad_lt, hB_pos_r]
  obtain ⟨p', hp'P, hbad_qp'⟩ := hex_p'
  have hp'_ne_q : p' ≠ q := (Finset.mem_erase.mp hp'P).1
  have hp'_gt100 : 100 < p' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hp'P).2).1).1
  have hp'_le_X : p' ≤ X := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hp'P).2).1).2
  have hp'_pr : p'.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hp'P).2).2
  have hp'_le_S : p' ≤ S := by
    have hp'_r : (p' : ℝ) ≤ X := by exact_mod_cast hp'_le_X
    have h1 : (p' : ℝ) ≤ S := (hp'_r.trans hX_le_17).trans (by linarith only [hPa.2.2.2.2, Nat.cast_nonneg (α := ℝ) S])
    exact_mod_cast h1
  -- Size bound: q * p' ≤ S * X ≤ K / (200 * L)
  have hqp'_le : ((q * p' : ℕ) : ℝ) ≤ (K : ℝ) / (200 * (L : ℝ)) := by
    have h1 : ((q * p' : ℕ) : ℝ) ≤ (S : ℝ) * (Real.log (N : ℝ)) ^ 17 := by
      push_cast; exact mul_le_mul (by exact_mod_cast hq_le_S)
        ((by exact_mod_cast hp'_le_X : (p' : ℝ) ≤ X).trans hX_le_17) (by positivity) (by positivity)
    have h2 : (S : ℝ) * (Real.log (N : ℝ)) ^ 17 * (200 * (L : ℝ)) ≤ (K : ℝ) := by
      have hS_hi : (S : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 26 := hS.2.2.2.1
      have hL_hi : (L : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 2 := hL.2.1
      have hK_lo : (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 6) ≤ (K : ℝ) := hK.1
      have h200L : 200 * (L : ℝ) ≤ 400 * (Real.log (N : ℝ)) ^ 2 := by linarith only [hL_hi]
      have hmul1 : (S : ℝ) * (Real.log (N : ℝ)) ^ 17 ≤
          ((N : ℝ) / (Real.log (N : ℝ)) ^ 26) * (Real.log (N : ℝ)) ^ 17 :=
        mul_le_mul_of_nonneg_right hS_hi (by positivity)
      calc (S : ℝ) * (Real.log (N : ℝ)) ^ 17 * (200 * (L : ℝ))
          ≤ ((N : ℝ) / (Real.log (N : ℝ)) ^ 26) * (Real.log (N : ℝ)) ^ 17 * (400 * (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul hmul1 h200L (by positivity) (by positivity)
        _ = (400 / (Real.log (N : ℝ)) ^ 7) * (N : ℝ) := by
              have hne : Real.log (N : ℝ) ≠ 0 := hlog_pos.ne'
              field_simp [hne]
        _ ≤ (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 6) := by
              rw [le_div_iff₀ (by positivity)]
              have hne : Real.log (N : ℝ) ≠ 0 := hlog_pos.ne'
              have h800 : 800 / Real.log (N : ℝ) ≤ 1 :=
                (div_le_one hlog_pos).mpr (by linarith only [hlog_ge])
              have heq : 400 / (Real.log (N : ℝ)) ^ 7 * (N : ℝ) * (2 * (Real.log (N : ℝ)) ^ 6) =
                  (800 / Real.log (N : ℝ)) * (N : ℝ) := by field_simp [hne]; ring
              rw [heq]
              exact mul_le_of_le_one_left hN_pos.le h800
        _ ≤ (K : ℝ) := hK_lo
    exact h1.trans ((le_div_iff₀ (by
      have : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL.1; positivity)).mpr h2)
  have hqp'_pos : 0 < q * p' := Nat.mul_pos hq_pr.pos hp'_pr.pos
  have hqp'_pf : (q * p').primeFactors.card ≤ 2 := by
    rw [Nat.primeFactors_mul hq_pr.ne_zero hp'_pr.ne_zero]
    exact (card_union_le _ _).trans (by rw [hq_pr.primeFactors, hp'_pr.primeFactors]; simp)
  have hex_r := minor_pick_r hN_pos hlog_ge hL0_le_log hS hK hL hPa.2.2.2.2 hL₀
    hq_pr hp'_pr hp'_ne_q hp'_gt100 hp'_le_S hqp'_le
  obtain ⟨r, hr_pos, hsq_qpr, hpr_bds, hqpr_pf, hqpr_lo, hqpr_hi⟩ := hex_r
  set d_q := q * (p' * r)
  set P_q := P_set.filter fun p => p.Coprime d_q ∧ ∀ n ∈ badQ h (q * p'), ¬ (p ∣ n)
  have hPq_sub : P_q ⊆ P_set := filter_subset _ _
  have hPq_card : (0.9 : ℝ) * (P_set.card : ℝ) ≤ (P_q.card : ℝ) := by
    have hexcl : P_set \ P_q ⊆
        d_q.primeFactors ∪ (badQ h (q * p')).biUnion Nat.primeFactors := by
      intro p hp
      have ⟨hpP, hpnot⟩ := Finset.mem_sdiff.mp hp
      have hp_pr := (Finset.mem_filter.mp hpP).2
      by_cases hcop : p.Coprime d_q
      · apply Finset.mem_union_right
        have : ¬ ∀ n ∈ badQ h (q * p'), ¬ (p ∣ n) := fun hall =>
          hpnot (Finset.mem_filter.mpr ⟨hpP, hcop, hall⟩)
        push Not at this
        obtain ⟨n, hn, hdn⟩ := this
        have hn_pos : n ≠ 0 := by
          have := hM_le_n_all n (Finset.mem_filter.mp hn).1
          intro h0; simp [h0] at this; linarith [show 0 < M_r by positivity]
        exact Finset.mem_biUnion.mpr ⟨n, hn, Nat.mem_primeFactors.mpr ⟨hp_pr, hdn, hn_pos⟩⟩
      · apply Finset.mem_union_left
        have hdv : p ∣ d_q := by
          by_contra hnd; exact hcop (hp_pr.coprime_iff_not_dvd.mpr hnd)
        exact Nat.mem_primeFactors.mpr ⟨hp_pr, hdv, (Nat.mul_pos hq_pr.pos (Nat.mul_pos hp'_pr.pos hr_pos)).ne'⟩
    have hbad_cnt : ((P_set \ P_q).card : ℝ) ≤ 4 + (B : ℝ) * target := by
      have hu : ((P_set \ P_q).card : ℝ) ≤
          (d_q.primeFactors.card : ℝ) +
          ∑ n ∈ badQ h (q * p'), (n.primeFactors.card : ℝ) := by
        exact_mod_cast (card_le_card hexcl).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      have hsum_om : ∑ n ∈ badQ h (q * p'), (n.primeFactors.card : ℝ) ≤ (B : ℝ) * ((badQ h (q * p')).card : ℝ) := by
        calc ∑ n ∈ badQ h (q * p'), (n.primeFactors.card : ℝ)
            ≤ ∑ _n ∈ badQ h (q * p'), (B : ℝ) := sum_le_sum fun n hn =>
                by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.2.2
          _ = (B : ℝ) * ((badQ h (q * p')).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hd_pf_r : (d_q.primeFactors.card : ℝ) ≤ 4 := by exact_mod_cast (hqpr_pf.trans (by norm_num))
      have hmul := mul_le_mul_of_nonneg_left hbad_qp' hB_pos_r.le
      linarith only [hu, hsum_om, hmul, hd_pf_r]
    have hBt : (B : ℝ) * target = (P_set.card : ℝ) / 100 := by
      simp only [target]; field_simp [hB_pos_r.ne']
    have hdiff : (P_q.card : ℝ) = (P_set.card : ℝ) - ((P_set \ P_q).card : ℝ) := by
      have : ((P_set \ P_q).card : ℝ) + (P_q.card : ℝ) = (P_set.card : ℝ) := by
        exact_mod_cast card_sdiff_add_card_eq_card hPq_sub
      linarith
    linarith [hdiff, hbad_cnt, hBt, hP_card_ge100]
  -- Pick any p₀ ∈ P_q to get x_q; show uniqueness implies ∀ p ∈ P_q, p ∣ x_q!
  have hP_q_ne : P_q.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast (by linarith [hPq_card, hP_card_ge100] : (0 : ℝ) < P_q.card)
  have hget_x : ∀ p ∈ P_q, ∃ x : ℤ, |(x - h : ℝ)| < (K : ℝ) / 2 ∧ (d_q : ℤ) ∣ x ∧ (p : ℤ) ∣ x :=
    fun p hp => by
      have ⟨hpP, hp_cop, hp_avoid⟩ := Finset.mem_filter.mp hp
      exact minor_get_x hN_pos hlog_ge hlog_pos hN hM_le_n_all hK hex_mult hL hPa.2.2.2.2
        hq_pr hq_le_S hp'_pr hr_pos hsq_qpr hpr_bds hqpr_pf hqpr_lo hqpr_hi hpP hp_cop hp_avoid
  obtain ⟨p₀, hp₀⟩ := hP_q_ne
  obtain ⟨x_q, hxq_near, hxq_dq, _⟩ := hget_x p₀ hp₀
  refine ⟨x_q, P_q, hxq_near,
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right q (p' * r))) hxq_dq,
    hPq_sub, hPq_card, fun p hp => ?_⟩
  obtain ⟨xp, hxp_near, hxp_dq, hxp_p⟩ := hget_x p hp
  have heq : xp = x_q := by
    by_contra hne
    have hdvd_diff : (d_q : ℤ) ∣ xp - x_q := dvd_sub hxp_dq hxq_dq
    have hpos_diff : (d_q : ℝ) ≤ |(xp - x_q : ℝ)| := by
      have hne' : xp - x_q ≠ 0 := sub_ne_zero.mpr hne
      have hle_z : (d_q : ℤ) ≤ |xp - x_q| := by
        rcases le_or_gt 0 (xp - x_q) with h0 | h0
        · rw [abs_of_nonneg h0]; exact Int.le_of_dvd (lt_of_le_of_ne h0 hne'.symm) hdvd_diff
        · rw [abs_of_neg h0]; exact Int.le_of_dvd (neg_pos.mpr h0) (dvd_neg.mpr hdvd_diff)
      have hle_r : (d_q : ℝ) ≤ ((|xp - x_q| : ℤ) : ℝ) := by exact_mod_cast hle_z
      rwa [Int.cast_abs, Int.cast_sub] at hle_r
    have hlt_K : |(xp - x_q : ℝ)| < (K : ℝ) := by
      have := abs_sub (xp - h : ℝ) (x_q - h : ℝ)
      rw [show (xp - h : ℝ) - (x_q - h) = xp - x_q by ring] at this
      linarith [this, hxp_near, hxq_near]
    have hdq_ge : (2 * K : ℝ) ≤ d_q := by exact_mod_cast hqpr_lo
    linarith [hpos_diff, hlt_K, hdq_ge]
  exact heq ▸ hxp_p

private lemma minor_sum_tail {Q_A : Finset ℕ} {N : ℕ}
    (hN : 2 ≤ N) (hN_pos : (0 : ℝ) < N) (hQA_le_N : Q_A.card ≤ N) :
    ∑ E ∈ Q_A.powerset.erase ∅, 3 * (N : ℝ) * (N : ℝ) ^ (-(9 : ℤ) * (E.card : ℤ)) ≤
      6 / (N : ℝ) ^ 7 := by
  have hstep_s : ∀ s ∈ Finset.Icc 1 Q_A.card,
      ∑ E ∈ (Q_A.powerset.erase ∅).filter (fun E => E.card = s),
        3 * (N : ℝ) * (N : ℝ) ^ (-(9 : ℤ) * (E.card : ℤ)) ≤
        3 * (N : ℝ) * (N : ℝ) ^ (-(8 : ℤ) * (s : ℤ)) := by
    intro s _
    have hcnt : (((Q_A.powerset.erase ∅).filter fun E => E.card = s).card : ℝ) ≤ (N : ℝ) ^ s := by
      have h1 : (Q_A.powerset.erase ∅).filter (fun E => E.card = s) ⊆ Q_A.powersetCard s := by
        intro E hE
        exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hE).1).2,
          (Finset.mem_filter.mp hE).2⟩
      have h2 : Q_A.card.choose s ≤ Q_A.card ^ s := by
        have hle := Nat.descFactorial_le_pow Q_A.card s
        have h3 := Nat.descFactorial_eq_factorial_mul_choose Q_A.card s
        have h4 : 1 ≤ s ! := Nat.factorial_pos s
        have h5 : Q_A.card.choose s ≤ Q_A.card.descFactorial s := by
          rw [h3]; exact Nat.le_mul_of_pos_left _ h4
        exact h5.trans hle
      have hcard_nat : ((Q_A.powerset.erase ∅).filter fun E => E.card = s).card ≤ N ^ s :=
        ((Finset.card_le_card h1).trans_eq (Finset.card_powersetCard s Q_A)).trans
          (h2.trans (Nat.pow_le_pow_left hQA_le_N s))
      exact_mod_cast hcard_nat
    have hnn : 0 ≤ 3 * (N : ℝ) * (N : ℝ) ^ (-(9 : ℤ) * (s : ℤ)) :=
      mul_nonneg (mul_nonneg (by norm_num) hN_pos.le) (zpow_nonneg hN_pos.le _)
    have hrew : ∑ E ∈ (Q_A.powerset.erase ∅).filter (fun E => E.card = s),
            3 * (N : ℝ) * (N : ℝ) ^ (-(9 : ℤ) * (E.card : ℤ)) =
        (((Q_A.powerset.erase ∅).filter fun E => E.card = s).card : ℝ) *
            (3 * (N : ℝ) * (N : ℝ) ^ (-(9 : ℤ) * (s : ℤ))) := by
      rw [Finset.sum_congr rfl (fun E hE => by rw [(Finset.mem_filter.mp hE).2]),
        Finset.sum_const, nsmul_eq_mul]
    calc ∑ E ∈ (Q_A.powerset.erase ∅).filter (fun E => E.card = s),
            3 * (N : ℝ) * (N : ℝ) ^ (-(9 : ℤ) * (E.card : ℤ))
        = (((Q_A.powerset.erase ∅).filter fun E => E.card = s).card : ℝ) *
            (3 * (N : ℝ) * (N : ℝ) ^ (-(9 : ℤ) * (s : ℤ))) := hrew
      _ ≤ (N : ℝ) ^ s * (3 * (N : ℝ) * (N : ℝ) ^ (-(9 : ℤ) * (s : ℤ))) :=
            mul_le_mul_of_nonneg_right hcnt hnn
      _ = 3 * (N : ℝ) * (N : ℝ) ^ (-(8 : ℤ) * (s : ℤ)) := by
            rw [← zpow_natCast (N : ℝ) s]
            calc (N : ℝ) ^ (s : ℤ) * (3 * (N : ℝ) * (N : ℝ) ^ (-(9 : ℤ) * (s : ℤ)))
                = 3 * (N : ℝ) * ((N : ℝ) ^ (s : ℤ) * (N : ℝ) ^ (-(9 : ℤ) * (s : ℤ))) := by ring
              _ = 3 * (N : ℝ) * (N : ℝ) ^ (-(8 : ℤ) * (s : ℤ)) := by
                  rw [← zpow_add₀ hN_pos.ne', show (s : ℤ) + -(9 : ℤ) * (s : ℤ) = -(8 : ℤ) * (s : ℤ) by ring]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 Q_A.card) (g := Finset.card) (by
    intro E hE
    have ⟨hne, hsub⟩ := Finset.mem_erase.mp hE
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
      Finset.card_le_card (Finset.mem_powerset.mp hsub)⟩)]
  calc ∑ s ∈ Finset.Icc 1 Q_A.card,
          ∑ E ∈ (Q_A.powerset.erase ∅).filter (fun E => E.card = s),
            3 * (N : ℝ) * (N : ℝ) ^ (-(9 : ℤ) * (E.card : ℤ))
      ≤ ∑ s ∈ Finset.Icc 1 Q_A.card, 3 * (N : ℝ) * (N : ℝ) ^ (-(8 : ℤ) * (s : ℤ)) := sum_le_sum hstep_s
    _ = 3 * (N : ℝ) * ∑ s ∈ Finset.Icc 1 Q_A.card, ((N : ℝ) ^ (-(8 : ℤ))) ^ s := by
          rw [mul_sum]; apply sum_congr rfl; intro s _
          rw [← zpow_natCast ((N : ℝ) ^ (-(8 : ℤ))) s, ← zpow_mul]
    _ ≤ 3 * (N : ℝ) * (2 * (N : ℝ) ^ (-(8 : ℤ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          set r : ℝ := (N : ℝ) ^ (-(8 : ℤ))
          have hr0 : 0 ≤ r := by positivity
          have hr_half : r ≤ 1 / 2 := by
            simp only [r, zpow_neg]
            have : (2 : ℝ) ≤ (N : ℝ) ^ 8 := by
              calc (2 : ℝ) ≤ 2 ^ 8 := by norm_num
                _ ≤ (N : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hN) 8
            rw [one_div]
            exact (inv_le_inv₀ (pow_pos hN_pos 8) (by norm_num)).mpr this
          have hgeom : ∑ s ∈ Finset.Icc 1 Q_A.card, r ^ s ≤ r / (1 - r) := by
            rw [show Finset.Icc 1 Q_A.card = Finset.Ico 1 (Q_A.card + 1) by ext x; simp,
              Finset.sum_Ico_eq_sum_range]
            simp only [Nat.add_sub_cancel]
            rw [show ∑ k ∈ range Q_A.card, r ^ (1 + k) = r * ∑ k ∈ range Q_A.card, r ^ k by
              rw [mul_sum]; apply sum_congr rfl; intro k _; rw [pow_add, pow_one]]
            rw [geom_sum_eq (by linarith only [hr_half] : r ≠ 1)]
            rw [show (r ^ Q_A.card - 1) / (r - 1) = (1 - r ^ Q_A.card) / (1 - r) by
              rw [div_eq_div_iff (by linarith only [hr_half]) (by linarith only [hr_half])]; ring]
            rw [mul_div_assoc']
            exact div_le_div_of_nonneg_right (by nlinarith only [pow_nonneg hr0 Q_A.card, hr0]) (by linarith only [hr_half])
          exact hgeom.trans (by rw [div_le_iff₀ (by linarith only [hr_half])]; nlinarith only [hr_half, hr0])
    _ = 6 / (N : ℝ) ^ 7 := by
          rw [zpow_neg]; field_simp [hN_pos.ne']; ring

private lemma minor_decay {N : ℕ} {p : ℝ} {h : ℤ}
    (hN_pos : (0 : ℝ) < N)
    (hlog_pos : 0 < Real.log (N : ℝ))
    (hN : 100000000 ≤ N)
    (hll10 : (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp_prod : (1 / 145 : ℝ) ≤ p * (1 - p))
    (hM_le_n_all : ∀ n ∈ smoothSet N (SParam N) (BParam N), (N : ℝ) / 2048 ≤ (n : ℝ))
    (hK_lo : (N : ℝ) / (2 * (Real.log N) ^ 6) ≤ (KParam N : ℝ)) :
    ∏ n ∈ smoothSet N (SParam N) (BParam N), ‖(1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)‖ ≤
      (N : ℝ) ^ (-(10 : ℤ) * ((primesUpTo (SParam N) \ ((primesUpTo (SParam N)).filter fun q =>
          (((smoothSet N (SParam N) (BParam N)).filter fun n =>
            q ∣ n ∧ (KParam N : ℝ) / 2 ≤ |(centeredMod h n : ℝ)|).card : ℝ) <
          4000 * (BParam N : ℝ) * (Real.log (N : ℝ)) ^ 13)).card : ℤ)) := by
  set S := SParam N
  set K := KParam N
  set B := BParam N
  set Q_A := primesUpTo S
  set A := smoothSet N S B
  set M_r : ℝ := (N : ℝ) / 2048
  set t_par : ℝ := 4000 * (B : ℝ) * (Real.log (N : ℝ)) ^ 13
  have hK : (N : ℝ) / (2 * (Real.log N) ^ 6) ≤ (K : ℝ) := hK_lo
  have hB_pos : 0 < B := by
    have : (1000000 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ B := Nat.le_ceil _
    exact_mod_cast (by linarith only [this, hll10] : (0 : ℝ) < B)
  have hB_pos_r : (0 : ℝ) < B := by exact_mod_cast hB_pos
  have hM1000 : (1000 : ℝ) ≤ M_r := by
    have hNb : (100000000 : ℝ) ≤ N := by exact_mod_cast hN
    change (1000 : ℝ) ≤ (N : ℝ) / 2048
    linarith only [hNb]
  let badQ (h' : ℤ) (q : ℕ) : Finset ℕ :=
    A.filter fun n => q ∣ n ∧ (K : ℝ) / 2 ≤ |(centeredMod h' n : ℝ)|
  let D_h (h' : ℤ) : Finset ℕ := Q_A.filter fun q => ((badQ h' q).card : ℝ) < t_par
  let f (n : ℕ) : ℝ := ‖(1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)‖
  have hf_nn : ∀ n, 0 ≤ f n := fun n => norm_nonneg _
  have hf_le1 : ∀ n, f n ≤ 1 := fun n =>
    calc f n ≤ ‖(1 - p : ℂ)‖ + ‖(p : ℂ) * e ((h : ℝ) / n)‖ := norm_add_le _ _
      _ = (1 - p) + p := by rw [norm_mul, norm_e, mul_one,
            show (1 - p : ℂ) = ((1 - p : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hp0]
      _ = 1 := by ring
  have hpow_ge : (∏ n ∈ A, f n) ^ B ≤ ∏ q ∈ Q_A \ D_h h, ∏ n ∈ badQ h q, f n := by
    calc (∏ n ∈ A, f n) ^ B
        = ∏ n ∈ A, f n ^ B := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ n ∈ A, ∏ q ∈ Q_A, (if q ∣ n then f n else 1) := by
            apply real_prod_le_prod (fun n _ => pow_nonneg (hf_nn n) B)
            intro n hn
            have hcard_q : (Q_A.filter (fun q => q ∣ n)).card ≤ B := by
              have hsub : Q_A.filter (fun q => q ∣ n) ⊆ n.primeFactors := by
                intro q hq
                have ⟨hqA, hd⟩ := Finset.mem_filter.mp hq
                have hn_pos : n ≠ 0 := by have := hM_le_n_all n hn; intro h0; simp [h0] at this; linarith [show 0 < M_r by positivity]
                exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hqA).2, hd, hn_pos⟩
              exact (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hn).2.2.2
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            exact pow_le_pow_of_le_one (hf_nn n) (hf_le1 n) hcard_q
      _ = ∏ q ∈ Q_A, ∏ n ∈ A, (if q ∣ n then f n else 1) := Finset.prod_comm
      _ ≤ ∏ q ∈ Q_A \ D_h h, ∏ n ∈ A, (if q ∣ n then f n else 1) :=
            real_prod_le_prod_of_subset Finset.sdiff_subset
              (fun q _ => Finset.prod_nonneg fun n _ => by split_ifs <;> [exact hf_nn n; norm_num])
              (fun q _ _ => by
                have := real_prod_le_prod (s := A) (f := fun n => if q ∣ n then f n else 1) (g := fun _ => (1 : ℝ))
                  (fun n _ => by split_ifs <;> [exact hf_nn n; norm_num])
                  (fun n _ => by split_ifs <;> [exact hf_le1 n; norm_num])
                simpa using this)
      _ ≤ ∏ q ∈ Q_A \ D_h h, ∏ n ∈ badQ h q, f n := by
            apply real_prod_le_prod (fun _ _ => Finset.prod_nonneg fun n _ => by split_ifs <;> [exact hf_nn n; norm_num])
            intro q _
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
            exact real_prod_le_prod_of_subset
              (fun n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.1⟩)
              (fun n _ => hf_nn n)
              (fun n _ _ => hf_le1 n)
  have hper_q : ∀ q ∈ Q_A \ D_h h,
      ∏ n ∈ badQ h q, f n ≤ Real.exp (-10 * (B : ℝ) * Real.log (N : ℝ)) := by
    intro q hq
    have hqA := (Finset.mem_sdiff.mp hq).1
    have hnotD := (Finset.mem_sdiff.mp hq).2
    have ht_le : t_par ≤ ((badQ h q).card : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hnotD (Finset.mem_filter.mpr ⟨hqA, hlt⟩)
    have hper_n : ∀ n ∈ badQ h q, f n ≤ Real.exp (-(1 / 76 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2) := by
      intro n hn
      have ⟨hnA, _, hhn⟩ := Finset.mem_filter.mp hn
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hnA).1
      have hn_pos : 0 < n := by exact_mod_cast (by linarith [hM_le_n_all n hnA, show 0 < M_r by positivity] : (0 : ℝ) < n)
      have hspec := centeredMod_spec (h := h) hn_pos
      have hz_le : |(centeredMod h n : ℝ) / n| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by exact_mod_cast hn_pos : (0 : ℝ) < n)]
        exact (div_le_iff₀ (by exact_mod_cast hn_pos : (0 : ℝ) < n)).mpr (by linarith [hspec.2])
      have hz_ge : (K : ℝ) / (2 * N) ≤ |(centeredMod h n : ℝ) / n| := by
        rw [abs_div, abs_of_pos (by exact_mod_cast hn_pos : (0 : ℝ) < n)]
        have h1 : ((K : ℝ) / 2) / (N : ℝ) ≤ |(centeredMod h n : ℝ)| / (n : ℝ) :=
          div_le_div₀ (abs_nonneg _) hhn (show (0 : ℝ) < n by exact_mod_cast hn_pos)
            (show (n : ℝ) ≤ N by exact_mod_cast hnI.2)
        linarith only [h1, show (K : ℝ) / (2 * N) = ((K : ℝ) / 2) / (N : ℝ) by ring]
      have hsq : ((K : ℝ) / (N : ℝ)) ^ 2 / 4 ≤ ((centeredMod h n : ℝ) / n) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hz_ge 2
        rw [sq_abs] at this
        linarith only [this, show ((K : ℝ) / (2 * N)) ^ 2 = ((K : ℝ) / N) ^ 2 / 4 by ring]
      calc f n = ‖(1 - p : ℂ) + (p : ℂ) * e ((centeredMod h n : ℝ) / n)‖ := by
              simp only [f, e_eq_centeredMod h hn_pos]
        _ ≤ 1 - 8 * p * (1 - p) * ((centeredMod h n : ℝ) / n) ^ 2 := norm_bernoulli_e_le hp0 hp1 hz_le
        _ ≤ Real.exp (-8 * p * (1 - p) * ((centeredMod h n : ℝ) / n) ^ 2) := by
              linarith [Real.add_one_le_exp (-8 * p * (1 - p) * ((centeredMod h n : ℝ) / n) ^ 2)]
        _ ≤ Real.exp (-(1 / 76 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2) := by
              apply Real.exp_le_exp.mpr
              have : (1 / 19 : ℝ) ≤ 8 * p * (1 - p) := by linarith [hp_prod]
              nlinarith [this, hsq, sq_nonneg ((K : ℝ) / N)]
    have hK_ratio : (1 : ℝ) / (4 * (Real.log (N : ℝ)) ^ 12) ≤ ((K : ℝ) / (N : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) / (2 * (Real.log (N : ℝ)) ^ 6) ≤ (K : ℝ) / (N : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hN_pos]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log (N : ℝ)) ^ 6)).mp hK
        linarith
      have := pow_le_pow_left₀ (by positivity) h1 2
      rw [div_pow, one_pow, mul_pow, ← pow_mul] at this
      norm_num at this
      linarith only [this, show (1 : ℝ) / (4 * (Real.log (N : ℝ)) ^ 12) =
        (Real.log (N : ℝ) ^ 12)⁻¹ * (1 / 4) by ring]
    calc ∏ n ∈ badQ h q, f n
        ≤ ∏ _n ∈ badQ h q, Real.exp (-(1 / 76 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2) :=
            real_prod_le_prod (fun n _ => hf_nn n) hper_n
      _ = Real.exp (((badQ h q).card : ℝ) * (-(1 / 76 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2)) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp (-10 * (B : ℝ) * Real.log (N : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have h1 : (10 : ℝ) * (B : ℝ) * Real.log (N : ℝ) ≤
                t_par * ((1 / 76 : ℝ) * (1 / (4 * (Real.log (N : ℝ)) ^ 12))) := by
              have hpos12 : 0 < (Real.log (N : ℝ)) ^ 12 := pow_pos hlog_pos 12
              have heq : t_par * ((1 / 76 : ℝ) * (1 / (4 * (Real.log (N : ℝ)) ^ 12))) =
                  (4000 / 304 : ℝ) * (B : ℝ) * Real.log (N : ℝ) := by
                change 4000 * (B : ℝ) * (Real.log (N : ℝ)) ^ 13 *
                  ((1 / 76 : ℝ) * (1 / (4 * (Real.log (N : ℝ)) ^ 12))) =
                  (4000 / 304 : ℝ) * (B : ℝ) * Real.log (N : ℝ)
                rw [show (Real.log (N : ℝ)) ^ 13 = Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 12 by ring]
                field_simp [hpos12.ne']; ring
              rw [heq]
              have hBL : 0 ≤ (B : ℝ) * Real.log (N : ℝ) := mul_nonneg hB_pos_r.le hlog_pos.le
              linarith only [hBL]
            have h2 : (1 / 76 : ℝ) * (1 / (4 * (Real.log (N : ℝ)) ^ 12)) ≤
                (1 / 76 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hK_ratio (by norm_num)
            have h3 : t_par * ((1 / 76 : ℝ) * (1 / (4 * (Real.log (N : ℝ)) ^ 12))) ≤
                ((badQ h q).card : ℝ) * ((1 / 76 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2) :=
              mul_le_mul ht_le h2 (by positivity) (Nat.cast_nonneg _)
            have h4 : ((badQ h q).card : ℝ) * (-(1 / 76 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2) =
                -(((badQ h q).card : ℝ) * ((1 / 76 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ 2)) := by ring
            linarith only [h1, h3, h4]
  have hprod_bound : (∏ n ∈ A, f n) ^ B ≤
      ((N : ℝ) ^ (-(10 : ℤ) * ((Q_A \ D_h h).card : ℤ))) ^ B := by
    calc (∏ n ∈ A, f n) ^ B
        ≤ ∏ _q ∈ Q_A \ D_h h, Real.exp (-10 * (B : ℝ) * Real.log (N : ℝ)) :=
            hpow_ge.trans (real_prod_le_prod
              (fun _ _ => Finset.prod_nonneg fun n _ => hf_nn n) hper_q)
      _ = Real.exp (((Q_A \ D_h h).card : ℝ) * (-10 * (B : ℝ) * Real.log (N : ℝ))) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ = ((N : ℝ) ^ (-(10 : ℤ) * ((Q_A \ D_h h).card : ℤ))) ^ B := by
            rw [← Real.rpow_intCast (N : ℝ), Real.rpow_def_of_pos hN_pos, ← Real.exp_nat_mul]
            congr 1; push_cast; ring
  exact le_of_pow_le_pow_left₀ hB_pos.ne' (by positivity) hprod_bound

private lemma minor_arc_le {N s L₀ : ℕ} {p : ℝ}
    (hQ_pos : 0 < primorial (SParam N))
    (hN_pos : (0 : ℝ) < N)
    (hlog_ge : (1000 : ℝ) ≤ Real.log (N : ℝ))
    (hlog_pos : 0 < Real.log (N : ℝ))
    (hL0_le_log : (10 * (L₀ : ℝ)) ≤ Real.log (N : ℝ))
    (hN : 100000000 ≤ N)
    (hll10 : (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp_prod : (1 / 145 : ℝ) ≤ p * (1 - p))
    (hM_le_n_all : ∀ n ∈ smoothSet N (SParam N) (BParam N), (N : ℝ) / 2048 ≤ (n : ℝ))
    (hS : 2 ≤ SParam N ∧ SParam N ≤ N ∧
      (N : ℝ) / (2 * (Real.log N) ^ 26) ≤ (SParam N : ℝ) ∧
      (SParam N : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 26 ∧
      Real.sqrt (N : ℝ) ≤ (SParam N : ℝ))
    (hprimS : Real.exp ((3 / 5 : ℝ) * (SParam N : ℝ)) ≤ (primorial (SParam N) : ℝ))
    (hK : (N : ℝ) / (2 * (Real.log N) ^ 6) ≤ (KParam N : ℝ) ∧
      (KParam N : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 6 ∧
      (Real.log N) ^ 6 ≤ (SParam N : ℝ))
    (hex_mult : ∀ q t : ℕ,
      q.Prime → Squarefree (q * t) →
      (∀ u ∈ t.primeFactors, 100 < u) →
      2 * KParam N ≤ q * t → q * t ≤ N / 10000 →
      (∀ u ∈ (q * t).primeFactors, u ≤ SParam N) →
      (q * t).primeFactors.card ≤ 5 →
      ∃ n ∈ smoothSet N (SParam N) (BParam N), q * t ∣ n ∧ N / 2 < n)
    (hL : (Real.log (N : ℝ)) ^ 2 ≤ (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) ∧
      (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 2 ∧
      4 * (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) / Real.log (10 * (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ)) ≤
        (((Ioc ⌈(Real.log (N : ℝ)) ^ 2⌉₊ (10 * ⌈(Real.log (N : ℝ)) ^ 2⌉₊)).filter Nat.Prime).card : ℝ))
    (hPa : 40 * Real.log (N : ℝ) ≤
        4 * (Real.log (N : ℝ)) ^ 2 / Real.log (20 * (Real.log (N : ℝ)) ^ 2) ∧
      (Real.log (N : ℝ)) ^ 19 ≤ (KParam N : ℝ) ∧
      4000 * (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 6 / 10 ∧
      10000000000000000000000000 * (Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (N : ℝ)) ^ 13 ≤
        (Real.log (N : ℝ)) ^ 17 ∧
      (Real.log (N : ℝ)) ^ 17 ≤ (SParam N : ℝ) / 1000)
    (hSsm_2_1 : 6 / (N : ℝ) ^ 7 ≤ (1 / 4 : ℝ))
    (hprX : ∀ X : ℕ, (Real.log (N : ℝ)) ^ 10 ≤ (X : ℝ) →
      (3 / 5 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤ ((primesUpTo X).card : ℝ))
    (hL₀ : ∀ L : ℕ, L₀ ≤ L → ∀ t : ℕ, 0 < t → t.primeFactors.card ≤ 3 →
      ∃ y ∈ (Ioc L (10 * L)).filter Nat.Prime, y.Coprime t) :
    -(1 / 4 : ℝ) ≤
      ∑ h ∈ (freqRange (primorial (SParam N))).filter (fun h : ℤ => (N : ℝ) / 2048 / 2 < |(h : ℝ)|),
        (e (-((h * (s : ℤ) : ℝ) / primorial (SParam N))) *
          ∏ n ∈ smoothSet N (SParam N) (BParam N), ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))).re := by
  set S := SParam N
  set K := KParam N
  set B := BParam N
  set Q := primorial S
  set Q_A := primesUpTo S
  set A := smoothSet N S B
  set M_r : ℝ := (N : ℝ) / 2048
  set H2 : ℝ := M_r / 2
  set S_min : Finset ℤ := (freqRange Q).filter fun h : ℤ => H2 < |(h : ℝ)|
  have hQ_pos_r : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
  let term (h : ℤ) : ℝ :=
    (e (-((h * (s : ℤ) : ℝ) / Q)) * ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))).re
  have hterm_norm : ∀ h : ℤ, |term h| ≤ ∏ n ∈ A, ‖(1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)‖ := fun h =>
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_e, one_mul, norm_prod])
  have hSsm : True ∧ 6 / (N : ℝ) ^ 7 ≤ (1 / 4 : ℝ) := ⟨trivial, hSsm_2_1⟩
  have hM1000 : (1000 : ℝ) ≤ M_r := by
    have hNb : (100000000 : ℝ) ≤ N := by exact_mod_cast hN
    change (1000 : ℝ) ≤ (N : ℝ) / 2048
    linarith only [hNb]
  set t_par : ℝ := 4000 * (B : ℝ) * (Real.log (N : ℝ)) ^ 13
  set L : ℕ := ⌈(Real.log (N : ℝ)) ^ 2⌉₊
  set P_set : Finset ℕ := (Ioc L (10 * L)).filter Nat.Prime
  have hB_pos : 0 < B := by
    have : (1000000 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ B := Nat.le_ceil _
    exact_mod_cast (by linarith : (0 : ℝ) < B)
  have hB_pos_r : (0 : ℝ) < B := by exact_mod_cast hB_pos
  have hB_le : (B : ℝ) ≤ 2000000 * Real.log (Real.log (N : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (1000000 : ℝ) * Real.log (Real.log (N : ℝ)) by linarith only [hll10])
    change (B : ℝ) < 1000000 * Real.log (Real.log (N : ℝ)) + 1 at hlt
    linarith only [hlt, hll10]
  have hP_card_lb : 40 * Real.log (N : ℝ) ≤ (P_set.card : ℝ) := by
    have hlogL_pos : 0 < Real.log (10 * (L : ℝ)) := Real.log_pos (by nlinarith only [hL.1, hlog_ge])
    have hnum : 4 * (Real.log (N : ℝ)) ^ 2 ≤ 4 * (L : ℝ) := by linarith only [hL.1]
    have hden : Real.log (10 * (L : ℝ)) ≤ Real.log (20 * (Real.log (N : ℝ)) ^ 2) :=
      Real.log_le_log (by positivity) (by linarith only [hL.2.1])
    have h1 : 4 * (Real.log (N : ℝ)) ^ 2 / Real.log (20 * (Real.log (N : ℝ)) ^ 2) ≤
        4 * (L : ℝ) / Real.log (10 * (L : ℝ)) :=
      div_le_div₀ (by linarith only [hL.1, sq_nonneg (Real.log (N : ℝ))]) hnum hlogL_pos hden
    exact hPa.1.trans (h1.trans hL.2.2)
  have hP_card_ge100 : (100 : ℝ) ≤ (P_set.card : ℝ) := by linarith [hP_card_lb, hlog_ge]
  -- Define bad set and D_h
  let badQ (h : ℤ) (q : ℕ) : Finset ℕ :=
    A.filter fun n => q ∣ n ∧ (K : ℝ) / 2 ≤ |(centeredMod h n : ℝ)|
  let D_h (h : ℤ) : Finset ℕ := Q_A.filter fun q => ((badQ h q).card : ℝ) < t_par
  -- Step A: per-h decay
  have hdecay : ∀ h : ℤ,
      ∏ n ∈ A, ‖(1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)‖ ≤
        (N : ℝ) ^ (-(10 : ℤ) * ((Q_A \ D_h h).card : ℤ)) := fun h =>
    minor_decay (h := h) hN_pos hlog_pos hN hll10 hp0 hp1 hp_prod hM_le_n_all hK.1
  -- Step B: for each h ∈ S_min, exists x ∈ Ioo (-Q) Q with |(x - h)| < K/2 and (∏ q ∈ D_h h, q) ∣ x
  have hdiv_exists : ∀ h ∈ S_min,
      ∃ x ∈ Finset.Ioo (-(Q : ℤ)) (Q : ℤ),
        |(x - h : ℝ)| < (K : ℝ) / 2 ∧ ((∏ q ∈ D_h h, q : ℕ) : ℤ) ∣ x := by
    intro h hh
    have hhF := (Finset.mem_filter.mp hh).1
    have hh_min := (Finset.mem_filter.mp hh).2
    have h_abs_le := abs_le_of_mem_freqRange hhF
    -- Handle empty D_h h trivially
    by_cases hD_emp : (D_h h).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hD_emp
      refine ⟨h, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, ?_, by simp [hD_emp]⟩
      · exact_mod_cast (show -(Q : ℝ) < (h : ℝ) by linarith only [(abs_le.mp h_abs_le).1, hQ_pos_r])
      · exact_mod_cast (show (h : ℝ) < (Q : ℝ) by linarith only [(abs_le.mp h_abs_le).2, hQ_pos_r])
      · simp only [sub_self, abs_zero]
        have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hPa.2.1
        linarith only [hKpos]
    -- For every q ∈ D_h h, construct P_q ⊆ P_set and x_q with |(x_q - h)| < K/2, q ∣ x_q, and ∀ p ∈ P_q, p ∣ x_q
    have hfor_q : ∀ q ∈ D_h h, ∃ (x_q : ℤ) (P_q : Finset ℕ),
        |(x_q - h : ℝ)| < (K : ℝ) / 2 ∧ (q : ℤ) ∣ x_q ∧ P_q ⊆ P_set ∧
        (0.9 : ℝ) * (P_set.card : ℝ) ≤ (P_q.card : ℝ) ∧
        ∀ r ∈ P_q, (r : ℤ) ∣ x_q := fun q hq =>
      minor_for_q hN_pos hlog_ge hlog_pos hL0_le_log hN hll10 hM_le_n_all hS hK hex_mult hL hPa hprX hL₀
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
        (Finset.mem_filter.mp hq).2
    -- Pick common x using q₀ ∈ D_h h; show x_q = x_{q₀} for all q ∈ D_h h via product over P_q ∩ P_{q₀}
    obtain ⟨q₀, hq₀⟩ := hD_emp
    obtain ⟨x₀, P₀, hx₀_near, _, hP₀_sub, hP₀_card, hP₀_dvd⟩ := hfor_q q₀ hq₀
    have hx_all : ∀ q ∈ D_h h, (q : ℤ) ∣ x₀ := by
      intro q hq
      obtain ⟨xq, Pq, hxq_near, hq_dvd_xq, hPq_sub, hPq_card, hPq_dvd⟩ := hfor_q q hq
      have heq : xq = x₀ := by
        by_contra hne
        set Pint := Pq ∩ P₀
        have hPint_card : (0.8 : ℝ) * (P_set.card : ℝ) ≤ (Pint.card : ℝ) := by
          have h1 : (Pq ∪ P₀).card + Pint.card = Pq.card + P₀.card := Finset.card_union_add_card_inter Pq P₀
          have h2 : (Pq ∪ P₀).card ≤ P_set.card := Finset.card_le_card (Finset.union_subset hPq_sub hP₀_sub)
          have h3 : (Pq.card : ℝ) + (P₀.card : ℝ) ≤ (P_set.card : ℝ) + (Pint.card : ℝ) := by
            exact_mod_cast (show Pq.card + P₀.card ≤ P_set.card + Pint.card by omega)
          linarith only [h3, hPq_card, hP₀_card]
        have hprod_dvd : ((∏ p ∈ Pint, p : ℕ) : ℤ) ∣ xq - x₀ :=
          prod_primes_dvd_int (fun p hp => (Finset.mem_filter.mp (hPq_sub (Finset.mem_inter.mp hp).1)).2)
            (fun p hp => dvd_sub (hPq_dvd p (Finset.mem_inter.mp hp).1) (hP₀_dvd p (Finset.mem_inter.mp hp).2))
        have hprod_le : ((∏ p ∈ Pint, p : ℕ) : ℝ) ≤ |(xq - x₀ : ℝ)| := by
          have hne' : xq - x₀ ≠ 0 := sub_ne_zero.mpr hne
          have hle_z : ((∏ p ∈ Pint, p : ℕ) : ℤ) ≤ |xq - x₀| := by
            rcases le_or_gt 0 (xq - x₀) with h0 | h0
            · rw [abs_of_nonneg h0]
              exact Int.le_of_dvd (lt_of_le_of_ne h0 hne'.symm) hprod_dvd
            · rw [abs_of_neg h0]
              exact Int.le_of_dvd (neg_pos.mpr h0) (dvd_neg.mpr hprod_dvd)
          have hle_r : ((∏ p ∈ Pint, p : ℕ) : ℝ) ≤ ((|xq - x₀| : ℤ) : ℝ) := by exact_mod_cast hle_z
          rwa [Int.cast_abs, Int.cast_sub] at hle_r
        have hprod_gt : (N : ℝ) < ((∏ p ∈ Pint, p : ℕ) : ℝ) := by
          have hL_ge2 : (2 : ℝ) ≤ L := by nlinarith only [hL.1, hlog_ge]
          have h1 : (L : ℝ) ^ Pint.card ≤ ((∏ p ∈ Pint, p : ℕ) : ℝ) := by
            push_cast
            calc (L : ℝ) ^ Pint.card = ∏ _p ∈ Pint, (L : ℝ) := by simp
              _ ≤ ∏ p ∈ Pint, (p : ℝ) := real_prod_le_prod (fun _ _ => by positivity) fun p hp =>
                  by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hPq_sub (Finset.mem_inter.mp hp).1)).1).1.le
          have h2 : (N : ℝ) < (L : ℝ) ^ Pint.card := by
            rw [← Real.exp_log hN_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith only [hL_ge2])]
            apply Real.exp_lt_exp.mpr
            have hlogL : (1 / 2 : ℝ) ≤ Real.log (L : ℝ) := by
              have hlt := Real.log_le_log (by norm_num) hL_ge2
              linarith only [hlt, Real.log_two_gt_d9]
            have hcard_lb : 32 * Real.log (N : ℝ) ≤ (Pint.card : ℝ) := by linarith only [hPint_card, hP_card_lb]
            have hm := mul_le_mul hlogL hcard_lb (by linarith only [hlog_pos]) (by linarith only [hlogL])
            linarith only [hm, hlog_pos]
          exact h2.trans_le h1
        have hlt_K : |(xq - x₀ : ℝ)| < (K : ℝ) := by
          have htr := abs_sub (xq - h : ℝ) (x₀ - h : ℝ)
          rw [show (xq - h : ℝ) - (x₀ - h) = xq - x₀ by ring] at htr
          linarith only [htr, hxq_near, hx₀_near]
        have hK_le_N : (K : ℝ) ≤ N :=
          hK.2.1.trans (div_le_self hN_pos.le (one_le_pow₀ (by linarith only [hlog_ge] : (1 : ℝ) ≤ Real.log N)))
        linarith only [hprod_le, hprod_gt, hlt_K, hK_le_N]
      exact heq ▸ hq_dvd_xq
    have hx₀_dvd : ((∏ q ∈ D_h h, q : ℕ) : ℤ) ∣ x₀ :=
      prod_primes_dvd_int (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2) hx_all
    have hx₀_mem : x₀ ∈ Finset.Ioo (-(Q : ℤ)) (Q : ℤ) := by
      have hK_lt_Q : (K : ℝ) < (Q : ℝ) := by
        have : (K : ℝ) ≤ N := hK.2.1.trans (div_le_self hN_pos.le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log N)))
        have : (N : ℝ) < Q := by
          calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log hN_pos).symm
            _ < Real.exp ((3 / 5 : ℝ) * S) := Real.exp_lt_exp.mpr (by
                  have : (Real.log N) ^ 17 ≤ (S : ℝ) / 1000 := hPa.2.2.2.2
                  have : Real.log N ≤ (Real.log N) ^ 17 := le_self_pow₀ (by linarith) (by norm_num)
                  linarith)
            _ ≤ Q := hprimS
        linarith
      have hx_abs : |(x₀ : ℝ)| < (Q : ℝ) := by
        have := abs_add_le (x₀ - h : ℝ) (h : ℝ)
        rw [sub_add_cancel] at this; linarith [this, hx₀_near, h_abs_le, hK_lt_Q]
      rw [abs_lt] at hx_abs
      exact Finset.mem_Ioo.mpr ⟨by exact_mod_cast hx_abs.1, by exact_mod_cast hx_abs.2⟩
    exact ⟨x₀, hx₀_mem, hx₀_near, hx₀_dvd⟩
  -- Step C & D: count h with D_h h = D and sum over D ⊊ Q_A
  have hD_ne_QA : ∀ h ∈ S_min, D_h h ≠ Q_A := by
    intro h hh heq
    obtain ⟨x, hxI, hnear, hdvd⟩ := hdiv_exists h hh
    rw [heq, ← primorial_eq_prod_primesUpTo] at hdvd
    have hx0 : x = 0 := by
      obtain ⟨k, hk⟩ := hdvd
      have ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hxI
      have hk0 : k = 0 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hQ0 : (0 : ℤ) < Q := by exact_mod_cast hQ_pos
          have hle : (Q : ℤ) * k ≤ -(Q : ℤ) := by nlinarith only [hlt, hQ0]
          linarith only [hlo, hle, hk]
        · have hQ0 : (0 : ℤ) < Q := by exact_mod_cast hQ_pos
          have hge : (Q : ℤ) ≤ (Q : ℤ) * k := by nlinarith only [hgt, hQ0]
          linarith only [hhi, hge, hk]
      simp [hk, hk0]
    subst hx0
    have hh_min := (Finset.mem_filter.mp hh).2
    have hK_le_M : (K : ℝ) ≤ M_r := by
      have hK_hi := hK.2.1
      have : (2048 : ℝ) ≤ (Real.log (N : ℝ)) ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) hlog_ge 6; norm_num at this; linarith
      simp only [M_r]
      calc (K : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 6 := hK_hi
        _ ≤ (N : ℝ) / 2048 := div_le_div_of_nonneg_left hN_pos.le (by norm_num) this
    simp only [Int.cast_zero, zero_sub, abs_neg] at hnear
    change M_r / 2 < |(h : ℝ)| at hh_min
    linarith only [hnear, hh_min, hK_le_M]
  have hsum_min_abs : ∑ h ∈ S_min, |term h| ≤ 6 / (N : ℝ) ^ 7 := by
    have hstep_D : ∀ E ∈ Q_A.powerset.erase ∅,
        ∑ h ∈ S_min.filter (fun h => Q_A \ D_h h = E), |term h| ≤
          3 * (N : ℝ) * (N : ℝ) ^ (-(9 : ℤ) * (E.card : ℤ)) := by
      intro E hE
      set D := Q_A \ E
      have hE_sub : E ⊆ Q_A := Finset.mem_powerset.mp (Finset.mem_erase.mp hE).2
      have hDE : Q_A \ D = E := Finset.sdiff_sdiff_eq_self hE_sub
      have hcnt : ((S_min.filter fun h => Q_A \ D_h h = E).card : ℝ) ≤
          3 * (N : ℝ) ^ (1 + E.card) := by
        set dD : ℕ := ∏ q ∈ D, q
        set XD := (Finset.Ioo (-(Q : ℤ)) (Q : ℤ)).filter fun x : ℤ => (dD : ℤ) ∣ x
        have hcov : S_min.filter (fun h => Q_A \ D_h h = E) ⊆
            XD.biUnion fun x => (Finset.Icc (x - (K : ℤ)) (x + (K : ℤ))).filter fun h : ℤ =>
              |(x - h : ℝ)| < (K : ℝ) / 2 := by
          intro h hh
          have ⟨hhm, hEq⟩ := Finset.mem_filter.mp hh
          have hD_eq : D_h h = D := by
            have : D_h h = Q_A \ (Q_A \ D_h h) := (Finset.sdiff_sdiff_eq_self (filter_subset _ _)).symm
            rw [this, hEq]
          obtain ⟨x, hxI, hnear, hdvd⟩ := hdiv_exists h hhm
          rw [hD_eq] at hdvd
          refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hxI, hdvd⟩,
            Finset.mem_filter.mpr ⟨?_, hnear⟩⟩
          rw [abs_lt] at hnear
          have : (x - h : ℤ) ≤ K := by exact_mod_cast (by linarith : (x - h : ℝ) ≤ K)
          have : -((K : ℤ)) ≤ x - h := by exact_mod_cast (by linarith : -((K : ℝ)) ≤ (x - h : ℝ))
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hdD_pos : 0 < dD := Finset.prod_pos fun q hq => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2.pos
        have hQ_eq : Q = dD * ∏ q ∈ E, q := by
          change primorial S = (∏ q ∈ D, q) * ∏ q ∈ E, q
          rw [primorial_eq_prod_primesUpTo, ← hDE]
          change ∏ q ∈ Q_A, q = (∏ q ∈ D, q) * ∏ q ∈ Q_A \ D, q
          have hun : D ∪ (Q_A \ D) = Q_A := Finset.union_sdiff_of_subset Finset.sdiff_subset
          conv_lhs => rw [← hun]
          exact Finset.prod_union Finset.disjoint_sdiff
        have hXD_le : (XD.card : ℝ) ≤ 3 * (N : ℝ) ^ E.card := by
          have h1 := card_int_dvd_le Q dD hdD_pos
          have h2 : (Q : ℝ) / dD = (∏ q ∈ E, q : ℕ) := by
            rw [hQ_eq]; push_cast; field_simp [show (dD : ℝ) ≠ 0 by exact_mod_cast hdD_pos.ne']
          have h3 : ((∏ q ∈ E, q : ℕ) : ℝ) ≤ (N : ℝ) ^ E.card := by
            push_cast
            calc ∏ q ∈ E, (q : ℝ) ≤ ∏ _q ∈ E, (N : ℝ) := real_prod_le_prod (fun _ _ => by positivity) fun q hq =>
                  by exact_mod_cast ((Finset.mem_Icc.mp (Finset.mem_filter.mp (hE_sub hq)).1).2.trans hS.2.1)
              _ = (N : ℝ) ^ E.card := by simp
          have h4 : (1 : ℝ) ≤ (N : ℝ) ^ E.card := one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))
          change (XD.card : ℝ) ≤ 2 * (Q : ℝ) / (dD : ℝ) + 1 at h1
          linarith only [h1, h2, h3, h4, show 2 * (Q : ℝ) / (dD : ℝ) = 2 * ((Q : ℝ) / (dD : ℝ)) by ring]
        have hbiU : ((S_min.filter fun h => Q_A \ D_h h = E).card : ℝ) ≤ (XD.card : ℝ) * ((K : ℝ) + 1) := by
          have hc1 : (S_min.filter fun h => Q_A \ D_h h = E).card ≤
              ∑ x ∈ XD, ((Finset.Icc (x - (K : ℤ)) (x + (K : ℤ))).filter fun h : ℤ =>
                |(x - h : ℝ)| < (K : ℝ) / 2).card := (card_le_card hcov).trans card_biUnion_le
          have hc2 : ∑ x ∈ XD, ((Finset.Icc (x - (K : ℤ)) (x + (K : ℤ))).filter fun h : ℤ =>
                |(x - h : ℝ)| < (K : ℝ) / 2).card ≤ ∑ _x ∈ XD, (K + 1) :=
            sum_le_sum fun x _ => card_int_near_le x K
          have hc3 : (S_min.filter fun h => Q_A \ D_h h = E).card ≤ XD.card * (K + 1) :=
            (hc1.trans hc2).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
          exact_mod_cast hc3
        have hK1_le_N : (K : ℝ) + 1 ≤ N := by
          have h1 : (K : ℝ) ≤ (N : ℝ) / 2 := hK.2.1.trans (div_le_div_of_nonneg_left hN_pos.le (by norm_num) (by
            have := pow_le_pow_left₀ (by norm_num) hlog_ge 6; norm_num at this; linarith))
          linarith [show (2 : ℝ) ≤ N by exact_mod_cast (show 2 ≤ N by omega)]
        calc ((S_min.filter fun h => Q_A \ D_h h = E).card : ℝ)
            ≤ (XD.card : ℝ) * ((K : ℝ) + 1) := hbiU
          _ ≤ (3 * (N : ℝ) ^ E.card) * (N : ℝ) :=
              mul_le_mul hXD_le hK1_le_N (by positivity) (by positivity)
          _ = 3 * (N : ℝ) ^ (1 + E.card) := by rw [pow_add, pow_one]; ring
      calc ∑ h ∈ S_min.filter (fun h => Q_A \ D_h h = E), |term h|
          ≤ ∑ _h ∈ S_min.filter (fun h => Q_A \ D_h h = E), (N : ℝ) ^ (-(10 : ℤ) * (E.card : ℤ)) :=
              sum_le_sum fun h hh => by
                have := (hterm_norm h).trans (hdecay h)
                rwa [(Finset.mem_filter.mp hh).2] at this
        _ = ((S_min.filter fun h => Q_A \ D_h h = E).card : ℝ) * (N : ℝ) ^ (-(10 : ℤ) * (E.card : ℤ)) := by simp
        _ ≤ (3 * (N : ℝ) ^ (1 + E.card)) * (N : ℝ) ^ (-(10 : ℤ) * (E.card : ℤ)) := by gcongr
        _ = 3 * (N : ℝ) * (N : ℝ) ^ (-(9 : ℤ) * (E.card : ℤ)) := by
              rw [← zpow_natCast (N : ℝ) (1 + E.card), mul_assoc, ← zpow_add₀ hN_pos.ne']
              rw [show ((1 + E.card : ℕ) : ℤ) + -(10 : ℤ) * (E.card : ℤ) = 1 + -(9 : ℤ) * (E.card : ℤ) by push_cast; ring,
                zpow_add₀ hN_pos.ne', zpow_one]; ring
    -- Partition S_min by E = Q_A \ D_h h and bound ∑_{E ≠ ∅} 3 * N * N^(-9 |E|) ≤ 6 / N^7
    have hpart_E : ∑ h ∈ S_min, |term h| =
        ∑ E ∈ Q_A.powerset.erase ∅, ∑ h ∈ S_min.filter (fun h => Q_A \ D_h h = E), |term h| := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S_min) (t := Q_A.powerset.erase ∅) (g := fun h => Q_A \ D_h h)]
      intro h hh
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr Finset.sdiff_subset⟩
      intro hemp
      exact hD_ne_QA h hh (Finset.Subset.antisymm (filter_subset _ _) (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    rw [hpart_E]
    have hQA_le_N : Q_A.card ≤ N := by
      have hc1 : Q_A.card ≤ (Finset.Icc 1 S).card := by
        change ((Finset.Icc 1 S).filter Nat.Prime).card ≤ (Finset.Icc 1 S).card
        exact Finset.card_filter_le _ _
      have hc2 : (Finset.Icc 1 S).card = S := by rw [Nat.card_Icc]; omega
      exact (hc1.trans_eq hc2).trans hS.2.1
    have hby_s : ∑ E ∈ Q_A.powerset.erase ∅, 3 * (N : ℝ) * (N : ℝ) ^ (-(9 : ℤ) * (E.card : ℤ)) ≤
        6 / (N : ℝ) ^ 7 := minor_sum_tail (by omega) hN_pos hQA_le_N
    exact (sum_le_sum hstep_D).trans hby_s
  have habs_min : |∑ h ∈ S_min, term h| ≤ 1 / 4 :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun h _ => le_refl _).trans (hsum_min_abs.trans hSsm.2))
  linarith [(abs_le.mp habs_min).1]

/-- **Main Smooth-Unit-Fraction Theorem**: for all sufficiently large `N`,
`S = SParam N`, `Q = primorial S`, and any `s ∈ [Q/20, Q]`, there exists
`B ⊆ [N/1024, N]` with `∑_{n ∈ B} 1/n = s/Q`. -/
theorem eventually_exists_unit_frac_smooth :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℕ,
      (primorial (SParam N) : ℝ) / 20 ≤ (s : ℝ) →
      (s : ℝ) ≤ (primorial (SParam N) : ℝ) →
      ∃ B ⊆ Icc (N / 1024) N, ∑ n ∈ B, (1 : ℚ) / n = (s : ℚ) / primorial (SParam N) := by
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_top : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hL_ge : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ 2 ≤ (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) ∧
      (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 2 ∧
      4 * (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) / Real.log (10 * (⌈(Real.log (N : ℝ)) ^ 2⌉₊ : ℝ)) ≤
        (((Ioc ⌈(Real.log (N : ℝ)) ^ 2⌉₊ (10 * ⌈(Real.log (N : ℝ)) ^ 2⌉₊)).filter Nat.Prime).card : ℝ) := by
    have hL_top : Tendsto (fun N : ℕ => ⌈(Real.log (N : ℝ)) ^ 2⌉₊) atTop atTop :=
      tendsto_atTop_atTop.mpr fun m => by
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
          (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog_top).eventually (eventually_ge_atTop (m : ℝ)))
        exact ⟨N₀, fun N hN => Nat.le_ceil _ |>.trans' (hN₀ N hN) |> fun h => by exact_mod_cast h⟩
    filter_upwards [hlog_top.eventually (eventually_ge_atTop (2 : ℝ)),
      hL_top.eventually eventually_card_primes_Ioc10_ge] with N hlog2 hcard
    refine ⟨Nat.le_ceil _, ?_, hcard⟩
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ (Real.log (N : ℝ)) ^ 2 by positivity), hlog2]
  have hP_asymp : ∀ᶠ N : ℕ in atTop,
      40 * Real.log (N : ℝ) ≤
        4 * (Real.log (N : ℝ)) ^ 2 / Real.log (20 * (Real.log (N : ℝ)) ^ 2) ∧
      (Real.log (N : ℝ)) ^ 19 ≤ (KParam N : ℝ) ∧
      4000 * (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 6 / 10 ∧
      10000000000000000000000000 * (Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (N : ℝ)) ^ 13 ≤
        (Real.log (N : ℝ)) ^ 17 ∧
      (Real.log (N : ℝ)) ^ 17 ≤ (SParam N : ℝ) / 1000 := by
    have h1 : Tendsto (fun x : ℝ => Real.log (20 * x ^ 2) / x) atTop (nhds 0) := by
      have ha : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
      have hb : Tendsto (fun x : ℝ => Real.log 20 / x) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsum : Tendsto (fun x : ℝ => Real.log 20 / x + 2 * (Real.log x / x)) atTop (nhds 0) := by
        simpa using hb.add (ha.const_mul 2)
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    have h2 : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x ^ 4) atTop (nhds 0) :=
      (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (show (0 : ℝ) < 4 by norm_num)).tendsto_div_nhds_zero.congr
        fun x => by simp
    have h3 : Tendsto (fun x : ℝ => x ^ 43 / Real.exp (x / 2)) atTop (nhds 0) := by
      have h0 : Tendsto (fun y : ℝ => y ^ 43 / Real.exp y) atTop (nhds 0) :=
        (isLittleO_pow_exp_atTop (n := 43)).tendsto_div_nhds_zero
      have hcomp := h0.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      have hmul : Tendsto (fun x : ℝ => (2 : ℝ) ^ 43 * ((x / 2) ^ 43 / Real.exp (x / 2))) atTop (nhds 0) := by
        simpa using hcomp.const_mul ((2 : ℝ) ^ 43)
      refine hmul.congr fun x => by simp [div_pow]; ring
    filter_upwards [hlog_top.eventually (eventually_ge_atTop (1000 : ℝ)),
      (h1.comp hlog_top).eventually (gt_mem_nhds (show (0 : ℝ) < 0.05 by norm_num)),
      (h2.comp hlog_top).eventually (gt_mem_nhds (show (0 : ℝ) < 1e-26 by norm_num)),
      (h3.comp hlog_top).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2000 by norm_num)),
      eventually_KParam_ge, eventually_SParam_ge, eventually_ge_atTop (1 : ℕ)] with
      N hlog h1' h2' h3' hK hS hN1
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog]
    have hlog20 : 0 < Real.log (20 * (Real.log (N : ℝ)) ^ 2) := Real.log_pos (by nlinarith [hlog])
    have hN_eq : Real.exp (Real.log (N : ℝ)) = (N : ℝ) :=
      Real.exp_log (by exact_mod_cast hN1)
    have hN_lb : 2000 * (Real.log (N : ℝ)) ^ 43 ≤ (N : ℝ) := by
      have h3'' : (Real.log (N : ℝ)) ^ 43 / Real.exp (Real.log (N : ℝ) / 2) < 1 / 2000 := h3'
      have hmul := (div_lt_iff₀ (Real.exp_pos (Real.log (N : ℝ) / 2))).mp h3''
      have hexp_le : Real.exp (Real.log (N : ℝ) / 2) ≤ (N : ℝ) := by
        conv_rhs => rw [← hN_eq]
        exact Real.exp_le_exp.mpr (by linarith only [hlog_pos])
      linarith only [hmul, hexp_le]
    have hp1 : 40 * Real.log (N : ℝ) ≤
        4 * (Real.log (N : ℝ)) ^ 2 / Real.log (20 * (Real.log (N : ℝ)) ^ 2) := by
      rw [le_div_iff₀ hlog20]
      have h1'' := (div_lt_iff₀ hlog_pos).mp h1'
      nlinarith [h1'', hlog_pos]
    have hp2 : (Real.log (N : ℝ)) ^ 19 ≤ (KParam N : ℝ) := by
      have hdiv : (Real.log (N : ℝ)) ^ 19 ≤ (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 6) := by
        rw [le_div_iff₀ (by positivity)]
        have : (Real.log (N : ℝ)) ^ 25 ≤ (Real.log (N : ℝ)) ^ 43 :=
          pow_le_pow_right₀ (by linarith only [hlog]) (by norm_num)
        nlinarith [hN_lb, this]
      exact hdiv.trans hK.1
    have hp3 : 4000 * (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 6 / 10 := by
      have : (1000 : ℝ) ^ 4 ≤ (Real.log (N : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hlog 4
      nlinarith [this, pow_nonneg hlog_pos.le 2]
    have hp4 : 10000000000000000000000000 * (Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (N : ℝ)) ^ 13 ≤
        (Real.log (N : ℝ)) ^ 17 := by
      have h2'' := (div_lt_iff₀ (by positivity : (0 : ℝ) < (Real.log (N : ℝ)) ^ 4)).mp h2'
      have hll3 : 10000000000000000000000000 * (Real.log (Real.log (N : ℝ))) ^ 3 ≤ (Real.log (N : ℝ)) ^ 4 := by
        have hc : (10000000000000000000000000 : ℝ) * (1e-26 : ℝ) ≤ 1 := by norm_num
        have hm := mul_le_mul_of_nonneg_left h2''.le (by norm_num : (0 : ℝ) ≤ 10000000000000000000000000)
        nlinarith [hm, hc, pow_nonneg hlog_pos.le 4]
      calc 10000000000000000000000000 * (Real.log (Real.log (N : ℝ))) ^ 3 * (Real.log (N : ℝ)) ^ 13
          ≤ (Real.log (N : ℝ)) ^ 4 * (Real.log (N : ℝ)) ^ 13 :=
            mul_le_mul_of_nonneg_right hll3 (pow_nonneg hlog_pos.le 13)
        _ = (Real.log (N : ℝ)) ^ 17 := by ring
    have hp5 : (Real.log (N : ℝ)) ^ 17 ≤ (SParam N : ℝ) / 1000 := by
      rw [le_div_iff₀ (by norm_num)]
      have hdiv : 1000 * (Real.log (N : ℝ)) ^ 17 ≤ (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 26) := by
        rw [le_div_iff₀ (by positivity)]
        calc 1000 * (Real.log (N : ℝ)) ^ 17 * (2 * (Real.log (N : ℝ)) ^ 26)
            = 2000 * (Real.log (N : ℝ)) ^ 43 := by ring
          _ ≤ (N : ℝ) := hN_lb
      have h1000 := hdiv.trans hS.2.2.1
      have : (Real.log (N : ℝ)) ^ 17 * 1000 = 1000 * (Real.log (N : ℝ)) ^ 17 := by ring
      linarith only [h1000, this]
    exact ⟨hp1, hp2, hp3, hp4, hp5⟩
  have hmajor_tail_ev : ∀ᶠ N : ℕ in atTop,
      ((N : ℝ) / 2048) * Real.exp (-(1 / 38 : ℝ) * (((N : ℝ) / 2048) ^ (3 / 5 : ℝ)) ^ 2 / (N : ℝ)) ≤
        (1 : ℝ) / 24 := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) * Real.exp (-(1 / 500000 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ)))
        atTop (nhds 0) := by
      have hpow : Tendsto (fun y : ℝ => y ^ 5 / Real.exp ((1 / 500000 : ℝ) * y)) atTop (nhds 0) := by
        have h0 : Tendsto (fun z : ℝ => z ^ 5 / Real.exp z) atTop (nhds 0) :=
          (isLittleO_pow_exp_atTop (n := 5)).tendsto_div_nhds_zero
        have hcomp := h0.comp (tendsto_id.const_mul_atTop (show (0 : ℝ) < 1 / 500000 by norm_num))
        have hmul : Tendsto (fun y : ℝ => (500000 : ℝ) ^ 5 * (((1 / 500000 : ℝ) * y) ^ 5 /
            Real.exp ((1 / 500000 : ℝ) * y))) atTop (nhds 0) := by
          simpa using hcomp.const_mul ((500000 : ℝ) ^ 5)
        refine hmul.congr fun y => by field_simp
      refine (hpow.comp ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).comp
        tendsto_natCast_atTop_atTop)).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N _
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      dsimp only [Function.comp]
      rw [show -(1 / 500000 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) = -((1 / 500000 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ)) by ring,
        Real.exp_neg, ← div_eq_mul_inv, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 5 : ℝ)) 5,
        ← Real.rpow_mul hN0]; norm_num
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 24 by norm_num))] with N hN hlt
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hexp_eq : (((N : ℝ) / 2048) ^ (3 / 5 : ℝ)) ^ 2 / (N : ℝ) =
        (2048 : ℝ) ^ (-(6 / 5 : ℝ)) * (N : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : 0 ≤ (N : ℝ) / 2048)]; norm_num
      rw [Real.div_rpow hN_pos.le (by norm_num), div_div,
        show (N : ℝ) ^ (6 / 5 : ℝ) / ((2048 : ℝ) ^ (6 / 5 : ℝ) * (N : ℝ)) =
          ((2048 : ℝ) ^ (6 / 5 : ℝ))⁻¹ * ((N : ℝ) ^ (6 / 5 : ℝ) / (N : ℝ)) by ring,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2048), ← Real.rpow_sub_one hN_pos.ne']; norm_num
    have hcoeff : (1 / 500000 : ℝ) ≤ (1 / 38 : ℝ) * (2048 : ℝ) ^ (-(6 / 5 : ℝ)) := by
      have : (2048 : ℝ) ^ (6 / 5 : ℝ) ≤ (12000 : ℝ) := by
        rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, ← Real.rpow_natCast 2 11,
          ← Real.rpow_mul (by norm_num)]
        have : (2 : ℝ) ^ ((11 : ℝ) * (6 / 5)) ≤ (2 : ℝ) ^ (13.5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h135 : (2 : ℝ) ^ (13.5 : ℝ) ≤ 12000 := by
          rw [show (13.5 : ℝ) = 13 + 0.5 by norm_num, Real.rpow_add (by norm_num),
            show (0.5 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
          have hsq : Real.sqrt 2 ≤ 1.42 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          norm_num at *; linarith only [hsq]
        linarith only [this, h135]
      rw [Real.rpow_neg (by norm_num)]
      have hinv : (1 / 12000 : ℝ) ≤ ((2048 : ℝ) ^ (6 / 5 : ℝ))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by positivity) this
      linarith only [hinv]
    have hle : (1 / 500000 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) ≤
        (1 / 38 : ℝ) * (((N : ℝ) / 2048) ^ (3 / 5 : ℝ)) ^ 2 / (N : ℝ) := by
      rw [mul_div_assoc, hexp_eq]
      nlinarith [hcoeff, Real.rpow_nonneg hN_pos.le (1 / 5 : ℝ)]
    have h1' : Real.exp (-(1 / 38 : ℝ) * (((N : ℝ) / 2048) ^ (3 / 5 : ℝ)) ^ 2 / (N : ℝ)) ≤
        Real.exp (-(1 / 500000 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hneg : -((1 / 38 : ℝ) * (((N : ℝ) / 2048) ^ (3 / 5 : ℝ)) ^ 2 / (N : ℝ)) =
          -(1 / 38 : ℝ) * (((N : ℝ) / 2048) ^ (3 / 5 : ℝ)) ^ 2 / (N : ℝ) := by ring
      have hneg2 : -((1 / 500000 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ)) =
          -(1 / 500000 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) := by ring
      linarith only [hle, hneg, hneg2]
    nlinarith [h1', hlt, hN_pos]
  have hS_small_ev : ∀ᶠ N : ℕ in atTop,
      Real.log 4 * (SParam N : ℝ) ≤ (N : ℝ) / 50000000 ∧
      6 / (N : ℝ) ^ 7 ≤ (1 / 4 : ℝ) ∧
      10000 * (N : ℝ) * ((N : ℝ) / 2048) ^ (-(6 / 5 : ℝ)) ≤ 1 / 6 ∧
      2 * Real.exp (-(N : ℝ) / 16777216) * Real.exp (Real.log 4 * (SParam N : ℝ)) < 1 / 4 := by
    have h1 : Tendsto (fun N : ℕ => Real.log 4 / (Real.log (N : ℝ)) ^ 26) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 26 ≠ 0)).comp hlog_top)
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) * ((N : ℝ) / 2048) ^ (-(6 / 5 : ℝ))) atTop (nhds 0) := by
      have h0 : Tendsto (fun N : ℕ => (2048 : ℝ) ^ (6 / 5 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) atTop (nhds 0) := by
        simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).comp
          tendsto_natCast_atTop_atTop).const_mul ((2048 : ℝ) ^ (6 / 5 : ℝ))
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      rw [Real.div_rpow hN_pos.le (by norm_num),
        Real.rpow_neg hN_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2048),
        div_inv_eq_mul]
      calc (2048 : ℝ) ^ (6 / 5 : ℝ) * ((N : ℝ) ^ (1 / 5 : ℝ))⁻¹
          = (2048 : ℝ) ^ (6 / 5 : ℝ) * ((N : ℝ) * ((N : ℝ) ^ (6 / 5 : ℝ))⁻¹) := by
              congr 1
              rw [← Real.rpow_neg hN_pos.le, ← Real.rpow_neg hN_pos.le]
              conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
              rw [← Real.rpow_add hN_pos]; norm_num
        _ = (N : ℝ) * (((N : ℝ) ^ (6 / 5 : ℝ))⁻¹ * (2048 : ℝ) ^ (6 / 5 : ℝ)) := by ring
        _ = (N : ℝ) * ((N : ℝ) ^ (-(6 / 5 : ℝ)) * (2048 : ℝ) ^ (6 / 5 : ℝ)) := by
              rw [Real.rpow_neg hN_pos.le]
    filter_upwards [eventually_SParam_ge, eventually_ge_atTop (100000000 : ℕ),
      h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 50000000 by norm_num)),
      h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 60000 by norm_num))] with N hS hN h1' h2'
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogS : Real.log 4 * (SParam N : ℝ) ≤ (N : ℝ) / 50000000 := by
      calc Real.log 4 * (SParam N : ℝ)
          ≤ Real.log 4 * ((N : ℝ) / (Real.log N) ^ 26) :=
              mul_le_mul_of_nonneg_left hS.2.2.2.1 (Real.log_nonneg (by norm_num))
        _ = (Real.log 4 / (Real.log N) ^ 26) * N := by ring
        _ ≤ (N : ℝ) / 50000000 := by nlinarith [h1', hN_pos]
    have h7 : 6 / (N : ℝ) ^ 7 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ^ 7 ≤ (N : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (show 2 ≤ N by omega)) 7
      norm_num at this; linarith only [this]
    have hcher : 2 * Real.exp (-(N : ℝ) / 16777216) * Real.exp (Real.log 4 * (SParam N : ℝ)) < 1 / 4 := by
      rw [mul_assoc, ← Real.exp_add]
      have hN_big : (100000000 : ℝ) ≤ N := by exact_mod_cast hN
      have hlt3 : -(N : ℝ) / 16777216 + Real.log 4 * (SParam N : ℝ) ≤ -3 := by linarith only [hlogS, hN_big]
      calc 2 * Real.exp (-(N : ℝ) / 16777216 + Real.log 4 * (SParam N : ℝ))
          ≤ 2 * Real.exp (-3) := by gcongr
        _ < 1 / 4 := by
            rw [Real.exp_neg]
            have h8 : (8 : ℝ) < Real.exp 3 := by
              have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              calc (8 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
                _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
                _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
            have hinv : (Real.exp 3)⁻¹ < 1 / 8 := by
              rw [one_div]; exact inv_strictAnti₀ (by norm_num) h8
            linarith
    exact ⟨hlogS, h7, by linarith, hcher⟩
  have hprimes_X_ev : ∀ᶠ N : ℕ in atTop, ∀ X : ℕ,
      (Real.log (N : ℝ)) ^ 10 ≤ (X : ℝ) →
      (3 / 5 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤ ((primesUpTo X).card : ℝ) := by
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp eventually_card_primesUpTo_ge
    filter_upwards [hlog_top.eventually (eventually_ge_atTop (max (X₀ : ℝ) 2))] with N hN X hX
    have hge : X₀ ≤ X := by
      have : (X₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ 10 :=
        (le_max_left _ _).trans (hN.trans (le_self_pow₀ (by linarith [le_max_right (X₀ : ℝ) 2]) (by norm_num)))
      exact_mod_cast (this.trans hX)
    exact hX₀ X hge
  have hex_prime_cop_Ioc10 : ∀ᶠ L : ℕ in atTop, ∀ t : ℕ, 0 < t → t.primeFactors.card ≤ 3 →
      ∃ y ∈ (Ioc L (10 * L)).filter Nat.Prime, y.Coprime t := by
    filter_upwards [eventually_card_primes_Ioc10_ge, eventually_ge_atTop (100 : ℕ)] with L hL hL100 t ht hcard
    have hL_r : (100 : ℝ) ≤ L := by exact_mod_cast hL100
    have hgt3 : (3 : ℝ) < 4 * (L : ℝ) / Real.log (10 * (L : ℝ)) := by
      rw [lt_div_iff₀ (Real.log_pos (by linarith))]
      have hlog : Real.log (10 * (L : ℝ)) ≤ 10 + (L : ℝ) / 100 := by
        have hsub1 := Real.log_le_sub_one_of_pos (show 0 < (10 * (L : ℝ)) / 100 by positivity)
        rw [Real.log_div (by positivity) (by norm_num)] at hsub1
        have h100 : Real.log (100 : ℝ) ≤ 6 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          calc (100 : ℝ) ≤ (2.7 : ℝ) ^ 6 := by norm_num
            _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he 6
            _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
        have hsimp : 10 * (L : ℝ) / 100 = (L : ℝ) / 10 := by ring
        have : Real.log (10 * (L : ℝ)) ≤ 5 + (L : ℝ) / 10 := by linarith only [hsub1, h100, hsimp]
        -- Even tighter: log(10 L) = log(1000) + log(L / 100) ≤ 7 + L/100 - 1 = 6 + L/100!
        have hsub2 := Real.log_le_sub_one_of_pos (show 0 < (10 * (L : ℝ)) / 1000 by positivity)
        rw [Real.log_div (by positivity) (by norm_num)] at hsub2
        have h1000 : Real.log (1000 : ℝ) ≤ 7 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          calc (1000 : ℝ) ≤ (2.7 : ℝ) ^ 7 := by norm_num
            _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he 7
            _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
        have hsimp2 : 10 * (L : ℝ) / 1000 = (L : ℝ) / 100 := by ring
        linarith only [hsub2, h1000, hsimp2]
      nlinarith [hL_r, hlog]
    have hgt : t.primeFactors.card < ((Ioc L (10 * L)).filter Nat.Prime).card := by
      have h3r : (t.primeFactors.card : ℝ) ≤ 3 := by exact_mod_cast hcard
      have hlt_r : (t.primeFactors.card : ℝ) < (((Ioc L (10 * L)).filter Nat.Prime).card : ℝ) :=
        lt_of_le_of_lt h3r (lt_of_lt_of_le hgt3 hL)
      exact_mod_cast hlt_r
    exact exists_prime_coprime_of_card_gt ht hgt fun p hp => (Finset.mem_filter.mp hp).2
  -- Get explicit threshold L₀ for `hex_prime_cop_Ioc10`
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hex_prime_cop_Ioc10
  have hS_top : Tendsto SParam atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => by
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        (eventually_SParam_ge.and (eventually_ge_atTop (m * m)))
      exact ⟨N₀, fun N hN => by
        have h1 : Real.sqrt (N : ℝ) ≤ (SParam N : ℝ) := (hN₀ N hN).1.2.2.2.2
        have h2 : (m : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg m) (Nat.cast_nonneg N), sq]
          exact_mod_cast (hN₀ N hN).2
        exact_mod_cast h2.trans h1⟩
  -- Main assembly
  filter_upwards [eventually_SParam_ge, hS_top.eventually eventually_primorial_ge,
    eventually_KParam_ge, eventually_smoothSet_bounds,
    eventually_exists_smooth_multiple, hL_ge, hP_asymp, hmajor_tail_ev, hS_small_ev,
    hprimes_X_ev, eventually_ge_atTop (100000000 : ℕ),
    hll_top.eventually (eventually_ge_atTop (10 : ℝ)),
    hlog_top.eventually (eventually_ge_atTop (max (1000 : ℝ) (max (10 * (L₀ : ℝ)) 1000)))] with
    N hS hprimS hK hAbds hex_mult hL hPa hmtail hSsm hprX hN hll10 hlog_big
  intro s hs_lo hs_hi
  set S := SParam N
  set K := KParam N
  set B := BParam N
  set Q := primorial S
  set Q_A := primesUpTo S
  set A := smoothSet N S B
  set M_r : ℝ := (N : ℝ) / 2048
  have hQ_pos : 0 < Q := primorial_pos S
  have hQ_pos_r : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog_ge : (1000 : ℝ) ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlog_big
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hL0_le_log : (10 * (L₀ : ℝ)) ≤ Real.log (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlog_big
  have hS_pos : 0 < S := by omega
  have hQ_le_exp : (Q : ℝ) ≤ Real.exp (Real.log 4 * S) := primorial_le_exp S
  have hR_pos : 0 < recipSum A := by linarith only [hAbds.2.1]
  have hM_le_n_all : ∀ n ∈ A, M_r ≤ (n : ℝ) := by
    intro n hn
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hdm : N < 1024 * (N / 1024 + 1) := by omega
    have hc : (N : ℝ) < 1024 * ((N / 1024 : ℕ) + 1) := by exact_mod_cast hdm
    have hn' : ((N / 1024 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnI.1
    have hNb : (100000000 : ℝ) ≤ N := by exact_mod_cast hN
    simp only [M_r]; linarith only [hc, hn', hNb]
  have hA_card_le : (A.card : ℝ) ≤ (N : ℝ) := by
    have : A.card ≤ N := (card_le_card (filter_subset _ _)).trans (by simp; omega)
    exact_mod_cast this
  -- Constant Bernoulli probability p ∈ [1/140, 1/2]
  set p : ℝ := ((s : ℝ) / Q) / recipSum A
  have hp_lo : (1 / 140 : ℝ) ≤ p := by
    have hsQ : (1 / 20 : ℝ) ≤ (s : ℝ) / Q := (le_div_iff₀ hQ_pos_r).mpr (by linarith only [hs_lo])
    calc (1 / 140 : ℝ) = (1 / 20 : ℝ) / 7.0 := by norm_num
      _ ≤ ((s : ℝ) / Q) / recipSum A := div_le_div₀ (by positivity) hsQ hR_pos hAbds.2.2
  have hp_hi : p ≤ 1 / 2 := by
    have hsQ : (s : ℝ) / Q ≤ 1 := (div_le_iff₀ hQ_pos_r).mpr (by linarith only [hs_hi])
    calc ((s : ℝ) / Q) / recipSum A ≤ (1 : ℝ) / 2.2 :=
          div_le_div₀ (by norm_num) hsQ (by norm_num) hAbds.2.1
      _ ≤ 1 / 2 := by norm_num
  have hp0 : 0 ≤ p := by linarith only [hp_lo]
  have hp1 : p ≤ 1 := by linarith only [hp_hi]
  have hp_prod : (1 / 145 : ℝ) ≤ p * (1 - p) := by nlinarith only [hp_lo, hp_hi]
  have hmean : p * recipSum A = (s : ℝ) / Q := div_mul_cancel₀ _ hR_pos.ne'
  -- Step 1: Chernoff tail bound < 1 / (4 Q)
  have htail_lt : ∑ F ∈ A.powerset,
      (if 1 ≤ |∑ n ∈ F, (1 : ℝ) / n - p * recipSum A| then bernoulliWeight A p F else 0) <
      1 / (4 * (Q : ℝ)) := by
    set lam : ℝ := (N : ℝ) / 8388608
    have hlam_pos : 0 < lam := by positivity
    have hsmall_n : ∀ n ∈ A, 0 < n ∧ lam / (n : ℝ) ≤ 1 := by
      intro n hn
      have hn_r : M_r ≤ (n : ℝ) := hM_le_n_all n hn
      have hM_pos : 0 < M_r := by change 0 < (N : ℝ) / 2048; linarith only [hN_pos]
      have hn_pos_r : (0 : ℝ) < n := lt_of_lt_of_le hM_pos hn_r
      have hpos : 0 < n := by exact_mod_cast hn_pos_r
      have hlam_le_M : lam ≤ M_r := by change (N : ℝ) / 8388608 ≤ (N : ℝ) / 2048; linarith only [hN_pos]
      exact ⟨hpos, (div_le_one hn_pos_r).mpr (hlam_le_M.trans hn_r)⟩
    have hsum_sq : ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ^ 2 ≤ (4194304 : ℝ) / (N : ℝ) := by
      have hterm : ∀ n ∈ A, (1 : ℝ) / (n : ℝ) ^ 2 ≤ (2048 / (N : ℝ)) ^ 2 := by
        intro n hn
        calc (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / M_r ^ 2 :=
              one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (hM_le_n_all n hn) 2)
          _ = (2048 / (N : ℝ)) ^ 2 := by simp only [M_r]; field_simp
      calc ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ^ 2
          ≤ ∑ _n ∈ A, (2048 / (N : ℝ)) ^ 2 := sum_le_sum hterm
        _ = (A.card : ℝ) * (2048 / (N : ℝ)) ^ 2 := by simp
        _ ≤ (N : ℝ) * (2048 / (N : ℝ)) ^ 2 := by gcongr
        _ = (4194304 : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne']; norm_num
    have hexp_le : -lam + lam ^ 2 * ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ^ 2 ≤ -(N : ℝ) / 16777216 := by
      have h1 : lam ^ 2 * ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ^ 2 ≤ lam ^ 2 * ((4194304 : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg lam)
      have h2 : lam ^ 2 * ((4194304 : ℝ) / (N : ℝ)) = (N : ℝ) / 16777216 := by
        change ((N : ℝ) / 8388608) ^ 2 * ((4194304 : ℝ) / (N : ℝ)) = (N : ℝ) / 16777216
        field_simp [hN_pos.ne']; norm_num
      have h3 : -lam + (N : ℝ) / 16777216 = -(N : ℝ) / 16777216 := by
        change -((N : ℝ) / 8388608) + (N : ℝ) / 16777216 = -(N : ℝ) / 16777216
        ring
      linarith only [h1, h2, h3]
    have h1 := (bernoulli_tail_le hp0 hp1 hlam_pos hsmall_n).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))
    have h2 : 2 * Real.exp (-(N : ℝ) / 16777216) < 1 / (4 * (Q : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hQ_le_exp
        (show 0 ≤ 2 * Real.exp (-(N : ℝ) / 16777216) by positivity)
      linarith only [hm, hSsm.2.2.2]
    exact lt_of_le_of_lt h1 h2
  -- Step 2: Partition Fourier sum
  let term (h : ℤ) : ℝ :=
    (e (-((h * (s : ℤ) : ℝ) / Q)) * ∏ n ∈ A, ((1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n))).re
  have hterm_norm : ∀ h : ℤ, |term h| ≤ ∏ n ∈ A, ‖(1 - p : ℂ) + (p : ℂ) * e ((h : ℝ) / n)‖ := fun h =>
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_e, one_mul, norm_prod])
  set H1 : ℝ := M_r ^ (3 / 5 : ℝ)
  set H2 : ℝ := M_r / 2
  let S_in : Finset ℤ := (freqRange Q).filter fun h : ℤ => |(h : ℝ)| ≤ H1
  let S_out : Finset ℤ := (freqRange Q).filter fun h : ℤ => H1 < |(h : ℝ)| ∧ |(h : ℝ)| ≤ H2
  let S_min : Finset ℤ := (freqRange Q).filter fun h : ℤ => H2 < |(h : ℝ)|
  have hM1000 : (1000 : ℝ) ≤ M_r := by
    have hNb : (100000000 : ℝ) ≤ N := by exact_mod_cast hN
    change (1000 : ℝ) ≤ (N : ℝ) / 2048
    linarith only [hNb]
  have hH1_le_H2 : H1 ≤ H2 := by
    have hM_pos : 0 < M_r := by linarith only [hM1000]
    have h2 : (2 : ℝ) ≤ M_r ^ (2 / 5 : ℝ) := by
      calc (2 : ℝ) ≤ (1000 : ℝ) ^ (2 / 5 : ℝ) := by
            rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 5),
              ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ M_r ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) hM1000 (by norm_num)
    have hprod : H1 * M_r ^ (2 / 5 : ℝ) = M_r := by
      change M_r ^ (3 / 5 : ℝ) * M_r ^ (2 / 5 : ℝ) = M_r
      rw [← Real.rpow_add hM_pos]; norm_num
    have hH1_nn : 0 ≤ H1 := Real.rpow_nonneg hM_pos.le (3 / 5 : ℝ)
    have hmul : 2 * H1 ≤ H1 * M_r ^ (2 / 5 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 hH1_nn
      linarith only [this]
    change H1 ≤ M_r / 2
    linarith only [hmul, hprod]
  have hpart : ∑ h ∈ freqRange Q, term h =
      ∑ h ∈ S_in, term h + ∑ h ∈ S_out, term h + ∑ h ∈ S_min, term h := by
    have hd12 : Disjoint S_in S_out := Finset.disjoint_left.mpr fun h h1 h2 => by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1]
    have hd123 : Disjoint (S_in ∪ S_out) S_min := Finset.disjoint_left.mpr fun h h1 h3 => by
      have hm := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h1 with h1' | h2'
      · linarith [(Finset.mem_filter.mp h1').2, hm, hH1_le_H2]
      · linarith [(Finset.mem_filter.mp h2').2.2, hm]
    have hunion : S_in ∪ S_out ∪ S_min = freqRange Q := by
      ext h; simp only [Finset.mem_union, Finset.mem_filter, S_in, S_out, S_min]
      refine ⟨fun hh => by rcases hh with (⟨h', _⟩ | ⟨h', _⟩) | ⟨h', _⟩ <;> exact h', fun hh => ?_⟩
      by_cases h1 : |(h : ℝ)| ≤ H1
      · exact Or.inl (Or.inl ⟨hh, h1⟩)
      · by_cases h2 : |(h : ℝ)| ≤ H2
        · exact Or.inl (Or.inr ⟨hh, by linarith, h2⟩)
        · exact Or.inr ⟨hh, by linarith⟩
    rw [← hunion, sum_union hd123, sum_union hd12]
  -- (2a) Inner major arcs: every term ≥ 0, and term 0 = 1
  have hS_in_ge : (1 : ℝ) ≤ ∑ h ∈ S_in, term h :=
    inner_major_arc_ge hQ_pos hp0 hp1 hmean hM1000 hM_le_n_all hA_card_le hSsm.2.2.1
  -- (2b) Outer major arcs: |∑_{h ∈ S_out} term h| ≤ 1/12
  have hS_out_le : -(1 / 12 : ℝ) ≤ ∑ h ∈ S_out, term h :=
    outer_major_arc_le hp0 hp1 hp_prod hN_pos
      (fun n hn => by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
      hAbds.1 hM1000 hM_le_n_all hmtail
  -- (2c) Minor arcs: |∑_{h ∈ S_min} term h| ≤ 6 / N^7 ≤ 1/4
  have hS_min_le : -(1 / 4 : ℝ) ≤ ∑ h ∈ S_min, term h :=
    minor_arc_le hQ_pos hN_pos hlog_ge hlog_pos hL0_le_log hN hll10 hp0 hp1 hp_prod
      hM_le_n_all hS hprimS hK hex_mult hL hPa hSsm.2.1 hprX hL₀
  classical
  have hprob_ge : 1 / (2 * (Q : ℝ)) ≤
      ∑ F ∈ A.powerset,
        (if ∃ k : ℤ, (∑ n ∈ F, (1 : ℚ) / n) - (s : ℚ) / Q = k then bernoulliWeight A p F else 0) := by
    have hpf := prob_int_eq_fourier (A := A) hQ_pos (fun n hn => dvd_primorial_of_mem_smoothSet hn) p (s : ℤ)
    simp only [Int.cast_natCast] at hpf
    rw [hpf]
    have hsum_ge : (1 / 2 : ℝ) ≤ ∑ h ∈ freqRange Q, term h := by
      linarith only [hpart, hS_in_ge, hS_out_le, hS_min_le]
    have hm := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / (Q : ℝ))
    have hqeq : 1 / (Q : ℝ) * (1 / 2) = 1 / (2 * (Q : ℝ)) := by ring
    exact hqeq ▸ hm
  -- Step 3: conclude existence
  have hexists : ∃ F ∈ A.powerset, ∑ n ∈ F, (1 : ℚ) / n = (s : ℚ) / Q := by
    by_contra hnone; push Not at hnone
    have hle : ∑ F ∈ A.powerset,
        (if ∃ k : ℤ, (∑ n ∈ F, (1 : ℚ) / n) - (s : ℚ) / Q = k then bernoulliWeight A p F else 0) ≤
        ∑ F ∈ A.powerset,
          (if 1 ≤ |∑ n ∈ F, (1 : ℝ) / n - p * recipSum A| then bernoulliWeight A p F else 0) := by
      apply sum_le_sum; intro F hF
      have hw := bernoulliWeight_nonneg (A := A) hp0 hp1 F
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; obtain ⟨k, hk⟩ := h1
        have hk0 : k ≠ 0 := fun h0 => by subst h0; exact hnone F hF (eq_of_sub_eq_zero (by simpa using hk))
        have hcast : (∑ n ∈ F, (1 : ℝ) / n) - p * recipSum A = (k : ℝ) := by
          rw [hmean]
          have : (((∑ n ∈ F, (1 : ℚ) / n) - (s : ℚ) / Q : ℚ) : ℝ) = (k : ℝ) := by exact_mod_cast hk
          push_cast at this; linarith only [this]
        exact h2 (by rw [hcast]; exact_mod_cast Int.one_le_abs hk0)
      · exact hw
      · exact le_refl _
    have hQinv : 1 / (4 * (Q : ℝ)) < 1 / (2 * (Q : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith only [hQ_pos_r])
    linarith only [hprob_ge, hle, htail_lt, hQinv]
  obtain ⟨F, hF, hsum⟩ := hexists
  exact ⟨F, (Finset.mem_powerset.mp hF).trans (filter_subset _ _), hsum⟩

end JSP000256
