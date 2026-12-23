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
public import JSP000256.Primes

@[expose] public section

/-!
# Squarefree Smooth-Number Pool for JSP-000256 (Erdős Problem #305)

Defines `smoothSet N S B` consisting of **squarefree** integers in `[N/1024, N]`
with all prime factors `≤ S` and at most `B` distinct prime factors.
Because every `n ∈ smoothSet N S B` is squarefree and `S`-smooth, `n ∣ primorial S`
holds identically, making Fourier orthogonality modulo `Q = primorial S` exact.
-/

open Finset Real Filter
open scoped Nat BigOperators

namespace JSP000256

/-- Squarefree integers in `[N/1024, N]` all of whose prime factors are `≤ S` and with `ω(n) ≤ B`. -/
def smoothSet (N S B : ℕ) : Finset ℕ :=
  (Icc (N / 1024) N).filter fun n =>
    Squarefree n ∧ (∀ p ∈ n.primeFactors, p ≤ S) ∧ n.primeFactors.card ≤ B

/-- Smoothness parameter `S(N) = ⌊N / (log N)^26⌋`. -/
noncomputable def SParam (N : ℕ) : ℕ :=
  ⌊(N : ℝ) / (Real.log N) ^ 26⌋₊

/-- Minor-arc window parameter `K(N) = ⌊N / (log N)^6⌋`. -/
noncomputable def KParam (N : ℕ) : ℕ :=
  ⌊(N : ℝ) / (Real.log N) ^ 6⌋₊

/-- Distinct prime factor bound `B(N) = ⌈10^6 * log log N⌉`. -/
noncomputable def BParam (N : ℕ) : ℕ :=
  ⌈(1000000 : ℝ) * Real.log (Real.log N)⌉₊

/-- Reciprocal sum `∑ n ∈ A, 1 / n` in `ℝ`. -/
noncomputable def recipSum (A : Finset ℕ) : ℝ :=
  ∑ n ∈ A, (1 : ℝ) / n

/-- Every element of `smoothSet N S B` divides `primorial S`. -/
theorem dvd_primorial_of_mem_smoothSet {N S B n : ℕ} (hn : n ∈ smoothSet N S B) :
    n ∣ primorial S := by
  have ⟨_, hsq, hsm, _⟩ := Finset.mem_filter.mp hn
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have hsub : n.primeFactors ⊆ primesUpTo S := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.pos, hsm p hp⟩, hprime⟩
  rw [← hprod, primorial_eq_prod_primesUpTo]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

/-- Non-squarefree positive integers have a repeated prime factor `p ≤ √n`. -/
private lemma exists_prime_sq_dvd_of_not_squarefree {n : ℕ} (hn : 0 < n) (hns : ¬ Squarefree n) :
    ∃ p : ℕ, p.Prime ∧ p * p ∣ n ∧ p ≤ Nat.sqrt n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  obtain ⟨p, hp, hdvd⟩ := hns
  refine ⟨p, hp, hdvd, ?_⟩
  have hle : p * p ≤ n := Nat.le_of_dvd hn hdvd
  exact Nat.le_sqrt.mpr hle

/-- Upper bound on non-squarefree integers in `(a, b]`, optionally excluding a prime `q`. -/
theorem card_nonSquarefree_Ioc_le (a b : ℕ) (hab : a ≤ b) :
    (((Ioc a b).filter fun n => ¬ Squarefree n).card : ℝ) ≤
      0.48 * ((b - a : ℕ) : ℝ) + Real.sqrt b := by
  have hsub : ((Ioc a b).filter fun n => ¬ Squarefree n) ⊆
      (primesUpTo (Nat.sqrt b)).biUnion fun p => (Ioc a b).filter fun n => p * p ∣ n := by
    intro n hn
    have ⟨hI, hns⟩ := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Ioc.mp hI
    obtain ⟨p, hp, hdvd, hple⟩ := exists_prime_sq_dvd_of_not_squarefree (by omega) hns
    exact Finset.mem_biUnion.mpr ⟨p,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hple.trans (Nat.sqrt_le_sqrt hnI.2)⟩, hp⟩,
      Finset.mem_filter.mpr ⟨hI, hdvd⟩⟩
  calc (((Ioc a b).filter fun n => ¬ Squarefree n).card : ℝ)
      ≤ ∑ p ∈ primesUpTo (Nat.sqrt b), (((Ioc a b).filter fun n => p * p ∣ n).card : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ p ∈ primesUpTo (Nat.sqrt b), (((b - a : ℕ) : ℝ) / ((p * p : ℕ) : ℝ) + 1) := by
          apply sum_le_sum; intro p hp
          have hp_pos := (Finset.mem_filter.mp hp).2.pos
          exact card_dvd_Ioc_le a b (p * p) hab (Nat.mul_pos hp_pos hp_pos)
    _ = ((b - a : ℕ) : ℝ) * (∑ p ∈ primesUpTo (Nat.sqrt b), (1 : ℝ) / (p : ℝ) ^ 2) +
          ((primesUpTo (Nat.sqrt b)).card : ℝ) := by
          rw [sum_add_distrib, mul_sum]; simp only [sum_const, nsmul_eq_mul, mul_one]
          congr 1; apply sum_congr rfl; intro p _; push_cast; ring
    _ ≤ ((b - a : ℕ) : ℝ) * 0.48 + (Nat.sqrt b : ℝ) := by
          gcongr
          · exact sum_inv_sq_primes_le (Nat.sqrt b)
          · have hsub' : primesUpTo (Nat.sqrt b) ⊆ Icc 1 (Nat.sqrt b) := filter_subset _ _
            have hcard : (primesUpTo (Nat.sqrt b)).card ≤ Nat.sqrt b := by
              calc (primesUpTo (Nat.sqrt b)).card ≤ (Icc 1 (Nat.sqrt b)).card := card_le_card hsub'
                _ = Nat.sqrt b := by simp
            exact_mod_cast hcard
    _ ≤ 0.48 * ((b - a : ℕ) : ℝ) + Real.sqrt b := by
          have hsq : (Nat.sqrt b : ℝ) ≤ Real.sqrt b := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            rw [← Nat.cast_pow, sq]
            exact_mod_cast Nat.sqrt_le b
          linarith

/-- Upper bound on integers in `(a, b]` divisible by `q` or a square of a prime `p ≠ q`. -/
theorem card_dvd_or_nonSq_Ioc_le (a b q : ℕ) (hab : a ≤ b) (hq : q.Prime) :
    (((Ioc a b).filter fun n => q ∣ n ∨ ¬ Squarefree n).card : ℝ) ≤
      0.73 * ((b - a : ℕ) : ℝ) + Real.sqrt b + 1 := by
  have hsub : ((Ioc a b).filter fun n => q ∣ n ∨ ¬ Squarefree n) ⊆
      ((Ioc a b).filter fun n => q ∣ n) ∪
      ((primesUpTo (Nat.sqrt b)).erase q).biUnion fun p => (Ioc a b).filter fun n => p * p ∣ n := by
    intro n hn
    have ⟨hI, hor⟩ := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Ioc.mp hI
    rcases hor with hdq | hns
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, hdq⟩)
    · obtain ⟨p, hp, hdvd, hple⟩ := exists_prime_sq_dvd_of_not_squarefree (by omega) hns
      by_cases hpq : p = q
      · subst hpq
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, dvd_of_mul_right_dvd hdvd⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_erase.mpr ⟨hpq,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hple.trans (Nat.sqrt_le_sqrt hnI.2)⟩, hp⟩⟩,
          Finset.mem_filter.mpr ⟨hI, hdvd⟩⟩
  by_cases hqm : q ∈ primesUpTo (Nat.sqrt b)
  · have hq_bound : (1 : ℝ) / q + (0.48 - 1 / (q : ℝ) ^ 2) ≤ 0.73 := by
      have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
      have hq0 : (q : ℝ) ≠ 0 := by linarith
      have : (1 : ℝ) / q - 1 / (q : ℝ) ^ 2 = (q - 1) / (q : ℝ) ^ 2 := by field_simp [hq0]
      have : (q - 1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg ((q : ℝ) - 2)]
      linarith
    have hcard_er : (((primesUpTo (Nat.sqrt b)).erase q).card : ℝ) ≤ Real.sqrt b := by
      have h1 : ((primesUpTo (Nat.sqrt b)).erase q).card ≤ Nat.sqrt b :=
        (card_erase_le).trans ((card_le_card (filter_subset _ _)).trans (by simp))
      calc (((primesUpTo (Nat.sqrt b)).erase q).card : ℝ) ≤ (Nat.sqrt b : ℝ) := Nat.cast_le.mpr h1
        _ ≤ Real.sqrt b := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_pow, sq]
            exact_mod_cast Nat.sqrt_le b
    calc (((Ioc a b).filter fun n => q ∣ n ∨ ¬ Squarefree n).card : ℝ)
        ≤ (((Ioc a b).filter fun n => q ∣ n).card : ℝ) +
          ∑ p ∈ (primesUpTo (Nat.sqrt b)).erase q, (((Ioc a b).filter fun n => p * p ∣ n).card : ℝ) := by
            exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      _ ≤ (((b - a : ℕ) : ℝ) / q + 1) +
          ∑ p ∈ (primesUpTo (Nat.sqrt b)).erase q, (((b - a : ℕ) : ℝ) / ((p * p : ℕ) : ℝ) + 1) := by
            apply add_le_add (card_dvd_Ioc_le a b q hab hq.pos)
            apply sum_le_sum; intro p hp
            have hpp := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.pos
            exact card_dvd_Ioc_le a b (p * p) hab (Nat.mul_pos hpp hpp)
      _ = ((b - a : ℕ) : ℝ) * (1 / q + ∑ p ∈ (primesUpTo (Nat.sqrt b)).erase q, (1 : ℝ) / (p : ℝ) ^ 2) +
          (((primesUpTo (Nat.sqrt b)).erase q).card : ℝ) + 1 := by
            rw [sum_add_distrib, mul_add]; simp only [sum_const, nsmul_eq_mul, mul_one]
            have heq : ∑ p ∈ (primesUpTo (Nat.sqrt b)).erase q, ((b - a : ℕ) : ℝ) / ((p * p : ℕ) : ℝ) =
                ((b - a : ℕ) : ℝ) * ∑ p ∈ (primesUpTo (Nat.sqrt b)).erase q, (1 : ℝ) / (p : ℝ) ^ 2 := by
              rw [mul_sum]; apply sum_congr rfl; intro p _; push_cast; ring
            rw [heq]
            have hq_eq : ((b - a : ℕ) : ℝ) / (q : ℝ) = ((b - a : ℕ) : ℝ) * (1 / (q : ℝ)) := by ring
            rw [hq_eq]; ring
      _ ≤ ((b - a : ℕ) : ℝ) * (1 / q + (0.48 - 1 / (q : ℝ) ^ 2)) + Real.sqrt b + 1 := by
            have h1 := Finset.add_sum_erase (primesUpTo (Nat.sqrt b)) (fun p => (1 : ℝ) / (p : ℝ) ^ 2) hqm
            have hss : ∑ p ∈ (primesUpTo (Nat.sqrt b)).erase q, (1 : ℝ) / (p : ℝ) ^ 2 ≤
                0.48 - 1 / (q : ℝ) ^ 2 := by linarith [sum_inv_sq_primes_le (Nat.sqrt b), h1]
            nlinarith [hss, hcard_er]
      _ ≤ 0.73 * ((b - a : ℕ) : ℝ) + Real.sqrt b + 1 := by nlinarith [hq_bound]
  · -- q > √b: if q ≥ 4, 1/q + 0.48 ≤ 0.73 directly! If q ∈ {2,3}, b < 9 so trivial!
    by_cases hq4 : 4 ≤ q
    · have hq_b : (1 : ℝ) / q + 0.48 ≤ 0.73 := by
        have : (1 : ℝ) / q ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq4)
        linarith
      have hcard_er : (((primesUpTo (Nat.sqrt b)).erase q).card : ℝ) ≤ Real.sqrt b := by
        have h1 : ((primesUpTo (Nat.sqrt b)).erase q).card ≤ Nat.sqrt b :=
          (card_erase_le).trans ((card_le_card (filter_subset _ _)).trans (by simp))
        calc (((primesUpTo (Nat.sqrt b)).erase q).card : ℝ) ≤ (Nat.sqrt b : ℝ) := Nat.cast_le.mpr h1
          _ ≤ Real.sqrt b := by
              rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_pow, sq]
              exact_mod_cast Nat.sqrt_le b
      calc (((Ioc a b).filter fun n => q ∣ n ∨ ¬ Squarefree n).card : ℝ)
          ≤ (((Ioc a b).filter fun n => q ∣ n).card : ℝ) +
            ∑ p ∈ (primesUpTo (Nat.sqrt b)).erase q, (((Ioc a b).filter fun n => p * p ∣ n).card : ℝ) := by
              exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
        _ ≤ (((b - a : ℕ) : ℝ) / q + 1) +
            ∑ p ∈ (primesUpTo (Nat.sqrt b)).erase q, (((b - a : ℕ) : ℝ) / ((p * p : ℕ) : ℝ) + 1) := by
              apply add_le_add (card_dvd_Ioc_le a b q hab hq.pos)
              apply sum_le_sum; intro p hp
              have hpp := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.pos
              exact card_dvd_Ioc_le a b (p * p) hab (Nat.mul_pos hpp hpp)
        _ ≤ ((b - a : ℕ) : ℝ) * (1 / q + 0.48) + Real.sqrt b + 1 := by
              rw [sum_add_distrib]; simp only [sum_const, nsmul_eq_mul, mul_one]
              have hss : ∑ p ∈ (primesUpTo (Nat.sqrt b)).erase q, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 0.48 := by
                rw [Finset.erase_eq_of_notMem hqm]; exact sum_inv_sq_primes_le (Nat.sqrt b)
              have heq : ∑ p ∈ (primesUpTo (Nat.sqrt b)).erase q, ((b - a : ℕ) : ℝ) / ((p * p : ℕ) : ℝ) =
                  ((b - a : ℕ) : ℝ) * ∑ p ∈ (primesUpTo (Nat.sqrt b)).erase q, (1 : ℝ) / (p : ℝ) ^ 2 := by
                rw [mul_sum]; apply sum_congr rfl; intro p _; push_cast; ring
              have hq_eq : ((b - a : ℕ) : ℝ) / (q : ℝ) = ((b - a : ℕ) : ℝ) * (1 / (q : ℝ)) := by ring
              rw [heq, hq_eq]; nlinarith [hss, hcard_er]
        _ ≤ 0.73 * ((b - a : ℕ) : ℝ) + Real.sqrt b + 1 := by nlinarith [hq_b]
    · -- q ∈ {2, 3} and √b < q, so b ≤ 8!
      have hb8 : b ≤ 8 := by
        have hlt : Nat.sqrt b < q := by
          by_contra hle; push Not at hle
          exact hqm (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.pos, hle⟩, hq⟩)
        have hq3 : q ≤ 3 := by omega
        have : Nat.sqrt b ≤ 2 := by omega
        have := Nat.lt_succ_sqrt b
        nlinarith
      have hcard_le : (((Ioc a b).filter fun n => q ∣ n ∨ ¬ Squarefree n).card : ℝ) ≤
          ((b - a : ℕ) : ℝ) := by
        have := card_le_card (filter_subset (fun n => q ∣ n ∨ ¬ Squarefree n) (Ioc a b))
        have hc : (Ioc a b).card = b - a := by simp
        exact_mod_cast (this.trans_eq hc)
      have hdiff8 : b - a ≤ 8 := by omega
      have hcheck : ∀ d : ℕ, d ≤ 8 → (d : ℝ) ≤ 0.73 * (d : ℝ) + Real.sqrt (d : ℝ) + 1 := by
        intro d hd
        have hd_r : (d : ℝ) ≤ 8 := by exact_mod_cast hd
        by_cases h4 : d ≤ 3
        · have : (0 : ℝ) ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
          have : (d : ℝ) ≤ 3 := by exact_mod_cast h4
          linarith
        · have hge : (2 : ℝ) ≤ Real.sqrt (d : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
            exact_mod_cast (show 4 ≤ d by omega)
          linarith
      have hsq_mono : Real.sqrt ((b - a : ℕ) : ℝ) ≤ Real.sqrt (b : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le b a))
      linarith [hcard_le, hcheck (b - a) hdiff8, hsq_mono]

/-- Upper bound on the number of integers in `[1, N]` with a prime factor `> S`. -/
theorem card_nonSmooth_le {N S : ℕ} (hS : 2 ≤ S) (hSN : S ≤ N) :
    (((Icc 1 N).filter fun n => ∃ p ∈ n.primeFactors, S < p).card : ℝ) ≤
      (N : ℝ) * ((Real.log ((N : ℝ) / S) + 22) / Real.log S) := by
  have hsub : ((Icc 1 N).filter fun n => ∃ p ∈ n.primeFactors, S < p) ⊆
      ((Ioc S N).filter Nat.Prime).biUnion fun p => (Icc 1 N).filter fun n => p ∣ n := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    obtain ⟨p, hp_mem, hp_gt⟩ := hn'.2
    have hprime := Nat.prime_of_mem_primeFactors hp_mem
    have hdvd := Nat.dvd_of_mem_primeFactors hp_mem
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn'.1).1
    have hp_le : p ≤ N := (Nat.le_of_dvd hn_pos hdvd).trans (Finset.mem_Icc.mp hn'.1).2
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hp_le⟩, hprime⟩,
      Finset.mem_filter.mpr ⟨hn'.1, hdvd⟩⟩
  calc (((Icc 1 N).filter fun n => ∃ p ∈ n.primeFactors, S < p).card : ℝ)
      ≤ ∑ p ∈ (Ioc S N).filter Nat.Prime, (((Icc 1 N).filter fun n => p ∣ n).card : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ p ∈ (Ioc S N).filter Nat.Prime, (N : ℝ) / p :=
          sum_le_sum fun p hp => card_dvd_Icc_le N p (Finset.mem_filter.mp hp).2.pos
    _ = (N : ℝ) * ∑ p ∈ (Ioc S N).filter Nat.Prime, (1 : ℝ) / p := by
          rw [mul_sum]; apply sum_congr rfl; intro p _; ring
    _ ≤ (N : ℝ) * ((Real.log ((N : ℝ) / S) + 22) / Real.log S) :=
          mul_le_mul_of_nonneg_left (sum_inv_primes_Ioc_le hS hSN) (Nat.cast_nonneg N)

/-- Markov bound on the number of integers in `[1, N]` with `ω(n) > B`. -/
theorem card_manyOmega_le {N B : ℕ} (hN : 3 ≤ N) (hB : 0 < B) :
    (((Icc 1 N).filter fun n => B < n.primeFactors.card).card : ℝ) ≤
      (N : ℝ) * (50 * Real.log (Real.log N) + 100) / (B : ℝ) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  rw [le_div_iff₀ hB_pos]
  calc (((Icc 1 N).filter fun n => B < n.primeFactors.card).card : ℝ) * B
      = ∑ _n ∈ (Icc 1 N).filter fun n => B < n.primeFactors.card, (B : ℝ) := by simp
    _ ≤ ∑ n ∈ (Icc 1 N).filter fun n => B < n.primeFactors.card, (n.primeFactors.card : ℝ) := by
          apply sum_le_sum; intro n hn; exact_mod_cast (Finset.mem_filter.mp hn).2.le
    _ ≤ ∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    _ ≤ (N : ℝ) * ∑ p ∈ primesUpTo N, (1 : ℝ) / p := sum_omega_le N
    _ ≤ (N : ℝ) * (50 * Real.log (Real.log N) + 100) :=
          mul_le_mul_of_nonneg_left (sum_inv_primes_le N hN) (Nat.cast_nonneg N)

/-- `SParam N` bounds. -/
theorem eventually_SParam_ge :
    ∀ᶠ N : ℕ in atTop,
      2 ≤ SParam N ∧ SParam N ≤ N ∧
      (N : ℝ) / (2 * (Real.log N) ^ 26) ≤ (SParam N : ℝ) ∧
      (SParam N : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 26 ∧
      Real.sqrt (N : ℝ) ≤ (SParam N : ℝ) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 26 / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (26 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.congr
      fun x => by simp
  have h2 : Tendsto (fun N : ℕ => (Real.log N) ^ 26 / Real.sqrt N) atTop (nhds 0) :=
    (h1.comp tendsto_natCast_atTop_atTop).congr fun N => by simp [Real.sqrt_eq_rpow]
  filter_upwards [eventually_ge_atTop (64 : ℕ),
    h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with N hN64 hsm
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog_ge : (1 : ℝ) ≤ Real.log N := by
    have : Real.exp 1 ≤ (64 : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log N := Real.log_le_log (Real.exp_pos 1) (this.trans (by exact_mod_cast hN64))
  have hs_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
  have hlog26_pos : 0 < (Real.log N) ^ 26 := pow_pos (by linarith) 26
  have h4 : 4 * Real.sqrt N ≤ (N : ℝ) / (Real.log N) ^ 26 := by
    have hlt := (div_lt_iff₀ hs_pos).mp hsm
    rw [le_div_iff₀ hlog26_pos]; nlinarith [hlt, hsq, hs_pos]
  have hS_hi : (SParam N : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 26 := Nat.floor_le (by positivity)
  have hS_lo' : (N : ℝ) / (Real.log N) ^ 26 - 1 ≤ (SParam N : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) / (Real.log N) ^ 26)
    change (N : ℝ) / (Real.log N) ^ 26 < (SParam N : ℝ) + 1 at this
    linarith
  have hs_ge : (8 : ℝ) ≤ Real.sqrt N := by
    calc (8 : ℝ) = Real.sqrt 64 := by norm_num
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hN64)
  have h1' : (1 : ℝ) ≤ (N : ℝ) / (2 * (Real.log N) ^ 26) := by
    have h4' := (le_div_iff₀ hlog26_pos).mp h4
    rw [one_le_div (by positivity)]; nlinarith [h4', hs_ge, hlog26_pos]
  have hhalf_le : (N : ℝ) / (2 * (Real.log N) ^ 26) ≤ (N : ℝ) / (Real.log N) ^ 26 - 1 := by
    have heq : (N : ℝ) / (Real.log N) ^ 26 = 2 * ((N : ℝ) / (2 * (Real.log N) ^ 26)) := by ring
    linarith [h1', heq]
  exact ⟨by exact_mod_cast (show (2 : ℝ) ≤ SParam N by linarith [hS_lo', h4, hs_ge]),
    by exact_mod_cast (hS_hi.trans (div_le_self hN_pos.le (one_le_pow₀ hlog_ge))),
    by linarith [hS_lo', hhalf_le], hS_hi, by linarith [hS_lo', h4, hs_ge]⟩

/-- `KParam N` bounds. -/
theorem eventually_KParam_ge :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) / (2 * (Real.log N) ^ 6) ≤ (KParam N : ℝ) ∧
      (KParam N : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 6 ∧
      (Real.log N) ^ 6 ≤ (SParam N : ℝ) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 6 / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.congr
      fun x => by simp
  have h2 : Tendsto (fun N : ℕ => (Real.log N) ^ 6 / Real.sqrt N) atTop (nhds 0) :=
    (h1.comp tendsto_natCast_atTop_atTop).congr fun N => by simp [Real.sqrt_eq_rpow]
  filter_upwards [eventually_SParam_ge, eventually_ge_atTop (64 : ℕ),
    h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with N hS hN64 hsm
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog6_pos : 0 < (Real.log N) ^ 6 := pow_pos hlog_pos 6
  have hs_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
  have hlt := (div_lt_iff₀ hs_pos).mp hsm
  have h4 : 4 * Real.sqrt N ≤ (N : ℝ) / (Real.log N) ^ 6 := by
    rw [le_div_iff₀ hlog6_pos]; nlinarith [hlt, hsq, hs_pos]
  have hs_ge : (8 : ℝ) ≤ Real.sqrt N := by
    calc (8 : ℝ) = Real.sqrt 64 := by norm_num
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hN64)
  have h1' : (1 : ℝ) ≤ (N : ℝ) / (2 * (Real.log N) ^ 6) := by
    rw [one_le_div (by positivity)]; nlinarith [h4, hs_ge, hlog6_pos]
  have hhalf_le : (N : ℝ) / (2 * (Real.log N) ^ 6) ≤ (N : ℝ) / (Real.log N) ^ 6 - 1 := by
    have heq : (N : ℝ) / (Real.log N) ^ 6 = 2 * ((N : ℝ) / (2 * (Real.log N) ^ 6)) := by ring
    linarith [h1', heq]
  have hK_lo' : (N : ℝ) / (Real.log N) ^ 6 - 1 ≤ (KParam N : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) / (Real.log N) ^ 6)
    change (N : ℝ) / (Real.log N) ^ 6 < (KParam N : ℝ) + 1 at this
    linarith
  exact ⟨by linarith [hK_lo', hhalf_le],
    Nat.floor_le (by positivity), by linarith [hS.2.2.2.2, hlt, hs_ge]⟩

/-- Bad count in `[1, N]` (non-`S`-smooth or `ω > B`) is eventually `≤ 0.0002 * N`. -/
theorem eventually_card_bad_le :
    ∀ᶠ N : ℕ in atTop,
      (((Icc 1 N).filter fun n =>
        ¬ ((∀ p ∈ n.primeFactors, p ≤ SParam N) ∧ n.primeFactors.card ≤ BParam N)).card : ℝ) ≤
          0.0002 * N := by
  have hll_top : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hns_tend : Tendsto (fun N : ℕ =>
      (26 * Real.log (Real.log (N : ℝ)) + Real.log 2 + 22) / ((1 / 2 : ℝ) * Real.log N))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) / Real.log N) atTop (nhds 0) :=
      h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h3 : Tendsto (fun N : ℕ => (Real.log 2 + 22) / Real.log (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hsum : Tendsto (fun N : ℕ => 52 * (Real.log (Real.log (N : ℝ)) / Real.log N) +
        2 * ((Real.log 2 + 22) / Real.log (N : ℝ))) atTop (nhds 0) := by
      simpa using (h2.const_mul 52).add (h3.const_mul 2)
    exact hsum.congr fun N => by ring
  filter_upwards [eventually_SParam_ge, eventually_ge_atTop (64 : ℕ),
    hll_top.eventually (eventually_ge_atTop (2 : ℝ)),
    hns_tend.eventually (gt_mem_nhds (show (0 : ℝ) < 0.0001 by norm_num))] with N hS hN64 hll2 hns
  rcases hS with ⟨hS2, hSN, hS_half, _, hS_sqrt⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hS_pos : (0 : ℝ) < SParam N := by exact_mod_cast (show 0 < SParam N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsub : ((Icc 1 N).filter fun n =>
        ¬ ((∀ p ∈ n.primeFactors, p ≤ SParam N) ∧ n.primeFactors.card ≤ BParam N)) ⊆
      ((Icc 1 N).filter fun n => ∃ p ∈ n.primeFactors, SParam N < p) ∪
      ((Icc 1 N).filter fun n => BParam N < n.primeFactors.card) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    by_cases hs : ∀ p ∈ n.primeFactors, p ≤ SParam N
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn'.1, by by_contra h; exact hn'.2 ⟨hs, by omega⟩⟩)
    · push Not at hs
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn'.1, hs⟩)
  have hns_bound : (((Icc 1 N).filter fun n => ∃ p ∈ n.primeFactors, SParam N < p).card : ℝ) ≤
      0.0001 * N := by
    have h1 := card_nonSmooth_le hS2 hSN
    have hratio : (N : ℝ) / (SParam N : ℝ) ≤ 2 * (Real.log N) ^ 26 := by
      rw [div_le_iff₀ hS_pos]
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log N) ^ 26)).mp hS_half]
    have hlog_num : Real.log ((N : ℝ) / SParam N) + 22 ≤
        26 * Real.log (Real.log (N : ℝ)) + Real.log 2 + 22 := by
      have := Real.log_le_log (by positivity) hratio
      rw [Real.log_mul (by norm_num) (pow_pos hlog_pos 26).ne', Real.log_pow] at this
      linarith
    have hlog_den : (1 / 2 : ℝ) * Real.log N ≤ Real.log (SParam N) := by
      have := Real.log_le_log (Real.sqrt_pos.mpr hN_pos) hS_sqrt
      rw [Real.log_sqrt hN_pos.le] at this
      linarith
    have hfrac : (Real.log ((N : ℝ) / SParam N) + 22) / Real.log (SParam N) ≤
        (26 * Real.log (Real.log (N : ℝ)) + Real.log 2 + 22) / ((1 / 2 : ℝ) * Real.log N) :=
      div_le_div₀ (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) hlog_num
        (by positivity) hlog_den
    nlinarith [h1, hfrac, hns]
  have hB_ge : (1000000 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ (BParam N : ℝ) := Nat.le_ceil _
  have hB_pos : 0 < BParam N := by exact_mod_cast (show (0 : ℝ) < BParam N by linarith)
  have hom_bound : (((Icc 1 N).filter fun n => BParam N < n.primeFactors.card).card : ℝ) ≤
      0.0001 * N := by
    have h1 := card_manyOmega_le (show 3 ≤ N by omega) hB_pos
    have hfrac : (50 * Real.log (Real.log (N : ℝ)) + 100) / (BParam N : ℝ) ≤ 0.0001 := by
      rw [div_le_iff₀ (by exact_mod_cast hB_pos)]; linarith [hll2, hB_ge]
    have h1' : (N : ℝ) * (50 * Real.log (Real.log (N : ℝ)) + 100) / (BParam N : ℝ) =
        (N : ℝ) * ((50 * Real.log (Real.log (N : ℝ)) + 100) / (BParam N : ℝ)) := by ring
    exact h1.trans (h1' ▸ by nlinarith [hfrac, hN_pos])
  have hunion : (((Icc 1 N).filter fun n =>
        ¬ ((∀ p ∈ n.primeFactors, p ≤ SParam N) ∧ n.primeFactors.card ≤ BParam N)).card : ℝ) ≤
      (((Icc 1 N).filter fun n => ∃ p ∈ n.primeFactors, SParam N < p).card : ℝ) +
      (((Icc 1 N).filter fun n => BParam N < n.primeFactors.card).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith [hunion, hns_bound, hom_bound]

/-- Reciprocal sum upper bound `∑_{n=a}^{b} 1/n ≤ log(b/(a-1))` for `2 ≤ a ≤ b`. -/
lemma sum_inv_Icc_le_log {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Icc a b, (1 : ℝ) / n ≤ Real.log ((b : ℝ) / ((a - 1 : ℕ) : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
      simp only [Icc_self, sum_singleton]
      have ha1 : (0 : ℝ) < (a - 1 : ℕ) := by exact_mod_cast (show 0 < a - 1 by omega)
      have ha1_eq : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hinv := Real.log_le_sub_one_of_pos (div_pos ha1 (by positivity : (0 : ℝ) < a))
      rw [Real.log_div ha1.ne' (by positivity)] at hinv
      rw [Real.log_div (by positivity) ha1.ne']
      have : ((a - 1 : ℕ) : ℝ) / (a : ℝ) - 1 = -(1 / (a : ℝ)) := by
        rw [ha1_eq]; field_simp; ring
      linarith
  | succ b hab ih =>
      rw [sum_Icc_succ_top (by omega : a ≤ b + 1)]
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      have ha1 : (0 : ℝ) < (a - 1 : ℕ) := by exact_mod_cast (show 0 < a - 1 by omega)
      have hstep : (1 : ℝ) / (b + 1 : ℕ) ≤ Real.log (b + 1 : ℕ) - Real.log b := by
        have hinv := Real.log_le_sub_one_of_pos (div_pos hb_pos (by positivity : (0 : ℝ) < (b : ℝ) + 1))
        rw [Real.log_div hb_pos.ne' (by positivity)] at hinv
        push_cast
        have : (b : ℝ) / ((b : ℝ) + 1) - 1 = -(1 / ((b : ℝ) + 1)) := by field_simp; ring
        linarith
      rw [Real.log_div (by positivity) ha1.ne'] at ih ⊢
      linarith [ih, hstep]

/-- Size and reciprocal-sum bounds for `smoothSet N (SParam N) (BParam N)`. -/
theorem eventually_smoothSet_bounds :
    ∀ᶠ N : ℕ in atTop,
      (0.5 * (N : ℝ)) ≤ ((smoothSet N (SParam N) (BParam N)).card : ℝ) ∧
      (2.2 : ℝ) ≤ recipSum (smoothSet N (SParam N) (BParam N)) ∧
      recipSum (smoothSet N (SParam N) (BParam N)) ≤ 7.0 := by
  filter_upwards [eventually_card_bad_le, eventually_ge_atTop (100000000 : ℕ)] with N hbad hN
  set A := smoothSet N (SParam N) (BParam N)
  set I := Icc (N / 1024) N
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsqrtN : Real.sqrt (N : ℝ) ≤ 0.0001 * N := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (100000000 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hbad_sub : I \ A ⊆
      ((Ioc (N / 1024 - 1) N).filter fun n => ¬ Squarefree n) ∪
      ((Icc 1 N).filter fun n =>
        ¬ ((∀ p ∈ n.primeFactors, p ≤ SParam N) ∧ n.primeFactors.card ≤ BParam N)) := by
    intro n hn
    have ⟨hI, hnotA⟩ := Finset.mem_sdiff.mp hn
    have hI' := Finset.mem_Icc.mp hI
    by_cases hsq : Squarefree n
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hI'.2⟩, fun hp => hnotA (Finset.mem_filter.mpr ⟨hI, hsq, hp⟩)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, hI'.2⟩, hsq⟩)
  have hA_card : (0.5 * (N : ℝ)) ≤ (A.card : ℝ) := by
    have hnsq := card_nonSquarefree_Ioc_le (N / 1024 - 1) N (by omega)
    have hsdiff : ((I \ A).card : ℝ) ≤ 0.48 * N + 0.0001 * N + 0.0002 * N := by
      have hu : ((I \ A).card : ℝ) ≤
          (((Ioc (N / 1024 - 1) N).filter fun n => ¬ Squarefree n).card : ℝ) +
          (((Icc 1 N).filter fun n =>
            ¬ ((∀ p ∈ n.primeFactors, p ≤ SParam N) ∧ n.primeFactors.card ≤ BParam N)).card : ℝ) := by
        exact_mod_cast (card_le_card hbad_sub).trans (card_union_le _ _)
      have hsub_le : ((N - (N / 1024 - 1) : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N _
      linarith [hu, hnsq, hbad, hsqrtN, hsub_le]
    have hI_card : (0.999 * (N : ℝ)) ≤ (I.card : ℝ) := by
      have h1 : I.card = N + 1 - N / 1024 := by simp [I]
      have h2 : (I.card : ℝ) = (N : ℝ) + 1 - (N / 1024 : ℕ) := by
        rw [h1, Nat.cast_sub (by omega)]; push_cast; ring
      have h3 : ((N / 1024 : ℕ) : ℝ) ≤ (N : ℝ) / 1024 := Nat.cast_div_le
      linarith
    have h1 : (A.card : ℝ) = (I.card : ℝ) - ((I \ A).card : ℝ) := by
      have : ((I \ A).card : ℝ) + (A.card : ℝ) = (I.card : ℝ) := by
        exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _ : A ⊆ I)
      linarith
    linarith [hI_card, hsdiff]
  have hR_hi : recipSum A ≤ 7.0 := by
    have h1 : recipSum A ≤ ∑ n ∈ I, (1 : ℝ) / n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    have h2 := sum_inv_Icc_le_log (show 2 ≤ N / 1024 by omega) (show N / 1024 ≤ N by omega)
    have hrat : (N : ℝ) / ((N / 1024 - 1 : ℕ) : ℝ) ≤ 1026 := by
      have hden_pos : (0 : ℝ) < (N / 1024 - 1 : ℕ) := by exact_mod_cast (show 0 < N / 1024 - 1 by omega)
      rw [div_le_iff₀ hden_pos]
      have hdm : N < 1024 * (N / 1024 + 1) := by omega
      have hcast : (N : ℝ) < 1024 * ((N / 1024 : ℕ) + 1) := by exact_mod_cast hdm
      have hsub1 : ((N / 1024 - 1 : ℕ) : ℝ) = ((N / 1024 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hbig : (100000000 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hlog1026 : Real.log (1026 : ℝ) ≤ 7.0 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (1026 : ℝ) ≤ (2.718 : ℝ) ^ 7 := by norm_num
        _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he 7
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp 7.0 := by norm_num
    have hden_pos : (0 : ℝ) < (N / 1024 - 1 : ℕ) := by exact_mod_cast (show 0 < N / 1024 - 1 by omega)
    exact h1.trans (h2.trans ((Real.log_le_log (div_pos hN_pos hden_pos) hrat).trans hlog1026))
  have hR_lo : (2.2 : ℝ) ≤ recipSum A := by
    -- 10 disjoint dyadic blocks `(N / 2^(k+1), N / 2^k]` for `k ∈ range 10`
    let block (k : ℕ) : Finset ℕ := Ioc (N / 2 ^ (k + 1)) (N / 2 ^ k)
    let sqBlock (k : ℕ) : Finset ℕ := (block k).filter Squarefree
    have hdisj : Set.PairwiseDisjoint (range 10 : Set ℕ) sqBlock := by
      intro i _ j _ hij
      change Disjoint (sqBlock i) (sqBlock j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hxi).1
      have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hxj).1
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : N / 2 ^ j ≤ N / 2 ^ (i + 1) := Nat.div_le_div_left this (by positivity)
        omega
      · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : N / 2 ^ i ≤ N / 2 ^ (j + 1) := Nat.div_le_div_left this (by positivity)
        omega
    have hblock_lo : ∀ k ∈ range 10, (0.25 : ℝ) ≤ ∑ n ∈ sqBlock k, (1 : ℝ) / n := by
      intro k hk
      have hk10 : k < 10 := Finset.mem_range.mp hk
      have h2k_le : 2 ^ (k + 1) ≤ 1024 := by
        calc 2 ^ (k + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 1024 := by norm_num
      have hab : N / 2 ^ (k + 1) ≤ N / 2 ^ k :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      have hlen_lo : ((N / 2 ^ k : ℕ) : ℝ) / 2 - 1 ≤ ((N / 2 ^ k - N / 2 ^ (k + 1) : ℕ) : ℝ) := by
        have h1 : N / 2 ^ (k + 1) = (N / 2 ^ k) / 2 := by rw [Nat.div_div_eq_div_mul, pow_succ]
        rw [h1, Nat.cast_sub (Nat.div_le_self _ 2)]
        have h2 : (((N / 2 ^ k) / 2 : ℕ) : ℝ) ≤ ((N / 2 ^ k : ℕ) : ℝ) / 2 := Nat.cast_div_le
        linarith
      have hbk_pos : (40000 : ℝ) ≤ (N / 2 ^ k : ℕ) := by
        have h1 : 1024 * 40000 ≤ N := by omega
        have h2 : 2 ^ k * 40000 ≤ N := by
          have : 2 ^ k ≤ 1024 := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h2k_le
          nlinarith
        have h3 : 40000 ≤ N / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
        exact_mod_cast h3
      have hnsq := card_nonSquarefree_Ioc_le (N / 2 ^ (k + 1)) (N / 2 ^ k) hab
      have hsqrt_bk : Real.sqrt ((N / 2 ^ k : ℕ) : ℝ) ≤ 0.005 * ((N / 2 ^ k : ℕ) : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith [hbk_pos]
      have hsq_card : (0.505 * ((N / 2 ^ k - N / 2 ^ (k + 1) : ℕ) : ℝ)) ≤ ((sqBlock k).card : ℝ) := by
        have htot : ((sqBlock k).card : ℝ) +
            (((block k).filter fun n => ¬ Squarefree n).card : ℝ) = ((block k).card : ℝ) := by
          exact_mod_cast Finset.card_filter_add_card_filter_not (s := block k) Squarefree
        have hbc : ((block k).card : ℝ) = ((N / 2 ^ k - N / 2 ^ (k + 1) : ℕ) : ℝ) := by
          simp [block]
        have hnsq' : (((block k).filter fun n => ¬ Squarefree n).card : ℝ) ≤
            0.48 * ((N / 2 ^ k - N / 2 ^ (k + 1) : ℕ) : ℝ) + Real.sqrt ((N / 2 ^ k : ℕ) : ℝ) := hnsq
        have hrem : (0.005 * ((N / 2 ^ k : ℕ) : ℝ)) ≤ 0.015 * ((N / 2 ^ k - N / 2 ^ (k + 1) : ℕ) : ℝ) := by
          linarith [hlen_lo, hbk_pos]
        linarith [htot, hbc, hnsq', hsqrt_bk, hrem]
      have hterm : ∀ n ∈ sqBlock k, (1 : ℝ) / (N / 2 ^ k : ℕ) ≤ (1 : ℝ) / n := by
        intro n hn
        have hnI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
        have hpos : (0 : ℝ) < n := by
          have : 0 < N / 2 ^ (k + 1) := by
            have : 1024 ≤ N := by omega
            exact Nat.div_pos (h2k_le.trans this) (by positivity)
          exact_mod_cast (show 0 < n by omega)
        exact one_div_le_one_div_of_le hpos (by exact_mod_cast hnI.2)
      calc (0.25 : ℝ)
          ≤ 0.505 * (((N / 2 ^ k : ℕ) : ℝ) / 2 - 1) / (N / 2 ^ k : ℕ) := by
              rw [le_div_iff₀ (by linarith)]; linarith [hbk_pos]
        _ ≤ ((sqBlock k).card : ℝ) / (N / 2 ^ k : ℕ) := by
              apply div_le_div_of_nonneg_right _ (by linarith)
              linarith [hsq_card, hlen_lo]
        _ = ∑ _n ∈ sqBlock k, (1 : ℝ) / (N / 2 ^ k : ℕ) := by simp [div_eq_mul_inv]
        _ ≤ ∑ n ∈ sqBlock k, (1 : ℝ) / n := sum_le_sum hterm
    set U := (range 10).biUnion sqBlock
    have hU_lo : (2.5 : ℝ) ≤ ∑ n ∈ U, (1 : ℝ) / n := by
      rw [Finset.sum_biUnion hdisj]
      calc (2.5 : ℝ) = ∑ _k ∈ range 10, (0.25 : ℝ) := by norm_num
        _ ≤ ∑ k ∈ range 10, ∑ n ∈ sqBlock k, (1 : ℝ) / n := sum_le_sum hblock_lo
    have hU_sub : U \ A ⊆ (Icc 1 N).filter fun n =>
        ¬ ((∀ p ∈ n.primeFactors, p ≤ SParam N) ∧ n.primeFactors.card ≤ BParam N) := by
      intro n hn
      have ⟨hU, hnotA⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hU
      have ⟨hnB, hsq⟩ := Finset.mem_filter.mp hnk
      have hnI := Finset.mem_Ioc.mp hnB
      have hk10 : k < 10 := Finset.mem_range.mp hk
      have hlo_n : N / 1024 ≤ n := by
        have h1 : 2 ^ (k + 1) ≤ 1024 := calc 2 ^ (k + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 1024 := by norm_num
        have h2 : N / 1024 ≤ N / 2 ^ (k + 1) := Nat.div_le_div_left h1 (by positivity)
        omega
      have hhi_n : n ≤ N := hnI.2.trans (Nat.div_le_self N _)
      have hI_n : n ∈ I := Finset.mem_Icc.mpr ⟨hlo_n, hhi_n⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi_n⟩, fun hp => ?_⟩
      exact hnotA (Finset.mem_filter.mpr ⟨hI_n, hsq, hp⟩)
    have hdrop : ∑ n ∈ U \ A, (1 : ℝ) / n ≤ 0.3 := by
      have hterm : ∀ n ∈ U \ A, (1 : ℝ) / n ≤ 1025 / (N : ℝ) := by
        intro n hn
        obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hn).1
        have hnI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hnk).1
        have hk10 : k < 10 := Finset.mem_range.mp hk
        have h1 : 2 ^ (k + 1) ≤ 1024 := calc 2 ^ (k + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 1024 := by norm_num
        have hlo_n : N / 1024 ≤ n := (Nat.div_le_div_left h1 (by positivity)).trans hnI.1.le
        have hlo_r : (N : ℝ) / 1025 ≤ (n : ℝ) := by
          rw [div_le_iff₀ (by norm_num)]
          have hdm : N < 1024 * (N / 1024 + 1) := by omega
          have hcast : (N : ℝ) < 1024 * ((N / 1024 : ℕ) + 1) := by exact_mod_cast hdm
          have hbig : (100000000 : ℝ) ≤ N := by exact_mod_cast hN
          have hn' : ((N / 1024 : ℕ) : ℝ) ≤ n := by exact_mod_cast hlo_n
          linarith
        calc (1 : ℝ) / n ≤ 1 / ((N : ℝ) / 1025) := one_div_le_one_div_of_le (by positivity) hlo_r
          _ = 1025 / N := by field_simp
      calc ∑ n ∈ U \ A, (1 : ℝ) / n
          ≤ ∑ _n ∈ U \ A, (1025 / (N : ℝ)) := sum_le_sum hterm
        _ = ((U \ A).card : ℝ) * (1025 / (N : ℝ)) := by simp
        _ ≤ (0.0002 * N) * (1025 / N) := by
              gcongr
              exact (Nat.cast_le.mpr (card_le_card hU_sub)).trans hbad
        _ = 0.205 := by field_simp; norm_num
        _ ≤ 0.3 := by norm_num
    have hsplit : ∑ n ∈ U, (1 : ℝ) / n ≤ recipSum A + ∑ n ∈ U \ A, (1 : ℝ) / n := by
      have hsub' : U ⊆ A ∪ (U \ A) := fun x hx =>
        if h : x ∈ A then Finset.mem_union_left _ h else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      calc ∑ n ∈ U, (1 : ℝ) / n
          ≤ ∑ n ∈ A ∪ (U \ A), (1 : ℝ) / n :=
              sum_le_sum_of_subset_of_nonneg hsub' fun _ _ _ => by positivity
        _ = recipSum A + ∑ n ∈ U \ A, (1 : ℝ) / n := by
              rw [recipSum, sum_union Finset.disjoint_sdiff]
    linarith [hU_lo, hdrop, hsplit]
  exact ⟨hA_card, hR_lo, hR_hi⟩

/-- Existence of an element of `smoothSet N S B` divisible by `d = q * t` with `N/2 < n`. -/
theorem eventually_exists_smooth_multiple :
    ∀ᶠ N : ℕ in atTop, ∀ q t : ℕ,
      q.Prime →
      Squarefree (q * t) →
      (∀ p ∈ t.primeFactors, 100 < p) →
      2 * KParam N ≤ q * t →
      q * t ≤ N / 10000 →
      (∀ p ∈ (q * t).primeFactors, p ≤ SParam N) →
      (q * t).primeFactors.card ≤ 5 →
      ∃ n ∈ smoothSet N (SParam N) (BParam N), q * t ∣ n ∧ N / 2 < n := by
  have hll_top : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_KParam_ge, eventually_ge_atTop (100000 : ℕ),
    hll_top.eventually (eventually_ge_atTop (10 : ℝ))] with N ⟨hK_lo, _, hlog6_S⟩ hN hll10
  intro q t hq hsq_d ht_gt100 hd_lo hd_hi hd_smooth hd_omega
  set d := q * t
  have hd_pos : 0 < d := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have : 0 < KParam N := by exact_mod_cast (lt_of_lt_of_le (by positivity) hK_lo : (0 : ℝ) < KParam N)
    omega
  set M := N / d
  have hM_ge : 10000 ≤ M := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
  have hM_le_S : M ≤ SParam N := by
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hMr : (M : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
    have hd_r : (N : ℝ) / (Real.log N) ^ 6 ≤ (d : ℝ) := by
      have : (2 : ℝ) * KParam N ≤ d := by exact_mod_cast hd_lo
      have heq : 2 * ((N : ℝ) / (2 * (Real.log N) ^ 6)) = (N : ℝ) / (Real.log N) ^ 6 := by ring
      linarith [hK_lo, heq]
    have hle : (N : ℝ) / d ≤ (Real.log N) ^ 6 := by
      rw [div_le_iff₀ (by exact_mod_cast hd_pos)]
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (Real.log N) ^ 6)).mp hd_r]
    exact_mod_cast (hMr.trans (hle.trans hlog6_S))
  set B' := BParam N - 5
  have hB_ge : (1000000 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ (BParam N : ℝ) := Nat.le_ceil _
  have hB'_pos : 0 < B' := by
    have : 100 ≤ BParam N := by exact_mod_cast (show (100 : ℝ) ≤ BParam N by linarith)
    omega
  have hB'_ge : (500000 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ (B' : ℝ) := by
    have hcast : (B' : ℝ) = (BParam N : ℝ) - 5 := by
      rw [Nat.cast_sub (by
        have : 100 ≤ BParam N := by exact_mod_cast (show (100 : ℝ) ≤ BParam N by linarith)
        omega)]; simp
    linarith [hB_ge, hll10]
  set J := Ioc (M / 2) M
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hJ_card : (M : ℝ) / 2 ≤ (J.card : ℝ) := by
    have h1 : J.card = M - M / 2 := by simp [J]
    rw [h1, Nat.cast_sub (Nat.div_le_self M 2)]
    have : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := Nat.cast_div_le
    linarith
  have hbad1 : (((J.filter fun m => q ∣ m ∨ ¬ Squarefree m).card : ℝ)) ≤
      0.73 * (J.card : ℝ) + Real.sqrt M + 1 := by
    have := card_dvd_or_nonSq_Ioc_le (M / 2) M q (Nat.div_le_self M 2) hq
    have hjc : ((M - M / 2 : ℕ) : ℝ) = (J.card : ℝ) := by simp [J]
    linarith
  have hbad2 : (((J.filter fun m => ∃ p ∈ t.primeFactors, p ∣ m).card : ℝ)) ≤
      0.05 * (J.card : ℝ) + 5 := by
    have hsub : (J.filter fun m => ∃ p ∈ t.primeFactors, p ∣ m) ⊆
        t.primeFactors.biUnion fun p => J.filter fun m => p ∣ m := by
      intro m hm
      have ⟨hmJ, p, hpt, hdvd⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_biUnion.mpr ⟨p, hpt, Finset.mem_filter.mpr ⟨hmJ, hdvd⟩⟩
    have ht_card : t.primeFactors.card ≤ 5 := by
      have ht_pos : t ≠ 0 := fun h => by simp [h, d] at hd_pos
      have hsub' : t.primeFactors ⊆ d.primeFactors := by
        intro p hp
        have := Nat.mem_primeFactors.mp hp
        exact Nat.mem_primeFactors.mpr ⟨this.1, dvd_mul_of_dvd_right this.2.1 q, hd_pos.ne'⟩
      exact (card_le_card hsub').trans hd_omega
    calc (((J.filter fun m => ∃ p ∈ t.primeFactors, p ∣ m).card : ℝ))
        ≤ ∑ p ∈ t.primeFactors, ((J.filter fun m => p ∣ m).card : ℝ) := by
            exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _p ∈ t.primeFactors, ((J.card : ℝ) / 100 + 1) := by
            apply sum_le_sum; intro p hp
            have h1 := card_dvd_Ioc_le (M / 2) M p (Nat.div_le_self M 2) (Nat.prime_of_mem_primeFactors hp).pos
            have hjc : ((M - M / 2 : ℕ) : ℝ) = (J.card : ℝ) := by simp [J]
            have hp100 : (100 : ℝ) ≤ p := by exact_mod_cast (ht_gt100 p hp).le
            have hdiv : (J.card : ℝ) / p ≤ (J.card : ℝ) / 100 :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hp100
            rw [hjc] at h1
            exact h1.trans (by linarith [hdiv])
      _ = (t.primeFactors.card : ℝ) * ((J.card : ℝ) / 100 + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * ((J.card : ℝ) / 100 + 1) := by
            gcongr; exact_mod_cast ht_card
      _ = 0.05 * (J.card : ℝ) + 5 := by ring
  have hbad3 : (((J.filter fun m => B' < m.primeFactors.card).card : ℝ)) ≤
      0.002 * (J.card : ℝ) := by
    have hsub : (J.filter fun m => B' < m.primeFactors.card) ⊆
        (Icc 1 M).filter fun m => B' < m.primeFactors.card := by
      intro m hm
      have ⟨hmJ, hom⟩ := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Ioc.mp hmJ
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmI.2⟩, hom⟩
    have h1 := card_manyOmega_le (show 3 ≤ M by omega) hB'_pos
    have hll_mono : Real.log (Real.log (M : ℝ)) ≤ Real.log (Real.log (N : ℝ)) := by
      have hMN : (M : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N d
      have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
      exact Real.log_le_log hlogM_pos (Real.log_le_log hM_pos hMN)
    have hfrac : (50 * Real.log (Real.log (M : ℝ)) + 100) / (B' : ℝ) ≤ 0.001 := by
      rw [div_le_iff₀ (by exact_mod_cast hB'_pos)]; linarith [hll_mono, hB'_ge, hll10]
    have hm_le : (((J.filter fun m => B' < m.primeFactors.card).card : ℝ)) ≤ 0.001 * M := by
      have h1' : (M : ℝ) * (50 * Real.log (Real.log (M : ℝ)) + 100) / (B' : ℝ) =
          (M : ℝ) * ((50 * Real.log (Real.log (M : ℝ)) + 100) / (B' : ℝ)) := by ring
      have hsub_le := (Nat.cast_le.mpr (card_le_card hsub)).trans h1
      exact hsub_le.trans (h1' ▸ by nlinarith [hfrac, hM_pos])
    linarith [hm_le, hJ_card]
  have hgood_nonempty : (J.filter fun m =>
      ¬ (q ∣ m ∨ ¬ Squarefree m) ∧ ¬ (∃ p ∈ t.primeFactors, p ∣ m) ∧ m.primeFactors.card ≤ B').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcov : J ⊆ (J.filter fun m => q ∣ m ∨ ¬ Squarefree m) ∪
        ((J.filter fun m => ∃ p ∈ t.primeFactors, p ∣ m) ∪
         (J.filter fun m => B' < m.primeFactors.card)) := by
      intro m hm
      by_cases h1 : q ∣ m ∨ ¬ Squarefree m
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1⟩)
      · by_cases h2 : ∃ p ∈ t.primeFactors, p ∣ m
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h2⟩))
        · by_cases h3 : B' < m.primeFactors.card
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h3⟩))
          · have : m ∈ J.filter fun m =>
                ¬ (q ∣ m ∨ ¬ Squarefree m) ∧ ¬ (∃ p ∈ t.primeFactors, p ∣ m) ∧ m.primeFactors.card ≤ B' :=
              Finset.mem_filter.mpr ⟨hm, h1, h2, by omega⟩
            simp [hemp] at this
    have hu : (J.card : ℝ) ≤
        ((J.filter fun m => q ∣ m ∨ ¬ Squarefree m).card : ℝ) +
        ((J.filter fun m => ∃ p ∈ t.primeFactors, p ∣ m).card : ℝ) +
        ((J.filter fun m => B' < m.primeFactors.card).card : ℝ) := by
      have := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      have : (J.card : ℝ) ≤ _ := Nat.cast_le.mpr this
      push_cast at this; linarith
    have hsqrtM : Real.sqrt (M : ℝ) ≤ 0.01 * M := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (10000 : ℝ) ≤ M := by exact_mod_cast hM_ge
      nlinarith
    linarith [hu, hbad1, hbad2, hbad3, hsqrtM, hJ_card, show (10000 : ℝ) ≤ M by exact_mod_cast hM_ge]
  obtain ⟨m, hm⟩ := hgood_nonempty
  have ⟨hmJ, h1, h2, hm_om⟩ := Finset.mem_filter.mp hm
  have hmI := Finset.mem_Ioc.mp hmJ
  have hm_pos : 0 < m := by omega
  have hqm_ndvd : ¬ q ∣ m := fun h => h1 (Or.inl h)
  have hsq_m : Squarefree m := by by_contra h; exact h1 (Or.inr h)
  have hcop : d.Coprime m := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_left m d)
    have hpd' : p ∣ q * t := hpd.trans (Nat.gcd_dvd_right m d)
    rcases hp.dvd_mul.mp hpd' with hpq | hpt
    · have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      subst this; exact hqm_ndvd hpm
    · have ht_ne : t ≠ 0 := fun h => by simp [h, d] at hd_pos
      exact h2 ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpt, ht_ne⟩, hpm⟩
  have hle_N : d * m ≤ N := (Nat.mul_le_mul_left d hmI.2).trans (Nat.mul_div_le N d)
  have hgt_half : N / 2 < d * m := by
    have hdm : N < d * (M + 1) := by
      have h := Nat.lt_div_mul_add (a := N) hd_pos
      change N < M * d + d at h
      rw [Nat.mul_add, mul_one, Nat.mul_comm d M]
      exact h
    have h2m : M + 1 ≤ 2 * m := by omega
    have hNlt : N < 2 * (d * m) := by nlinarith
    omega
  refine ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle_N⟩, ?_, ?_, ?_⟩,
    dvd_mul_right d m, hgt_half⟩
  · exact (Nat.squarefree_mul hcop).mpr ⟨hsq_d, hsq_m⟩
  · intro p hp
    rw [Nat.primeFactors_mul hd_pos.ne' hm_pos.ne', Finset.mem_union] at hp
    rcases hp with hpd | hpm
    · exact hd_smooth p hpd
    · exact ((Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hpm)).trans hmI.2).trans hM_le_S
  · rw [Nat.primeFactors_mul hd_pos.ne' hm_pos.ne']
    calc (d.primeFactors ∪ m.primeFactors).card
        ≤ d.primeFactors.card + m.primeFactors.card := card_union_le _ _
      _ ≤ 5 + B' := Nat.add_le_add hd_omega hm_om
      _ ≤ BParam N := by omega

end JSP000256
