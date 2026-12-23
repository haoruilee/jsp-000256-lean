module
/-
Copyright 2026 The Formal Conjectures Authors (statement); haoruilee (packaging).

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
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Challenge Statement — JSP-000256 (Erdős Problem #305)

Pure-Mathlib statement verbatim matching `FormalConjectures/ErdosProblems/305.lean`:
Bleicher–Erdős / Yokota upper bound `D(b) ≤ C * b * (log b)^(1 + o(1))`.
-/

open Filter Real

namespace Erdos305

/-- `D a b` is the minimal value of `n_k` such that there exist integers
`1 ≤ n_1 < ⋯ < n_k` with `a / b = 1 / n_1 + ⋯ + 1 / n_k`. -/
noncomputable def D (a b : ℕ) : ℕ :=
  sInf {B | ∃ E : Finset ℕ, 0 ∉ E ∧ (∀ n ∈ E, n ≤ B) ∧
    ∑ n ∈ E, (1 : ℚ) / n = a / b}

/-- `Dmax b = max_{1 ≤ a < b} D a b`. -/
noncomputable def Dmax (b : ℕ) : ℕ := (Finset.Ico 1 b).sup fun a ↦ D a b

/-- Erdős Problem #305 (solved by Yokota 1988):
`D(b) ≪ b (log b)^{1 + o(1)}`. -/
theorem erdos_305 : ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
      (Dmax b : ℝ) ≤ C * b * (log b) ^ (1 + δ b) := by
  sorry

end Erdos305
