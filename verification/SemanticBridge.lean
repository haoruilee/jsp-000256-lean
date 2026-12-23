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
public import JSP000256.Main

@[expose] public section

/-!
# Semantic Bridge & Axiom Audit for JSP-000256 (Erdős Problem #305)

Restates the verbatim `FormalConjectures/ErdosProblems/305.lean` target and
verifies it is closed directly by `JSP000256.erdos_305_proof`.
-/

open Filter Real

namespace JSP000256.Bridge

theorem fc_erdos_305_bridge :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
        (JSP000256.Dmax b : ℝ) ≤ C * b * (log b) ^ (1 + δ b) :=
  JSP000256.erdos_305_proof

end JSP000256.Bridge
