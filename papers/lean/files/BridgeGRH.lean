-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Bridge: OpenAI's GRH implies the hypothesis `GRHAll` of `Miller.lean`

`Miller.lean` (built on the PNT+ project, Lean v4.36.0) proves Miller's theorem assuming
`GRHAll`. OpenAI proves GRH for primitive Dirichlet characters in their formalization (Lean
v4.34.1). This file, in OpenAI's environment, restates `GRHFor` and `GRHAll` verbatim from
`Miller.lean` and proves `GRHAll` from OpenAI's `generalized_riemann_hypothesis`. Both files
use only Mathlib's `DirichletCharacter.LFunction` and `IsPrimitive`.
-/

namespace BridgeGRH

/-- Verbatim from `Miller.lean`. -/
def GRHFor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2

/-- Verbatim from `Miller.lean`. -/
def GRHAll : Prop := ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ.IsPrimitive → GRHFor χ

private lemma trivialZeros_nonpos {q : ℕ} (χ : DirichletCharacter ℂ q) {z : ℤ}
    (hz : z ∈ OAI.NumberTheory.GRH.trivialZeros χ) : z ≤ 0 := by
  unfold OAI.NumberTheory.GRH.trivialZeros at hz
  split_ifs at hz <;> obtain ⟨n, rfl⟩ := hz <;> omega

/-- OpenAI's GRH gives `GRHAll`. -/
theorem grhAll : GRHAll := by
  intro m _ χ hχ ρ hρ h0 _
  apply OAI.NumberTheory.GRH.generalized_riemann_hypothesis m χ hχ ρ hρ
  rintro ⟨z, hz, rfl⟩
  have hz0 := trivialZeros_nonpos χ hz
  have hre : ((z : ℂ)).re = (z : ℝ) := by simp
  have : ((z : ℝ)) ≤ 0 := by exact_mod_cast hz0
  linarith

end BridgeGRH

#print axioms BridgeGRH.grhAll
