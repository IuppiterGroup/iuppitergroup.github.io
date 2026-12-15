-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Corollaries of OpenAI's formal ERH, machine-checked

Short consequences proved on top of the theorems in
`OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures`, using Mathlib for the rest.
Logically they are easy; their point is that each is now a checked, unconditional statement
(conditional only on the soundness of the formalization they rest on).

* `riemannZeta_ne_zero_of_half_lt_re`: ζ(s) ≠ 0 whenever Re s > 1/2.
* `LFunction_ne_zero_of_half_lt_re`: L(s, χ) ≠ 0 whenever Re s > 1/2, for primitive χ.
* `no_siegel_zero`: no primitive Dirichlet L-function has a real zero in (1/2, 1).
* `dedekindZeta_no_real_zero`: no Dedekind zeta function has a real zero in (1/2, 1).
-/

namespace ERHCorollaries

open Complex

/-- The Riemann zeta function has no zeros with real part greater than `1/2`. -/
theorem riemannZeta_ne_zero_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  intro hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  have hre := OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis s hz
    (by
      rintro ⟨n, rfl⟩
      have : ((-2 * ((n : ℂ) + 1)) : ℂ).re = -2 * ((n : ℝ) + 1) := by simp
      rw [this] at hs
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith)
    (by rintro rfl; simp at h1)
  linarith

/-- Trivial zeros of a Dirichlet L-function are non-positive integers. -/
private lemma trivialZeros_nonpos {q : ℕ} (χ : DirichletCharacter ℂ q) {z : ℤ}
    (hz : z ∈ OAI.NumberTheory.GRH.trivialZeros χ) : z ≤ 0 := by
  unfold OAI.NumberTheory.GRH.trivialZeros at hz
  split_ifs at hz <;> obtain ⟨n, rfl⟩ := hz <;> omega

/-- A primitive Dirichlet L-function has no zeros with real part greater than `1/2`. -/
theorem LFunction_ne_zero_of_half_lt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 / 2 < s.re) : χ.LFunction s ≠ 0 := by
  intro hz
  by_cases h1 : 1 ≤ s.re
  · by_cases hs1 : s = 1
    · -- `s = 1`: if `χ = 1` then primitivity forces `q = 1`, and `L = ζ` with `ζ 1 ≠ 0`.
      subst hs1
      by_cases hχ1 : χ = 1
      · subst hχ1
        have hq : q = 1 := by
          rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hχ
          exact hχ.symm
        subst hq
        rw [DirichletCharacter.LFunction_modOne_eq] at hz
        exact riemannZeta_one_ne_zero hz
      · exact χ.LFunction_ne_zero_of_one_le_re (.inl hχ1) h1 hz
    · exact χ.LFunction_ne_zero_of_one_le_re (.inr hs1) h1 hz
  have hre := OAI.NumberTheory.GRH.generalized_riemann_hypothesis q χ hχ s hz (by
    rintro ⟨z, hz', rfl⟩
    have hz0 := trivialZeros_nonpos χ hz'
    have : ((z : ℂ)).re = (z : ℝ) := by simp
    rw [this] at hs
    have : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
    linarith)
  linarith

/-- **No Landau–Siegel zeros.** A primitive Dirichlet L-function has no real zero in
`(1/2, 1)`. -/
theorem no_siegel_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {σ : ℝ} (h0 : 1 / 2 < σ) : χ.LFunction σ ≠ 0 :=
  LFunction_ne_zero_of_half_lt_re χ hχ (by simpa using h0)

/-- **No real zeros of Dedekind zeta functions in `(1/2, 1)`.** For every number field `K`
and every analytic continuation `Z` of its Dedekind zeta function, `Z σ ≠ 0` for real
`1/2 < σ < 1`. -/
theorem dedekindZeta_no_real_zero (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ)
    (hZ : OAI.NumberTheory.ERH.IsDedekindZeta K Z) {σ : ℝ} (h0 : 1 / 2 < σ) (h1 : σ < 1) :
    Z σ ≠ 0 := by
  intro hz
  have := OAI.NumberTheory.ERH.extended_riemann_hypothesis K Z hZ σ
    (by simp; linarith) (by simpa using h1) hz
  simp at this
  linarith

end ERHCorollaries

#print axioms ERHCorollaries.riemannZeta_ne_zero_of_half_lt_re
#print axioms ERHCorollaries.LFunction_ne_zero_of_half_lt_re
#print axioms ERHCorollaries.no_siegel_zero
#print axioms ERHCorollaries.dedekindZeta_no_real_zero
