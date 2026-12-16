-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import Mathlib

/-!
# Kramers degeneracy

For an antiunitary `Θ` (a conjugate-linear isometry) with `Θ² = -1`, every `Θ`-invariant
subspace has even complex dimension. The proof: the form `ω(a, b) = ⟪Θ a, b⟫` is complex bilinear,
antisymmetric and nondegenerate on such a subspace, so its Gram matrix `M` in any basis is
invertible with `Mᵀ = -M`; then `det M = (-1)^n det M` forces `n` even.
-/

open scoped InnerProductSpace ComplexConjugate

namespace Physics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An antiunitary map reverses inner products: `⟪Θ x, Θ y⟫ = ⟪y, x⟫`. -/
theorem antiunitary_inner (Θ : H →ₗᵢ⋆[ℂ] H) (x y : H) : ⟪Θ x, Θ y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have hre : ∀ a b : H, (⟪Θ a, Θ b⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by
    intro a b
    have h1 := re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
      (𝕜 := ℂ) (Θ a) (Θ b)
    have h2 := re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
      (𝕜 := ℂ) a b
    rw [← map_add, LinearIsometry.norm_map, LinearIsometry.norm_map,
      LinearIsometry.norm_map] at h1
    simpa [← h2] using h1
  have him := hre x (Complex.I • y)
  rw [LinearIsometry.map_smulₛₗ, inner_smul_right, inner_smul_right] at him
  have hr := hre x y
  have hc : ⟪y, x⟫_ℂ = conj ⟪x, y⟫_ℂ := (inner_conj_symm y x).symm
  simp only [Complex.conj_I, Complex.mul_re, Complex.neg_re, Complex.I_re,
    Complex.neg_im, Complex.I_im] at him
  apply Complex.ext
  · rw [hc, Complex.conj_re]; exact hr
  · rw [hc, Complex.conj_im]; linarith

/-- With `Θ² = -1`, the bilinear form `⟪Θ a, b⟫` is antisymmetric. -/
theorem antiunitary_inner_antisymm (Θ : H →ₗᵢ⋆[ℂ] H) (hΘ : ∀ x, Θ (Θ x) = -x) (a c : H) :
    ⟪Θ a, c⟫_ℂ = -⟪Θ c, a⟫_ℂ := by
  have h := antiunitary_inner Θ c (Θ a)
  rw [hΘ, inner_neg_right] at h
  exact h.symm

/-- Every `Θ`-invariant subspace has even dimension, when `Θ` is antiunitary with `Θ² = -1`. -/
theorem even_finrank_of_antiunitary_invariant [FiniteDimensional ℂ H] (Θ : H →ₗᵢ⋆[ℂ] H)
    (hΘ : ∀ x, Θ (Θ x) = -x) (W : Submodule ℂ H) (hW : ∀ x ∈ W, Θ x ∈ W) :
    Even (Module.finrank ℂ W) := by
  classical
  set n := Module.finrank ℂ W with hn
  let b : Module.Basis (Fin n) ℂ W := Module.finBasis ℂ W
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ⟪Θ (b i : H), (b j : H)⟫_ℂ
  have hMt : M.transpose = -M := by
    ext i j
    simp [M, antiunitary_inner_antisymm Θ hΘ (b j : H) (b i : H)]
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    set y : W := ∑ j, v j • b j with hy
    have hyH : (y : H) = ∑ j, v j • (b j : H) := by simp [hy]
    let φ : W →ₗ[ℂ] ℂ :=
      { toFun := fun w => ⟪Θ (w : H), (y : H)⟫_ℂ
        map_add' := by intro w w'; simp
        map_smul' := by intro c w; simp [LinearIsometry.map_smulₛₗ, mul_comm] }
    have hφb : ∀ i, φ (b i) = 0 := by
      intro i
      have h := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at h
      show ⟪Θ (b i : H), (y : H)⟫_ℂ = 0
      rw [hyH, inner_sum]
      simpa [inner_smul_right, mul_comm] using h
    have hφ : φ = 0 := b.ext fun i => by rw [hφb i]; rfl
    have hyW : Θ (y : H) ∈ W := hW _ y.2
    have h1 : φ ⟨Θ y, hyW⟩ = 0 := by rw [hφ]; rfl
    have hy0 : (y : H) = 0 := by
      change ⟪Θ (Θ (y : H)), (y : H)⟫_ℂ = 0 at h1
      rwa [hΘ, inner_neg_left, neg_eq_zero, inner_self_eq_zero] at h1
    have hy0' : ∑ j, v j • b j = 0 := by
      rw [← hy]; exact Subtype.ext hy0
    exact hv0 (funext fun i => Fintype.linearIndependent_iff.mp b.linearIndependent v hy0' i)
  have h1 : (-M).det = M.det := by rw [← hMt, Matrix.det_transpose]
  rw [Matrix.det_neg, Fintype.card_fin] at h1
  have h2 : ((-1 : ℂ) ^ n) = 1 := mul_right_cancel₀ hdet (h1.trans (one_mul _).symm)
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h2

/-- **Kramers degeneracy.** Let `Θ` be antiunitary (a conjugate-linear isometry) with `Θ² = -1`,
as time reversal is for an odd number of spin-1/2 particles, and let `Hm` commute with `Θ`.
Then every eigenspace of `Hm` with a real eigenvalue has even complex dimension. -/
theorem kramers [FiniteDimensional ℂ H] (Θ : H →ₗᵢ⋆[ℂ] H) (hΘ : ∀ x, Θ (Θ x) = -x)
    (Hm : H →ₗ[ℂ] H) (hcomm : ∀ x, Θ (Hm x) = Hm (Θ x)) (E : ℝ) :
    Even (Module.finrank ℂ (Module.End.eigenspace Hm (E : ℂ))) := by
  apply even_finrank_of_antiunitary_invariant Θ hΘ
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  rw [← hcomm, hx, LinearIsometry.map_smulₛₗ, Complex.conj_ofReal]

/-- Corollary: a space carrying such a `Θ` has even dimension. -/
theorem finrank_even_of_antiunitary_sq_neg_one [FiniteDimensional ℂ H] (Θ : H →ₗᵢ⋆[ℂ] H)
    (hΘ : ∀ x, Θ (Θ x) = -x) : Even (Module.finrank ℂ H) := by
  have h := even_finrank_of_antiunitary_invariant Θ hΘ ⊤ fun x _ => Submodule.mem_top
  rwa [finrank_top] at h

end Physics

#print axioms Physics.kramers
#print axioms Physics.finrank_even_of_antiunitary_sq_neg_one
