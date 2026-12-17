/-
Copyright 2026 luppiter Group LLC. Prepared with Claude.
Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

Strassen's asymptotic rank conjecture for tight tensors is false.

Strassen (1994, "Algebra and complexity", Conjecture 5.3) conjectured that a tight tensor has
asymptotic rank no larger than its dimensions: a concise tight tensor in F^m ⊗ F^m ⊗ F^m should
have asymptotic rank m. The matrix multiplication tensor T_n is concise and tight, with legs of
dimension n², and its asymptotic rank is n^ω. So the conjecture implies ω = 2.

OpenAI's formalization (openai/math, `OAI.LinearAlgebra.SpectralBooks`) proves that over every field
the asymptotic rank of T_n is n ^ formalOmega F 1 1 1 and that formalOmega F 1 1 1 = 9/4. We check
that T_2 is tight and concise in Strassen's sense and conclude: over every field, T_2 is a concise
tight tensor in F^4 ⊗ F^4 ⊗ F^4 with asymptotic rank 2^(9/4) ≈ 4.76 > 4.

The refutation is a remark in OpenAI's paper (§2.4); this file is the machine-checked record.
-/
import OAI.LinearAlgebra.SpectralBooks.ExactExponent
import OAI.LinearAlgebra.SpectralBooks.SquareExponent

namespace IuppiterGroup.StrassenTight

open OAI.LinearAlgebra.SpectralBooks OAI.MatrixMultiplication.Foundation

variable {F : Type*} [Field F]

/-- Strassen's tightness, in the given coordinates: injective integer weights on the three index
sets whose sum vanishes on the support. A tensor is tight in Strassen's sense when it has such
coordinates, so a counterexample here is a counterexample to his conjecture. -/
def Tight {X Y Z : Type*} (T : X → Y → Z → F) : Prop :=
  ∃ (α : X → ℤ) (β : Y → ℤ) (γ : Z → ℤ),
    Function.Injective α ∧ Function.Injective β ∧ Function.Injective γ ∧
      ∀ x y z, T x y z ≠ 0 → α x + β y + γ z = 0

/-- Concise: on each leg the slices are linearly independent, so no leg can be restricted to a
proper subspace. -/
def Concise {X Y Z : Type*} (T : X → Y → Z → F) : Prop :=
  LinearIndependent F (fun x : X => fun p : Y × Z => T x p.1 p.2) ∧
  LinearIndependent F (fun y : Y => fun p : Z × X => T p.2 y p.1) ∧
  LinearIndependent F (fun z : Z => fun p : X × Y => T p.1 p.2 z)

/-- Strassen's asymptotic rank conjecture for tight tensors: a concise tight tensor has asymptotic
rank at most the largest of its three dimensions. (Asymptotic rank is OpenAI's `asymptoticRank`,
the infimum of `tensorRank (T^{⊗k}) ^ (1/k)`.) -/
def StrassenTightConjecture (F : Type*) [Field F] : Prop :=
  ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → F),
    Tight T → Concise T →
      asymptoticRank T ≤ (max (Fintype.card X) (max (Fintype.card Y) (Fintype.card Z)) : ℝ)

/-- A family of functions with a dual family of points is linearly independent. -/
theorem linearIndependent_of_points {ι P : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → P → F) (p : ι → P) (h : ∀ i j, v j (p i) = if j = i then 1 else 0) :
    LinearIndependent F v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrFun hg (p i)
  simpa [Finset.sum_apply, h] using this

/-- `T_2` is tight: the weights `4a + b`, `2c - b`, `-(2c + 4a)` on the coordinates
`(a, b)`, `(b, c)`, `(c, a)` of the support `e_{ab} ⊗ e_{bc} ⊗ e_{ca}` are injective and sum
to zero. -/
theorem matrixTensor_two_tight : Tight (matrixTensor F 2 2 2) := by
  refine ⟨fun x => 4 * (x.1 : ℤ) + (x.2 : ℤ), fun y => 2 * (y.2 : ℤ) - (y.1 : ℤ),
    fun z => -(2 * (z.1 : ℤ) + 4 * (z.2 : ℤ)), by decide, by decide, by decide, ?_⟩
  rintro ⟨a, b⟩ ⟨b', c⟩ ⟨c', a'⟩ h
  simp only [matrixTensor, Tensor.matrixCoefficients, ne_eq, ite_eq_right_iff, one_ne_zero,
    imp_false, not_not] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  ring

/-- `T_n` is concise for every `n`: distinct slices have disjoint supports. -/
theorem matrixTensor_concise (n : ℕ) [NeZero n] : Concise (matrixTensor F n n n) := by
  refine ⟨?_, ?_, ?_⟩
  · refine linearIndependent_of_points _ (fun x => ((x.2, 0), (0, x.1))) ?_
    rintro ⟨a, b⟩ ⟨a', b'⟩
    simp only [matrixTensor, Tensor.matrixCoefficients, Prod.ext_iff]
    split_ifs <;> simp_all
  · refine linearIndependent_of_points _ (fun y => ((y.2, 0), (0, y.1))) ?_
    rintro ⟨b, c⟩ ⟨b', c'⟩
    simp only [matrixTensor, Tensor.matrixCoefficients, Prod.ext_iff]
    split_ifs <;> simp_all
  · refine linearIndependent_of_points _ (fun z => ((z.2, 0), (0, z.1))) ?_
    rintro ⟨c, a⟩ ⟨c', a'⟩
    simp only [matrixTensor, Tensor.matrixCoefficients, Prod.ext_iff]
    split_ifs <;> simp_all

/-- Over every field, the asymptotic rank of `T_2` is `2 ^ (9/4)`. -/
theorem asymptoticRank_matrixTensor_two :
    asymptoticRank (matrixTensor F 2 2 2) = (2 : ℝ) ^ ((9 : ℝ) / 4) := by
  rw [square_asymptoticRank_eq_rpow_formalOmega F (le_refl 2), square_exponent]
  norm_num

/-- **Strassen's asymptotic rank conjecture for tight tensors is false over every field.**
The counterexample is the 2 × 2 matrix multiplication tensor in `F^4 ⊗ F^4 ⊗ F^4`. -/
theorem not_strassenTightConjecture (F : Type*) [Field F] : ¬ StrassenTightConjecture F := by
  intro h
  have h₁ := h (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) (matrixTensor F 2 2 2)
    matrixTensor_two_tight (matrixTensor_concise 2)
  rw [asymptoticRank_matrixTensor_two] at h₁
  simp only [Fintype.card_prod, Fintype.card_fin, max_self] at h₁
  have h₂ : (4 : ℝ) < (2 : ℝ) ^ ((9 : ℝ) / 4) := by
    have : (2 : ℝ) ^ (2 : ℝ) < (2 : ℝ) ^ ((9 : ℝ) / 4) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  norm_num at h₁
  linarith

end IuppiterGroup.StrassenTight

#print axioms IuppiterGroup.StrassenTight.matrixTensor_two_tight
#print axioms IuppiterGroup.StrassenTight.matrixTensor_concise
#print axioms IuppiterGroup.StrassenTight.asymptoticRank_matrixTensor_two
#print axioms IuppiterGroup.StrassenTight.not_strassenTightConjecture
