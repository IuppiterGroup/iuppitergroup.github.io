-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
-- The definitions in namespace `OAI.Chk` are copied verbatim from openai/math,
-- lean/ComparatorChallenges/MatrixExponent.lean (Apache-2.0), to check statement fidelity.

import OAI.LinearAlgebra.SpectralBooks.ExactExponent

/-!
# Statement check for the 9/4 formalization

The definitions below are copied verbatim from the comparator challenge
`ComparatorChallenges/MatrixExponent.lean` into a fresh namespace `Chk`, built on the
solution's own circuit model (`Gate`, `Program`, `MatrixAlgorithm`, checked separately to be
identical to the challenge's). Each `example` then closes the challenge statement with
OpenAI's theorem. This typechecks only if the challenge definitions and the solution's
definitions agree up to unfolding.
-/

namespace OAI
namespace Chk

open OAI.MatrixMultiplication.Arithmetic MvPolynomial
open scoped BigOperators
noncomputable section

section

variable {F I R : Type*} [CommRing F]

/-- The polynomial produced at one gate from the polynomials in its registers. -/
def gatePolynomial (g : Gate F I R) (v : R → MvPolynomial I F) : MvPolynomial I F :=
  g.casesOn (fun c => C c) (fun i => X i)
    (fun i j => v i + v j) (fun i j => v i - v j) (fun i j => v i * v j)

/-- Formal polynomial in each register of a straight-line program. -/
def registerPolynomial : {r : ℕ} → Program F I r → Fin r → MvPolynomial I F
  | _, .nil => Fin.elim0
  | _, .step p g => Fin.cases (gatePolynomial g (registerPolynomial p)) (registerPolynomial p)

/-- Formal correctness in the paper, including over a finite ground field. -/
def FormalCorrect {a b c : ℕ} (P : MatrixAlgorithm F a b c) : Prop :=
  ∀ i k, registerPolynomial P.program (P.output i k) =
    ∑ j : Fin b, X (Sum.inl (i, j)) * X (Sum.inr (j, k))

end

/-- The integer wire dimension at scale `N` and weight `w`. -/
def wireDimension (N : ℕ) (w : ℝ) : ℕ := ⌈(N : ℝ) ^ w⌉₊

/-- Admissible exponents for the rounded rectangular formats, with positive slack. -/
def FormalAdmissibleExponent (F : Type*) [Field F] (w12 w23 w31 τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ P : MatrixAlgorithm F (wireDimension N w31) (wireDimension N w12) (wireDimension N w23),
      FormalCorrect P ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

/-- The arithmetic exponent in base size `N` at three prescribed wire weights. -/
def formalOmega (F : Type*) [Field F] (w12 w23 w31 : ℝ) : ℝ :=
  sInf {τ : ℝ | FormalAdmissibleExponent F w12 w23 w31 τ}


/-- The supremum of the weights in `[0, 1]` at which the cost exponent is two. -/
def dualExponent (ω : ℝ → ℝ) : ℝ :=
  sSup {t : ℝ | t ∈ Set.Icc 0 1 ∧ ω t = 2}

/-- The dual exponent for formal arithmetic matrix multiplication at weights `(1,1,t)`. -/
def formalAlpha (F : Type*) [Field F] : ℝ := dualExponent (formalOmega F 1 1)



end

/-! The challenge definitions above are textually identical to the solution's. Since the
elaborator does not unfold structural recursion on a variable, we prove the agreement. -/

local notation "SB.registerPolynomial" => OAI.LinearAlgebra.SpectralBooks.registerPolynomial

theorem reg_eq {F I : Type*} [CommRing F] :
    ∀ {r : ℕ} (p : Program F I r), registerPolynomial p = SB.registerPolynomial p
  | _, .nil => funext fun i => i.elim0
  | _, .step p g => by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · show gatePolynomial g (registerPolynomial p) =
          OAI.LinearAlgebra.SpectralBooks.gatePolynomial g (SB.registerPolynomial p)
        rw [reg_eq p]; rfl
      · show registerPolynomial p j = SB.registerPolynomial p j
        rw [reg_eq p]

theorem correct_iff {F : Type*} [Field F] {a b c : ℕ} (P : MatrixAlgorithm F a b c) :
    FormalCorrect P ↔ OAI.LinearAlgebra.SpectralBooks.FormalCorrect P := by
  unfold FormalCorrect OAI.LinearAlgebra.SpectralBooks.FormalCorrect
  simp only [reg_eq]

theorem omega_eq (F : Type*) [Field F] (a b c : ℝ) :
    formalOmega F a b c = OAI.LinearAlgebra.SpectralBooks.formalOmega F a b c := by
  unfold formalOmega OAI.LinearAlgebra.SpectralBooks.formalOmega FormalAdmissibleExponent
    OAI.LinearAlgebra.SpectralBooks.FormalAdmissibleExponent wireDimension
    OAI.LinearAlgebra.SpectralBooks.wireDimension
  simp only [correct_iff]

theorem alpha_eq (F : Type*) [Field F] :
    formalAlpha F = OAI.LinearAlgebra.SpectralBooks.formalAlpha F := by
  unfold formalAlpha OAI.LinearAlgebra.SpectralBooks.formalAlpha dualExponent
    OAI.LinearAlgebra.SpectralBooks.dualExponent
  rw [show formalOmega F 1 1 = OAI.LinearAlgebra.SpectralBooks.formalOmega F 1 1 from
    funext (omega_eq F 1 1)]

/-- The challenge's square statement, closed by OpenAI's theorem. -/
theorem challenge_square (F : Type*) [Field F] : formalOmega F 1 1 1 = (9 : ℝ) / 4 := by
  rw [omega_eq]; exact OAI.LinearAlgebra.SpectralBooks.square_exponent F

/-- The challenge's dual statement, closed by OpenAI's theorem. -/
theorem challenge_dual (F : Type*) [Field F] : formalAlpha F = (1 : ℝ) / 2 := by
  rw [alpha_eq]; exact OAI.LinearAlgebra.SpectralBooks.dual_exponent F

/-- The challenge's rectangular statement, closed by OpenAI's theorem. -/
theorem challenge_rectangular (F : Type*) [Field F] (a b c : ℝ) :
    formalOmega F a b c =
      let A := max a 0
      let B := max b 0
      let C := max c 0
      let x := max A (max B C)
      let z := min A (min B C)
      let y := A + B + C - x - z
      x + y + (max ((x + y) * z - x * y) 0) ^ 2 / (4 * x * y * z) := by
  rw [omega_eq]; exact OAI.LinearAlgebra.SpectralBooks.rectangular_exponent F a b c

end Chk
end OAI

#print axioms OAI.LinearAlgebra.SpectralBooks.square_exponent
#print axioms OAI.LinearAlgebra.SpectralBooks.dual_exponent
#print axioms OAI.LinearAlgebra.SpectralBooks.rectangular_exponent
#print axioms OAI.Chk.challenge_square
#print axioms OAI.Chk.challenge_dual
#print axioms OAI.Chk.challenge_rectangular
