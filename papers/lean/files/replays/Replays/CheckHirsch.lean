-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
-- The definitions in namespace `OAI.Chk.Hirsch` are copied from openai/math,
-- lean/ComparatorChallenges/Hirsch.lean (Apache-2.0), to check statement fidelity.

import OAI.Geometry.Hirsch.Main

/-!
# Statement check for the Hirsch formalization

The definitions below are copied from the comparator challenge
`ComparatorChallenges/Hirsch.lean` into a fresh namespace `OAI.Chk.Hirsch`. The challenge's
structures (`IsFace`, `System`, `Polytope`, `Polytope.Objective`, `Example`) are nominal types,
so they are taken from the solution; `tools/Compare.lean` checks separately that they are
identical declarations. Field projections written with dot notation in the challenge
(`poly.dimension`, `poly.dist`, ...) are written as applications of the copied functions.

Each `example` closes the challenge statement, phrased with the copied definitions, by
OpenAI's theorem. This typechecks only if the copied definitions and the solution's agree.
-/

namespace OAI.Chk.Hirsch

open Set Filter Module
open OAI.Geometry.Hirsch (IsFace System Polytope Example)

noncomputable section

section Faces

variable {Space : Type} [AddCommGroup Space] [Module ℝ Space]

def dim (face : Set Space) : ℕ := finrank ℝ (vectorSpan ℝ face)

def facets (body : Set Space) : Set (Set Space) :=
  {face | IsFace body face ∧ face.Nonempty ∧ dim face + 1 = dim body}

def Simple (body : Set Space) : Prop :=
  ∀ point ∈ body.extremePoints ℝ, {face ∈ facets body | point ∈ face}.ncard = dim body

/-- `System.body` of the challenge. -/
def sysBody {Row : Type} (sys : System Space Row) : Set Space :=
  {point | ∀ row, sys.rhs row ≤ sys.normal row point}

end Faces

section Graph

variable {Space Row : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space]

abbrev Vertex (body : Set Space) := ↥(body.extremePoints ℝ)

def graph (body : Set Space) (moves : ℕ) : SimpleGraph (Vertex body) where
  Adj first last := first ≠ last ∧ ∃ face, IsFace body face ∧ dim face ≤ moves ∧
    first.val ∈ face ∧ last.val ∈ face
  symm := ⟨by rintro _ _ ⟨hn, face, hf, hd, hx, hy⟩; exact ⟨hn.symm, face, hf, hd, hy, hx⟩⟩
  loopless := ⟨fun _ hh => hh.1 rfl⟩

end Graph

/-! The `Polytope` namespace of the challenge. -/
abbrev body (poly : Polytope) := sysBody poly.sys
abbrev V (poly : Polytope) := Vertex (body poly)
def dimension (poly : Polytope) := dim (body poly)
def facetCount (poly : Polytope) := (facets (body poly)).ncard
abbrev dist (poly : Polytope) (moves : ℕ) := (graph (body poly) moves).dist

def gap {poly : Polytope} (obj : poly.Objective) (first last : poly.V) : ℝ :=
  |obj.lin first.val - obj.lin last.val| / (obj.lin obj.high.val - obj.lin obj.low.val)

def Subpolynomial (seq : ℕ → ℕ) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∀ᶠ n : ℕ in atTop, (seq n : ℝ) ≤ (n : ℝ) ^ eps

def Superpolynomial (seq : ℕ → ℕ) : Prop :=
  ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ exponent ≤ (seq n : ℝ)

/-! The challenge statements, closed by the solution's theorems. -/

example :
  ∀ moves : ℕ → ℕ, (∀ n, 0 < moves n) → Subpolynomial moves →
    ∃ family : ℕ → Example,
      (∀ᶠ n in atTop, let poly := (family n).poly
        Simple (body poly) ∧ (graph (body poly) 1).Connected ∧ facetCount poly = n) ∧
      Subpolynomial (fun n => dimension (family n).poly) ∧
      Superpolynomial (fun n => dist (family n).poly (moves n)
        (family n).obj.high (family n).obj.low) ∧
      ∀ alpha : ℝ, 0 < alpha → alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ first last : V (family n).poly, (n : ℝ) ^ (-alpha) ≤ gap (family n).obj first last →
          (n : ℝ) ^ exponent ≤ dist (family n).poly (moves n) first last :=
  OAI.Geometry.Hirsch.main

example (moves : ℕ → ℕ) (positive : ∀ n, 0 < moves n) (sub : Subpolynomial moves) :
    ∃ family : ℕ → Example,
      (∀ᶠ n in atTop, let poly := (family n).poly
        Simple (body poly) ∧ (graph (body poly) 1).Connected ∧ facetCount poly = n) ∧
      Subpolynomial (fun n => dimension (family n).poly) ∧
      Superpolynomial (fun n => (graph (body (family n).poly) (moves n)).diam) ∧
      ∀ alpha : ℝ, 0 < alpha → alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ first last : V (family n).poly, (n : ℝ)^(-alpha) ≤ gap (family n).obj first last →
          (n : ℝ)^exponent ≤ dist (family n).poly (moves n) first last :=
  OAI.Geometry.Hirsch.theorem_1_1 moves positive sub

example :
    ∃ family : ℕ → Polytope,
      (∀ᶠ n in atTop, Simple (body (family n)) ∧ (graph (body (family n)) 1).Connected ∧
        facetCount (family n) = n) ∧
      Subpolynomial (fun n => dimension (family n)) ∧
      Superpolynomial (fun n => (graph (body (family n)) 1).diam) :=
  OAI.Geometry.Hirsch.superpolynomial_graph_diameter

example :
    ∃ family : ℕ → Polytope,
      (∀ᶠ n in atTop, Simple (body (family n)) ∧ (graph (body (family n)) 1).Connected ∧
        facetCount (family n) = n) ∧
      Subpolynomial (fun n => dimension (family n)) ∧
      ∀ p : Polynomial ℝ, ∀ᶠ n : ℕ in atTop, p.eval (n : ℝ) < (graph (body (family n)) 1).diam :=
  OAI.Geometry.Hirsch.graph_diameter_beats_polynomials

example :
  ¬ (∃ coeff power : ℕ, ∀ poly : Polytope, Simple (body poly) → (graph (body poly) 1).Connected →
    ∀ first last : V poly, dist poly 1 first last ≤ coeff * (facetCount poly + 1) ^ power) :=
  OAI.Geometry.Hirsch.not_polynomialHirsch

example :
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ c delta : ℝ, 0 < c ∧ 0 < delta ∧
    ∃ threshold : ℕ, ∀ d excess : ℕ, threshold ≤ min d excess →
      ∃ poly : Polytope, Simple (body poly) ∧ (graph (body poly) 1).Connected ∧
        dimension poly = d ∧ facetCount poly = d + excess ∧
        ∃ first last : V poly,
          c * excess * min ((excess : ℝ) ^ a) ((d : ℝ) ^ b) ≤
            dist poly ⌊((min d excess : ℕ) : ℝ) ^ delta⌋₊ first last :=
  OAI.Geometry.Hirsch.theorem_1_2

end

end OAI.Chk.Hirsch

/-! Axioms of the six theorems named in `ComparatorChallenges/Hirsch.json`. -/
#print axioms OAI.Geometry.Hirsch.main
#print axioms OAI.Geometry.Hirsch.theorem_1_1
#print axioms OAI.Geometry.Hirsch.superpolynomial_graph_diameter
#print axioms OAI.Geometry.Hirsch.graph_diameter_beats_polynomials
#print axioms OAI.Geometry.Hirsch.not_polynomialHirsch
#print axioms OAI.Geometry.Hirsch.theorem_1_2
