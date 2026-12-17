-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import OAI.NumberTheory.Vojta.Main

/-!
# The TruncatedVojta side conditions follow from its geometric hypotheses (via OpenAI's own `Setup` theorem)

The Comparator challenge `TruncatedVojta` lists only `truncated_height_inequality`,
`height_bound_on_open` and `strong_bombieri_lang`. Nothing in those statements says that
`slopeThreshold π D H > 0`, that `E π D` is a proper closed set, or that Weil heights exist.
OpenAI's solution library, however, also proves the public theorem
`OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup : Setup`, phrased in the *same*
definitions as the challenge (`Statements.lean`), which Comparator does not check.
We compile that library from source here and derive, in the challenge vocabulary:

* `slopeThreshold_pos`: under the hypotheses of `height_bound_on_open` (minus `c`, `M`, `r`, `h_H`),
  `0 < slopeThreshold π D H`. So the hypothesis `0 < c < slopeThreshold π D H` is satisfiable
  whenever the geometric hypotheses are.
* `heightBound_side_hyps`: for the same data a valid `c`, a Weil height `h_H` and a counting model
  all exist.
* `E_closed_ne_univ`: under the hypotheses of `strong_bombieri_lang`, `E π D` is closed and is not
  all of `X`.
* `weil_heights_exist`, `fieldOfDefinition_unique`: under the hypotheses of
  `truncated_height_inequality`, Weil heights for `logCanonicalBundle π D` and for `A` exist and
  every algebraic point has exactly one `FieldOfDefinition`.

`#print axioms` at the end. The remaining unverified input is that some scheme satisfies the
geometric hypotheses at all (e.g. a curve of genus ≥ 2, or `ℙ¹` minus three points); this is
standard mathematics but is not constructed in Lean here.
-/

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

open CategoryTheory AlgebraicGeometry

namespace AuditVojtaLib

open OAI.NumberTheory.Vojta

/-- The slope threshold of Theorem B is positive for every datum satisfying Theorem B's
geometric hypotheses. -/
theorem slopeThreshold_pos {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K)
    (hp : Projective π) [GeometricallyIntegral π] (hd : 0 < topologicalKrullDim X)
    (D : Set X) (hD : IsClosed D) (hne : D ≠ Set.univ) (hpair : Pair π D)
    (H : X.Modules) (hl : IsLine H) (ha : Ample H) :
    0 < slopeThreshold π D H :=
  ((((geometric_and_arithmetic_setup.projective π hp).geometric D hD hne).pair hpair).tau_valid
    H hl ha hd).pos

/-- All non-geometric hypotheses of `height_bound_on_open` can be met. -/
theorem heightBound_side_hyps {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K)
    (hp : Projective π) [GeometricallyIntegral π] (hd : 0 < topologicalKrullDim X)
    (D : Set X) (hD : IsClosed D) (hne : D ≠ Set.univ) (hpair : Pair π D)
    (H : X.Modules) (hl : IsLine H) (ha : Ample H) :
    (∃ c : ℝ, 0 < c ∧ c < slopeThreshold π D H) ∧
      (∃ h_H : AlgPt π → ℝ, Weil H h_H) ∧ Nonempty (CountingModel π) := by
  have hpos := slopeThreshold_pos X π hp hd D hD hne hpair H hl ha
  have : IsProper π := (geometric_and_arithmetic_setup.projective π hp).proper
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  refine ⟨⟨slopeThreshold π D H / 2, by linarith, by linarith⟩, ?_, ?_⟩
  · exact ((geometric_and_arithmetic_setup.arithmetic π).weil H hl).height
  · obtain ⟨M, -⟩ := (geometric_and_arithmetic_setup.arithmetic π).model ∅
    exact ⟨M⟩

/-- The exceptional locus of Theorem C is a proper closed subset. -/
theorem E_closed_ne_univ {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ sp K) [GeometricallyIntegral π] (hp : Projective π)
    (D : Set X) (hD : IsClosed D) (hne : D ≠ Set.univ) (hpair : Pair π D) :
    IsClosed (E π D) ∧ E π D ≠ Set.univ :=
  let P := ((geometric_and_arithmetic_setup.projective π hp).geometric D hD hne).pair hpair
  ⟨P.closed, P.ne_univ⟩

/-- Under Theorem A's hypotheses the log canonical bundle is a line bundle and Weil heights for
it and for `A` exist, so the implication `Weil … → Weil … → …` is not vacuous. -/
theorem weil_heights_exist {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (hD : HasNormalCrossings D)
    (A : X.Modules) (hA : IsLine A) :
    IsLine (logCanonicalBundle π D) ∧
      (∃ h_KD : AlgPt π → ℝ, Weil (logCanonicalBundle π D) h_KD) ∧
      (∃ h_A : AlgPt π → ℝ, Weil A h_A) := by
  have hc := (((geometric_and_arithmetic_setup.variety π).log inferInstance).canonical D hD).1
  exact ⟨hc, ((geometric_and_arithmetic_setup.arithmetic π).weil _ hc).height,
    ((geometric_and_arithmetic_setup.arithmetic π).weil A hA).height⟩

/-- Every algebraic point has exactly one `FieldOfDefinition`, so `∀ P : FieldOfDefinition x`
in the conclusions is not vacuous. -/
theorem fieldOfDefinition_unique {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} (π : X ⟶ sp K) [IsProper π] [IsIntegral X] (x : AlgPt π) :
    Nonempty (FieldOfDefinition x) ∧ Subsingleton (FieldOfDefinition x) :=
  (geometric_and_arithmetic_setup.arithmetic π).pointField x

end AuditVojtaLib

#print axioms OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup
#print axioms OAI.NumberTheory.Vojta.truncated_height_inequality
#print axioms OAI.NumberTheory.Vojta.height_bound_on_open
#print axioms OAI.NumberTheory.Vojta.strong_bombieri_lang
#print axioms AuditVojtaLib.slopeThreshold_pos
#print axioms AuditVojtaLib.heightBound_side_hyps
#print axioms AuditVojtaLib.E_closed_ne_univ
#print axioms AuditVojtaLib.weil_heights_exist
#print axioms AuditVojtaLib.fieldOfDefinition_unique
