-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Independent statement check for OpenAI's ERH formalization

Each `example` restates a headline result using only Mathlib definitions (no OAI
definitions), and closes it with OpenAI's theorem. If a definition in the formalization
were weaker than its name suggests, these would fail to typecheck. The `#print axioms`
lines show every axiom the proofs depend on.
-/

open NumberField

-- 1. The Riemann hypothesis, in Mathlib's own formulation.
example : RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

-- 2. ERH, stated with Mathlib's `NumberField.dedekindZeta` only.
example : ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ),
    DifferentiableOn ℂ Z {1}ᶜ → (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2 :=
  fun K _ _ Z hd he s h0 h1 hz =>
    OAI.NumberTheory.ERH.extended_riemann_hypothesis K Z ⟨hd, he⟩ s h0 h1 hz

-- 3. The continuation exists, so statement 2 is not vacuous: for every number field there is
--    an entire g with g = (s - 1) ζ_K on Re s > 1 and all strip zeros on the line.
example : ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) := by
  intro K _ _
  obtain ⟨g, hg, -, he, hl⟩ :=
    OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine K
  exact ⟨g, hg, he, hl⟩

-- 4. GRH for primitive Dirichlet characters, with the trivial zeros written out by hand.
example (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : ℂ)
    (hs : χ.LFunction s = 0)
    (hnt : ∀ n : ℕ, (q = 1 → s ≠ -2 * ((n : ℂ) + 1)) ∧
      (q ≠ 1 → χ.Odd → s ≠ -2 * (n : ℂ) - 1) ∧ (q ≠ 1 → ¬ χ.Odd → s ≠ -2 * (n : ℂ))) :
    s.re = 1 / 2 := by
  apply OAI.NumberTheory.GRH.generalized_riemann_hypothesis q χ hχ s hs
  rintro ⟨z, hz, hzs⟩
  simp only [OAI.NumberTheory.GRH.trivialZeros] at hz
  split_ifs at hz with h1 h2
  · obtain ⟨n, rfl⟩ := hz
    exact (hnt n).1 h1 (by rw [← hzs]; push_cast; ring)
  · obtain ⟨n, rfl⟩ := hz
    exact (hnt n).2.1 h1 h2 (by rw [← hzs]; push_cast; ring)
  · obtain ⟨n, rfl⟩ := hz
    exact (hnt n).2.2 h1 h2 (by rw [← hzs]; push_cast; ring)

#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis
#print axioms OAI.NumberTheory.GRH.generalized_riemann_hypothesis
#print axioms OAI.NumberTheory.ERH.extended_riemann_hypothesis
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction
