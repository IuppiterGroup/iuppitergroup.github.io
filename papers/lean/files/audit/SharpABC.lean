-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
-- Contains material copied from Formal Conjectures (ClassicalABC.lean, including
-- abc.variants.lt_constant_mul): Copyright 2025 The Formal Conjectures Authors, Apache-2.0.

import Mathlib

/-!
# Audit of `SharpHigherABC.sharp_higher_abc`: it implies the classical abc conjecture

The definitions are verbatim copies of `lean/ComparatorChallenges/SharpHigherABC.lean`
(openai/math), with the namespace changed. `SharpStmt` is the theorem statement, copied verbatim
as a `Prop`. `ConstMulStmt` is a verbatim copy of formal-conjectures'
`abc.variants.lt_constant_mul` (as in `ClassicalABC.lean`).

Main result: `sharp_imp_constMul : SharpStmt → ConstMulStmt`. Specializing to `n = 2`
(where the statement forces `P = 1`), `F = E = ℚ` and the tuple `(a, b, -(a+b))`:
* `tupleHeight_triple`: the tuple height is exactly `log c` (Mathlib's height over `ℚ`);
* `radical_triple_le`: the custom `radical` is at most `log rad(abc)`;
* `finrank_ratioField_rat`: the degree hypothesis holds with `b = 1`;
* `charge ℚ ℚ` and `cost 1 ℚ` are fixed real numbers (`cost_rat`: `cost u ℚ = 1`),
  absorbed into the constant.
So `sharp_higher_abc` is not vacuous: it is at least as strong as abc. Together with
`Audit/ABC.lean` (`constMul_iff_abc`) it implies the finiteness form `abc`.

Sanity lemmas: `normalizedLogDiscriminant_rat`, `cost_rat`, `one_le_cost` (the base-field cost is
at least 1 for every number field, so the error term never degenerates).
-/

noncomputable section

namespace Audit.Sharp

open NumberField IsDedekindDomain

/-! ## Verbatim copies (SharpHigherABC.lean) -/

def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

/-- Base-field cost Bᵤ(F). -/
def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

/-- Relative ramification T(E/F). -/
def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

section
variable {ι E : Type} [Field E] [NumberField E]

/-- Absolute logarithmic projective height of a tuple. -/
def tupleHeight (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

open Classical in
/-- The logarithmic radical. -/
def radical (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E
end

/-- Field generated over F by the ratios of coordinates. -/
def ratioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E] (a : ι → E) :
    IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

/-- Statement of `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`, verbatim. -/
def SharpStmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n+1) → E),
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F

/-! ## Verbatim copy of the classical statement (formal-conjectures / ClassicalABC.lean) -/

/-- The integer radical (ClassicalABC.lean). -/
def natRad (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Statement of `abc.variants.lt_constant_mul`, verbatim (with `radical` renamed `natRad`). -/
def ConstMulStmt : Prop := ∀ (ε : ℝ) (_hε : 0 < ε), ∃ K : ℝ,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (natRad <| a * b * c : ℝ)^(1 + ε)

lemma natRad_pos (n : ℕ) : 0 < natRad n := by
  unfold natRad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

/-! ## Sanity values of the base-field terms -/

lemma normalizedLogDiscriminant_rat : normalizedLogDiscriminant ℚ = 0 := by
  simp [normalizedLogDiscriminant]

lemma cost_rat (u : ℝ) : cost u ℚ = 1 := by
  simp [cost, normalizedLogDiscriminant_rat]

lemma normalizedLogDiscriminant_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ normalizedLogDiscriminant F := by
  unfold normalizedLogDiscriminant
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs h
  exact_mod_cast this

/-- The base-field cost is at least `1` for every number field and `u ≥ 0`. -/
lemma one_le_cost (u : ℝ) (hu : 0 ≤ u) (F : Type) [Field F] [NumberField F] : 1 ≤ cost u F := by
  unfold cost
  have h1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) ^ u := by
    apply Real.one_le_rpow _ hu
    exact_mod_cast Module.finrank_pos
  have h2 : (1 : ℝ) ≤ 1 + normalizedLogDiscriminant F := by
    linarith [normalizedLogDiscriminant_nonneg F]
  nlinarith

/-- Over the trivial extension the relative ramification term vanishes: `charge F F = 0`. -/
lemma charge_self (F : Type) [Field F] [NumberField F] : charge F F = 0 := by
  unfold charge
  have hA : (NumberField.inst_ringOfIntegersAlgebra F F : Algebra (𝓞 F) (𝓞 F)) =
      Algebra.id (𝓞 F) := by
    apply Algebra.algebra_ext
    intro r
    apply RingOfIntegers.ext
    rfl
  have h : ∀ w : HeightOneSpectrum (𝓞 F),
      @Ideal.ramificationIdx (𝓞 F) _ w.asIdeal (𝓞 F) _
        (NumberField.inst_ringOfIntegersAlgebra F F) = 1 := by
    intro w
    rw [hA]
    exact Ideal.ramificationIdx_eq_one _ _
  simp [h]

/-- The relative ramification term is never negative (ramification indices are `≥ 1`). -/
lemma charge_nonneg (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : 0 ≤ charge F E := by
  unfold charge
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply finsum_nonneg
  intro w
  apply mul_nonneg _ (Real.log_natCast_nonneg _)
  have h0 : 0 < w.asIdeal.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos _ _
  have h1 : (1 : ℝ) ≤ (w.asIdeal.ramificationIdx (𝓞 F) : ℝ) := by exact_mod_cast h0
  linarith

/-! ## The integer triple as a tuple over `ℚ` -/

/-- The tuple `(a, b, -(a+b))` of integers. -/
def triple (a b : ℕ) : Fin 3 → ℤ := ![(a : ℤ), (b : ℤ), -((a : ℤ) + b)]

lemma triple_dvd (a b : ℕ) (i : Fin 3) : triple a b i ∣ ((a * b * (a + b) : ℕ) : ℤ) := by
  fin_cases i
  · show (a : ℤ) ∣ ((a * b * (a + b) : ℕ) : ℤ); push_cast; exact ⟨b * (a + b), by ring⟩
  · show (b : ℤ) ∣ ((a * b * (a + b) : ℕ) : ℤ); push_cast; exact ⟨a * (a + b), by ring⟩
  · show -((a : ℤ) + b) ∣ ((a * b * (a + b) : ℕ) : ℤ); push_cast; exact ⟨-(a * b), by ring⟩

lemma gcd_triple {a b : ℕ} (hcop : Nat.Coprime a b) : Finset.univ.gcd (triple a b) = 1 := by
  have h0 : Finset.univ.gcd (triple a b) ∣ (a : ℤ) :=
    Finset.gcd_dvd (b := (0 : Fin 3)) (Finset.mem_univ _)
  have h1 : Finset.univ.gcd (triple a b) ∣ (b : ℤ) :=
    Finset.gcd_dvd (b := (1 : Fin 3)) (Finset.mem_univ _)
  have hc : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  have hu : IsUnit (Finset.univ.gcd (triple a b)) := hc.isUnit_of_dvd' h0 h1
  have hnn : 0 ≤ Finset.univ.gcd (triple a b) :=
    Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  rcases Int.isUnit_iff.1 hu with h | h
  · exact h
  · rw [h] at hnn; norm_num at hnn

lemma iSup_abs_triple (a b : ℕ) : (⨆ i, |triple a b i|) = ((a + b : ℕ) : ℤ) := by
  apply le_antisymm
  · apply ciSup_le
    intro i
    fin_cases i
    · show |(a : ℤ)| ≤ ((a + b : ℕ) : ℤ); push_cast; rw [abs_of_nonneg (by positivity)]; omega
    · show |(b : ℤ)| ≤ ((a + b : ℕ) : ℤ); push_cast; rw [abs_of_nonneg (by positivity)]; omega
    · show |-((a : ℤ) + b)| ≤ ((a + b : ℕ) : ℤ)
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
  · apply le_ciSup_of_le (Set.finite_range _).bddAbove 2
    show ((a + b : ℕ) : ℤ) ≤ |-((a : ℤ) + b)|
    push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]

/-- The custom tuple height of `(a, b, -(a+b))` over `ℚ` is exactly `log (a + b)`. -/
lemma tupleHeight_triple {a b : ℕ} (hcop : Nat.Coprime a b) :
    tupleHeight (Int.cast ∘ triple a b : Fin 3 → ℚ) = Real.log ((a + b : ℕ) : ℝ) := by
  unfold tupleHeight
  rw [Module.finrank_self, Nat.cast_one, div_one,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one (gcd_triple hcop), iSup_abs_triple]
  push_cast
  rfl

/-! ## Primes of `𝓞 ℚ` -/

open Rat.HeightOneSpectrum in
lemma valuation_intCast_eq_one {v : HeightOneSpectrum (𝓞 ℚ)} {m : ℤ}
    (h : ¬ ((natGenerator v : ℕ) : ℤ) ∣ m) : v.valuation ℚ (m : ℚ) = 1 := by
  have h1 : (m : ℚ) = algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ) := (map_intCast _ _).symm
  rw [h1, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  intro hm
  apply h
  have hmem : (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) (m : 𝓞 ℚ) ∈
      Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) v.asIdeal :=
    Ideal.apply_mem_of_equiv_iff.2 hm
  rw [← span_natGenerator, map_intCast, Ideal.mem_span_singleton] at hmem
  exact hmem

open Rat.HeightOneSpectrum in
lemma absNorm_eq_natGenerator (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = natGenerator v := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hq : (𝓞 ℚ ⧸ v.asIdeal) ≃+* (ℤ ⧸ Ideal.span {((natGenerator v : ℕ) : ℤ)}) :=
    Ideal.quotientEquiv _ _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) (span_natGenerator v)
  rw [Nat.card_congr hq.toEquiv, Nat.card_congr (Int.quotientSpanNatEquivZMod _).toEquiv,
    Nat.card_zmod]

open Rat.HeightOneSpectrum in
lemma natGenerator_injective :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) => natGenerator v) := by
  intro v w h
  apply (primesEquiv (R := 𝓞 ℚ)).injective
  exact Subtype.ext h

open Rat.HeightOneSpectrum in
/-- The custom logarithmic radical of `(a, b, -(a+b))` over `ℚ` is at most `log rad(ab(a+b))`. -/
lemma radical_triple_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    radical (Int.cast ∘ triple a b : Fin 3 → ℚ) ≤ Real.log (natRad (a * b * (a + b))) := by
  classical
  set n := a * b * (a + b) with hn
  have hn0 : n ≠ 0 := by positivity
  set φ : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => natGenerator v with hφ
  have hinj : Function.Injective φ := natGenerator_injective
  set S : Finset (HeightOneSpectrum (𝓞 ℚ)) := n.primeFactors.preimage φ hinj.injOn with hS
  have hval : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S →
      ∀ i, v.valuation ℚ ((Int.cast ∘ triple a b : Fin 3 → ℚ) i) = 1 := by
    intro v hv i
    have hnd : ¬ natGenerator v ∣ n := by
      intro hd
      apply hv
      rw [hS, Finset.mem_preimage]
      exact Nat.mem_primeFactors.2 ⟨prime_natGenerator v, hd, hn0⟩
    apply valuation_intCast_eq_one
    intro hdi
    apply hnd
    exact Int.natCast_dvd_natCast.1 (hdi.trans (triple_dvd a b i))
  have himg : S.image φ ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_preimage.1 hv
  unfold radical
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?hsupp]
  case hsupp =>
    intro v hv
    by_contra hvS
    apply hv
    beta_reduce
    split_ifs with hc
    · rfl
    · exact absurd (fun i j => by rw [hval v hvS i, hval v hvS j]) hc
  calc _ ≤ ∑ v ∈ S, Real.log (φ v) := by
        apply Finset.sum_le_sum
        intro v _
        have hge : 0 ≤ Real.log (φ v) :=
          Real.log_nonneg (by exact_mod_cast (prime_natGenerator v).one_le)
        split_ifs
        · exact hge
        · rw [absNorm_eq_natGenerator, Module.finrank_self, Nat.cast_one, div_one]
    _ = ∑ p ∈ S.image φ, Real.log (p : ℝ) := (Finset.sum_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj.injOn).symm
    _ ≤ ∑ p ∈ n.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun p hp _ =>
          Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    _ = Real.log (natRad n) := by
        unfold natRad
        rw [Nat.cast_prod, Real.log_prod]
        · simp
        · intro p hp
          simp only [id, ne_eq, Nat.cast_eq_zero]
          exact (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma finrank_ratioField_rat {ι : Type} (x : ι → ℚ) : Module.finrank ℚ (ratioField ℚ x) = 1 := by
  have hbot : ratioField ℚ x = ⊥ := by
    rw [eq_bot_iff]
    intro z _
    rw [IntermediateField.mem_bot]
    exact ⟨z, rfl⟩
  rw [hbot, IntermediateField.finrank_bot]

/-! ## The reduction -/

/-- `sharp_higher_abc` (as stated) implies abc with an explicit-type constant:
`c ≤ K · rad(abc)^(1+ε)` for all coprime `a + b = c`. -/
theorem sharp_imp_bound (hS : SharpStmt) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (natRad (a * b * c) : ℝ) ^ (1 + ε) := by
  obtain ⟨P, -, -, hP2, hu⟩ := hS 2 le_rfl ε hε 1 le_rfl
  have hP : P = 1 := hP2 rfl
  obtain ⟨C, hC⟩ := hu 1 one_pos
  set C' : ℝ := (1 + ε) * charge ℚ ℚ + C * cost 1 ℚ with hC'
  refine ⟨Real.exp C', ?_⟩
  intro a b c ha hb hc hcop
  subst hc
  set x : Fin 3 → ℚ := Int.cast ∘ triple a b with hx
  have hsum : ∑ i, x i = 0 := by
    simp only [hx, Fin.sum_univ_three, Function.comp, triple]
    simp
  have hne : ∀ i, x i ≠ 0 := by
    intro i
    fin_cases i
    · show ((a : ℤ) : ℚ) ≠ 0; exact_mod_cast ha.ne'
    · show ((b : ℤ) : ℚ) ≠ 0; exact_mod_cast hb.ne'
    · show ((-((a : ℤ) + b) : ℤ) : ℚ) ≠ 0
      have : (0 : ℤ) < (a : ℤ) + b := by omega
      exact_mod_cast neg_ne_zero.2 this.ne'
  have hev : MvPolynomial.aeval (x ∘ Fin.castSucc) P ≠ 0 := by
    rw [hP, map_one]; exact one_ne_zero
  have hdeg : Module.finrank ℚ (ratioField ℚ x) ≤ 1 := (finrank_ratioField_rat x).le
  have key := hC ℚ ℚ x hsum hne hev hdeg
  rw [hx, tupleHeight_triple hcop] at key
  have hrad := radical_triple_le ha hb
  have h1 : (1 + ε) * radical (Int.cast ∘ triple a b : Fin 3 → ℚ) ≤
      (1 + ε) * Real.log (natRad (a * b * (a + b))) :=
    mul_le_mul_of_nonneg_left hrad (by linarith)
  have hlog : Real.log ((a + b : ℕ) : ℝ) ≤
      (1 + ε) * Real.log (natRad (a * b * (a + b))) + C' := by
    rw [hC']; nlinarith [key, h1]
  have hRpos : (0 : ℝ) < natRad (a * b * (a + b)) := by exact_mod_cast natRad_pos _
  have hcpos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by
    have : 0 < a + b := by omega
    exact_mod_cast this
  calc ((a + b : ℕ) : ℝ) = Real.exp (Real.log ((a + b : ℕ) : ℝ)) := (Real.exp_log hcpos).symm
    _ ≤ Real.exp ((1 + ε) * Real.log (natRad (a * b * (a + b))) + C') := Real.exp_le_exp.2 hlog
    _ = Real.exp C' * (natRad (a * b * (a + b)) : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_def_of_pos hRpos, ← Real.exp_add]; ring_nf

/-- Set-pairwise coprimality gives `Nat.Coprime a b` (one direction of
`Audit.ABC.pairwise_coprime_iff`). -/
lemma coprime_of_pairwise {a b c : ℕ} (ha : 0 < a) (h : a + b = c)
    (hp : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime) : Nat.Coprime a b := by
  subst h
  by_cases hab : a = b
  · subst hab
    have h2 : a ≠ a + a := by omega
    have hc : Nat.Coprime a (a + a) := hp (by simp) (by simp) h2
    rw [Nat.coprime_add_self_right] at hc
    exact hc
  · exact hp (by simp) (by simp) hab

/-- **`sharp_higher_abc` implies formal-conjectures' `abc.variants.lt_constant_mul`.** -/
theorem sharp_imp_constMul : SharpStmt → ConstMulStmt := by
  intro hS ε hε
  obtain ⟨K, hK⟩ := sharp_imp_bound hS ε hε
  refine ⟨K + 1, ?_⟩
  intro a b c ha hb _hc hp h
  have hle := hK a b c ha hb h (coprime_of_pairwise ha h hp)
  have hpos : 0 < (natRad (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos (by exact_mod_cast natRad_pos _) _
  calc (c : ℝ) ≤ K * (natRad (a * b * c) : ℝ) ^ (1 + ε) := hle
    _ < (K + 1) * (natRad (a * b * c) : ℝ) ^ (1 + ε) := by rw [add_mul, one_mul]; linarith

end Audit.Sharp

/-! ## Mechanical copy of the challenge file, including its `run_cmd`

Everything from here to `end Audit.ChallengeSharp` is `SharpHigherABC.lean` with only the module
keywords removed, the namespace renamed, and `theorem sharp_higher_abc ... := by sorry` turned into
`def Stmt : Prop := <same statement>`. Its `run_cmd` (which clears `Lean.Meta.auxLemmasExt`, the
cache of auxiliary proof lemmas) is kept verbatim. `challenge_stmt_iff` below shows by `Iff.rfl`
that the statement elaborated in that environment is definitionally the statement used above. -/

noncomputable section

namespace Audit.ChallengeSharp

def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

namespace Unbounded

open NumberField IsDedekindDomain

/-- Base-field cost Bᵤ(F). -/
def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

/-- Relative ramification T(E/F). -/
def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

-- The solution defines `radical` in a separate module with a fresh auxiliary proof cache.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

variable {ι E : Type} [Field E] [NumberField E]

/-- Absolute logarithmic projective height of a tuple. -/
def tupleHeight (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

open Classical in
/-- The logarithmic radical counts each prime with unequal coordinate orders
once, weighting it by the log norm divided by the absolute degree. -/
def radical (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

/-- Field generated over F by the ratios of coordinates. -/
def ratioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E] (a : ι → E) :
    IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

/-- Sharp higher abc (Theorem B). -/
def Stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n+1) → E),
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F 

end Unbounded

end Audit.ChallengeSharp

/-- The challenge statement (elaborated with the challenge's own `run_cmd`) is definitionally the
`SharpStmt` used in the reduction. -/
theorem Audit.Sharp.challenge_stmt_iff :
    Audit.ChallengeSharp.Unbounded.Stmt ↔ Audit.Sharp.SharpStmt := Iff.rfl

/-- **The Comparator challenge `sharp_higher_abc`, exactly as stated, implies formal-conjectures'
`abc.variants.lt_constant_mul`.** -/
theorem Audit.Sharp.challenge_imp_constMul :
    Audit.ChallengeSharp.Unbounded.Stmt → Audit.Sharp.ConstMulStmt :=
  fun h => Audit.Sharp.sharp_imp_constMul (Audit.Sharp.challenge_stmt_iff.1 h)

#print axioms Audit.Sharp.tupleHeight_triple
#print axioms Audit.Sharp.radical_triple_le
#print axioms Audit.Sharp.cost_rat
#print axioms Audit.Sharp.one_le_cost
#print axioms Audit.Sharp.sharp_imp_bound
#print axioms Audit.Sharp.sharp_imp_constMul
#print axioms Audit.Sharp.challenge_stmt_iff
#print axioms Audit.Sharp.challenge_imp_constMul
#print axioms Audit.Sharp.charge_self
#print axioms Audit.Sharp.charge_nonneg
