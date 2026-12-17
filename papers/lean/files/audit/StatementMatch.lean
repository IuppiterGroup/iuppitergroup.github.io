-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Statement-matching check: the challenge files ClassicalABC.lean and EffectiveABC.lean are
-- copied mechanically below (module keywords removed, namespaces renamed to Challenge.*, each
-- `theorem t BINDERS : TYPE := by sorry` turned into `def t_stmt : Prop := ∀ BINDERS, TYPE`).
-- The `Iff.rfl` proofs at the end show that the Props used in Audit/ABC.lean are definitionally
-- the challenge statements. No sorry anywhere.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
-- Contains material copied from Formal Conjectures (ClassicalABC.lean, including
-- abc.variants.lt_constant_mul): Copyright 2025 The Formal Conjectures Authors, Apache-2.0.

import Mathlib

set_option linter.unusedVariables false

/-!
# Audit of the abc challenge statements (ClassicalABC, EffectiveABC)

The definitions below are verbatim copies of the definitions in
`lean/ComparatorChallenges/ClassicalABC.lean` and `.../EffectiveABC.lean` of openai/math
(namespace changed). The theorem statements are copied verbatim as `Prop`s
(`AbcStmt`, `ConstMulStmt`, `QualityStmt`, `ExplicitStmt`, ...), so nothing here assumes them.

Results:
* `radical_72`, `mem_abcSet_1_8_9`, `quality_1_8_9`: the defined quantities take their intended
  values on 1 + 8 = 9, and the abc exceptional set is nonempty for ε = 1/10.
* `pairwise_coprime_iff`: the `Set.Pairwise` coprimality of `{a, b, c}` used by formal-conjectures
  is exactly `Nat.Coprime a b` when `a + b = c` (so EffectiveABC's `Admissible` and
  ClassicalABC's hypotheses describe the same triples).
* `abcSet_eq_qualitySet`, `abc_iff_quality`, `constMul_iff_abc`: the three ClassicalABC statements
  are pairwise equivalent (no statement is a weakened or vacuous variant).
* `explicit_imp_constMul`, `explicit_imp_abc`: EffectiveABC's `explicit_abc_bound` implies the
  classical abc conjecture; `two_lt_cutoff`, `mem_cut_one_one_two`, `ratio_one_one_two`,
  `eta_pos`, `eta_lt_half`: the effective constants are non-degenerate.
-/

namespace Audit.ABC

/-! ## Verbatim copies (ClassicalABC.lean) -/

/-- The radical of `n` is the product of the distinct prime factors of `n`. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Quality `q(a, b, c) = log (c) / log (rad(abc))`. -/
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

/-- Statement of `OAI.NumberTheory.ABC.abc`, verbatim. -/
def AbcStmt : Prop := ∀ (ε : ℝ) (_hε : 0 < ε),
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite

/-- Statement of `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`, verbatim. -/
def ConstMulStmt : Prop := ∀ (ε : ℝ) (_hε : 0 < ε), ∃ K : ℝ,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε)

/-- Statement of `OAI.NumberTheory.ABC.abc.variants.quality`, verbatim. -/
def QualityStmt : Prop := ∀ (ε : ℝ) (_hε : 0 < ε),
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite

/-- The exceptional set of `abc` at level `ε`. -/
def abcSet (ε : ℝ) : Set (ℕ × ℕ × ℕ) :=
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}

/-- The exceptional set of the quality variant at level `ε`. -/
def qualitySet (ε : ℝ) : Set (ℕ × ℕ × ℕ) :=
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}

lemma abcStmt_iff : AbcStmt ↔ ∀ ε : ℝ, 0 < ε → (abcSet ε).Finite := Iff.rfl
lemma qualityStmt_iff : QualityStmt ↔ ∀ ε : ℝ, 0 < ε → (qualitySet ε).Finite := Iff.rfl

/-! ## Basic facts about `radical` -/

lemma radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma one_le_radical (n : ℕ) : 1 ≤ radical n := radical_pos n

/-- Every prime factor of `n` divides... and is at most `radical n`. -/
lemma le_radical_of_mem {n p : ℕ} (hp : p ∈ n.primeFactors) : p ≤ radical n := by
  unfold radical
  have := Finset.single_le_prod (f := id) (s := n.primeFactors)
    (fun q hq => (Nat.prime_of_mem_primeFactors hq).one_le) hp
  exact this

/-- `radical n ≥ 2` as soon as `n ≥ 2`. -/
lemma two_le_radical {n : ℕ} (hn : 2 ≤ n) : 2 ≤ radical n := by
  have hn1 : n ≠ 1 := by omega
  obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hn1
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp.1, hp.2, by omega⟩
  exact le_trans hp.1.two_le (le_radical_of_mem hmem)

/-- Sanity value: `rad(1 · 8 · 9) = rad 72 = 6`. -/
lemma radical_72 : radical 72 = 6 := by
  have h : Nat.primeFactors 72 = {2, 3} := by
    rw [show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow _ (by norm_num), Nat.primeFactors_pow _ (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    rfl
  rw [radical, h]
  rfl

/-! ## The coprimality hypothesis -/

/-- With `a + b = c` and `a, b > 0`, set-pairwise coprimality of `{a, b, c}` (the formal-conjectures
hypothesis, which only compares *distinct* elements) is exactly `Nat.Coprime a b`. -/
lemma pairwise_coprime_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ↔ Nat.Coprime a b := by
  subst h
  constructor
  · intro hp
    by_cases hab : a = b
    · subst hab
      have h2 : a ≠ a + a := by omega
      have hc : Nat.Coprime a (a + a) := hp (by simp) (by simp) h2
      rw [Nat.coprime_add_self_right] at hc
      exact hc
    · exact hp (by simp) (by simp) hab
  · intro hab
    have hac : Nat.Coprime a (a + b) := Nat.coprime_self_add_right.2 hab
    have hbc : Nat.Coprime b (a + b) := Nat.coprime_add_self_right.2 hab.symm
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm

/-! ## Non-vacuity on the triple 1 + 8 = 9 -/

lemma six_rpow_lt_nine : (6 : ℝ) ^ ((1 : ℝ) + 1 / 10) < 9 := by
  have h10 : ((6 : ℝ) ^ ((1 : ℝ) + 1 / 10)) ^ (10 : ℕ) = 6 ^ (11 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpos : 0 ≤ (6 : ℝ) ^ ((1 : ℝ) + 1 / 10) := Real.rpow_nonneg (by norm_num) _
  have : ((6 : ℝ) ^ ((1 : ℝ) + 1 / 10)) ^ (10 : ℕ) < (9 : ℝ) ^ (10 : ℕ) := by
    rw [h10]; norm_num
  exact lt_of_pow_lt_pow_left₀ 10 (by norm_num) this

/-- The triple `(1, 8, 9)` lies in the abc exceptional set for `ε = 1/10`: the hypotheses of `abc`
are satisfiable and the inequality is non-trivial. -/
lemma mem_abcSet_1_8_9 : ((1, 8, 9) : ℕ × ℕ × ℕ) ∈ abcSet (1 / 10) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · rw [pairwise_coprime_iff (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · have h6 : radical (1 * 8 * 9) = 6 := by norm_num [radical_72]
    rw [h6]
    push_cast
    exact six_rpow_lt_nine

lemma quality_1_8_9 : quality 1 8 9 = Real.log 9 / Real.log 6 := by
  unfold quality
  have h6 : radical (1 * 8 * 9) = 6 := by norm_num [radical_72]
  rw [h6]
  norm_num

lemma one_lt_quality_1_8_9 : 1 < quality 1 8 9 := by
  rw [quality_1_8_9, one_lt_div (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-! ## The three ClassicalABC statements are equivalent -/

lemma radical_ge_two_of_triple {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = c) :
    (2 : ℝ) ≤ (radical (a * b * c) : ℝ) := by
  have : 2 ≤ a * b * c := by
    have hc : 2 ≤ c := by omega
    calc 2 ≤ c := hc
      _ ≤ a * b * c := Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb)
  exact_mod_cast two_le_radical this

lemma rpow_lt_iff_quality {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = c) (ε : ℝ) :
    (radical (a * b * c) : ℝ) ^ (1 + ε) < c ↔ quality a b c > 1 + ε := by
  have hR := radical_ge_two_of_triple ha hb h
  have hRpos : (0 : ℝ) < radical (a * b * c) := by linarith
  have hc : (0 : ℝ) < c := by
    have : 0 < c := by omega
    exact_mod_cast this
  have hlogR : 0 < Real.log (radical (a * b * c) : ℝ) := Real.log_pos (by linarith)
  unfold quality
  rw [gt_iff_lt, lt_div_iff₀ hlogR, ← Real.log_rpow hRpos,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos hRpos _) hc]

lemma abcSet_eq_qualitySet (ε : ℝ) : abcSet ε = qualitySet ε := by
  ext ⟨a, b, c⟩
  simp only [abcSet, qualitySet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ha, hb, hc, hp, h, hr⟩
    exact ⟨ha, hb, hc, hp, h, (rpow_lt_iff_quality ha hb h ε).1 hr⟩
  · rintro ⟨ha, hb, hc, hp, h, hq⟩
    exact ⟨ha, hb, hc, hp, h, (rpow_lt_iff_quality ha hb h ε).2 hq⟩

theorem abc_iff_quality : AbcStmt ↔ QualityStmt := by
  rw [abcStmt_iff, qualityStmt_iff]
  simp only [abcSet_eq_qualitySet]

/-- The constant form implies the finiteness form (standard argument with `ε/2`). -/
theorem constMul_imp_abc : ConstMulStmt → AbcStmt := by
  intro hK ε hε
  obtain ⟨K, hK⟩ := hK (ε / 2) (by linarith)
  -- every exceptional triple has `rad < K^(2/ε)` hence `c < B`
  set B : ℝ := K * (max K 1 ^ (2 / ε)) ^ (1 + ε / 2) with hB
  have hbound : ∀ t ∈ abcSet ε, (t.2.2 : ℝ) ≤ B := by
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, h, hr⟩
    have hR2 := radical_ge_two_of_triple ha hb h
    set R : ℝ := (radical (a * b * c) : ℝ) with hRdef
    have hRpos : 0 < R := by linarith
    have hlt := hK a b c ha hb hc hp h
    -- R^(1+ε) < c < K R^(1+ε/2)  ⇒  R^(ε/2) < K
    have h1 : R ^ (1 + ε) < K * R ^ (1 + ε / 2) := lt_trans hr hlt
    have hsplit : R ^ (1 + ε) = R ^ (ε / 2) * R ^ (1 + ε / 2) := by
      rw [← Real.rpow_add hRpos]; congr 1; ring
    have hpos : 0 < R ^ (1 + ε / 2) := Real.rpow_pos_of_pos hRpos _
    have h2 : R ^ (ε / 2) < K := by
      rw [hsplit] at h1
      exact lt_of_mul_lt_mul_right h1 hpos.le
    have hK0 : 0 < K := lt_trans (Real.rpow_pos_of_pos hRpos _) h2
    have h3 : R ≤ max K 1 ^ (2 / ε) := by
      have : R = (R ^ (ε / 2)) ^ (2 / ε) := by
        rw [← Real.rpow_mul hRpos.le, show ε / 2 * (2 / ε) = 1 by field_simp, Real.rpow_one]
      rw [this]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hRpos.le _) (le_trans h2.le (le_max_left _ _))
        (by positivity)
    have h4 : R ^ (1 + ε / 2) ≤ (max K 1 ^ (2 / ε)) ^ (1 + ε / 2) :=
      Real.rpow_le_rpow hRpos.le h3 (by positivity)
    show (c : ℝ) ≤ B
    calc (c : ℝ) ≤ K * R ^ (1 + ε / 2) := hlt.le
      _ ≤ K * (max K 1 ^ (2 / ε)) ^ (1 + ε / 2) := mul_le_mul_of_nonneg_left h4 hK0.le
  -- finitely many triples with a, b, c ≤ ⌈B⌉
  apply Set.Finite.subset ((Set.finite_Iic ⌈B⌉₊).prod ((Set.finite_Iic ⌈B⌉₊).prod
    (Set.finite_Iic ⌈B⌉₊)))
  rintro ⟨a, b, c⟩ ht
  have hc := hbound _ ht
  obtain ⟨ha, hb, -, -, h, -⟩ := ht
  have hcB : c ≤ ⌈B⌉₊ := by exact_mod_cast hc.trans (Nat.le_ceil B)
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨by omega, by omega, hcB⟩

/-- Conversely the finiteness form gives a constant (take `K = 2 + Σ c` over the finitely many
exceptions). So the two forms are equivalent. -/
theorem abc_imp_constMul : AbcStmt → ConstMulStmt := by
  intro hF ε hε
  obtain hfin := hF ε hε
  refine ⟨2 + ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ), ?_⟩
  intro a b c ha hb hc hp h
  have hR2 := radical_ge_two_of_triple ha hb h
  have hRpos : (0 : ℝ) < radical (a * b * c) := by linarith
  have hP1 : (1 : ℝ) ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hsum_nonneg : 0 ≤ ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ) :=
    Finset.sum_nonneg fun t _ => Nat.cast_nonneg _
  by_cases hex : (radical (a * b * c) : ℝ) ^ (1 + ε) < c
  · have hmem : (a, b, c) ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]; exact ⟨ha, hb, hc, hp, h, hex⟩
    have hle : (c : ℝ) ≤ ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ) :=
      Finset.single_le_sum (f := fun t : ℕ × ℕ × ℕ => (t.2.2 : ℝ))
        (fun t _ => Nat.cast_nonneg _) hmem
    calc (c : ℝ) < 2 + ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ) := by linarith
      _ = (2 + ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ)) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP1 (by linarith)
  · push Not at hex
    calc (c : ℝ) ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) := hex
      _ < 2 * (radical (a * b * c) : ℝ) ^ (1 + ε) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem constMul_iff_abc : ConstMulStmt ↔ AbcStmt := ⟨constMul_imp_abc, abc_imp_constMul⟩

end Audit.ABC

namespace Audit.ABC.Effective

open Audit.ABC

/-! ## Verbatim copies (EffectiveABC.lean) -/

noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)
noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊
noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)
noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)
noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)
abbrev RawTriple := ℕ × ℕ × ℕ
abbrev Admissible (t : RawTriple) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1
def cut (δ : ℝ) : Set RawTriple := {t | Admissible t ∧ t.2.2 < cutoff δ}
noncomputable def ratio (δ : ℝ) (t : RawTriple) : ℝ :=
  (t.2.2 : ℝ) / (radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + δ)
noncomputable def optimum (δ : ℝ) : ℝ := sSup (ratio δ '' cut δ)
def multipliers (δ : ℝ) : Set ℝ :=
  {C | ∀ a b c : ℕ, Admissible (a, b, c) →
    (c : ℝ) ≤ C * (radical (a * b * c) : ℝ) ^ (1 + δ)}

/-- Statement of `explicit_abc_bound`, verbatim. -/
def ExplicitStmt : Prop := ∀ (δ : ℝ) (_hδ : 0 < δ) (a b c : ℕ)
    (_ha : 0 < a) (_hb : 0 < b) (_hadd : a + b = c) (_hcop : Nat.Coprime a b),
    (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)

/-- Statement of `log_radical_bound`, verbatim. -/
def LogRadicalStmt : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c))

/-! ## Non-degeneracy of the constants -/

lemma eta_pos {δ : ℝ} (hδ : 0 < δ) : 0 < eta δ := by unfold eta; positivity

lemma eta_lt_half {δ : ℝ} (hδ : 0 < δ) : eta δ < 1 / 2 := by
  unfold eta; rw [div_lt_iff₀ (by positivity)]; linarith

lemma one_le_heightThreshold (η : ℝ) : 1 ≤ heightThreshold η := Nat.one_le_two_pow

lemma two_lt_cutoff (δ : ℝ) : 2 < cutoff δ := by
  unfold cutoff
  have h := one_le_heightThreshold (eta δ)
  calc 2 < 3 ^ 1 := by norm_num
    _ ≤ 3 ^ heightThreshold (eta δ) := Nat.pow_le_pow_right (by norm_num) h

lemma mem_cut_one_one_two (δ : ℝ) : ((1, 1, 2) : RawTriple) ∈ cut δ :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, two_lt_cutoff δ⟩

lemma radical_two : radical 2 = 2 := by
  rw [radical, Nat.Prime.primeFactors Nat.prime_two]; rfl

/-- `ratio δ (1,1,2) = 2^(-δ) > 0`: the comparison triple in `strict_cutoff` has the intended
ratio. -/
lemma ratio_one_one_two (δ : ℝ) : ratio δ (1, 1, 2) = (2 : ℝ) ^ (-δ) := by
  show ((2 : ℕ) : ℝ) / (radical (1 * 1 * 2) : ℝ) ^ (1 + δ) = 2 ^ (-δ)
  rw [show 1 * 1 * 2 = 2 from rfl, radical_two]
  push_cast
  rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num)]
  field_simp

/-- `multipliers δ` is nonempty exactly when abc holds with exponent `1 + δ` and some constant,
so `optimal_multiplier`'s `IsLeast (multipliers δ) (optimum δ)` is a genuine abc statement. -/
lemma multipliers_nonempty_iff (δ : ℝ) :
    (multipliers δ).Nonempty ↔ ∃ C : ℝ, ∀ a b c : ℕ, Admissible (a, b, c) →
      (c : ℝ) ≤ C * (radical (a * b * c) : ℝ) ^ (1 + δ) := Iff.rfl

/-! ## The effective statement implies the classical one -/

theorem explicit_imp_constMul : ExplicitStmt → ConstMulStmt := by
  intro hE ε hε
  refine ⟨(cutoff ε : ℝ) + 1, ?_⟩
  intro a b c ha hb _hc hp h
  have hcop : Nat.Coprime a b := (pairwise_coprime_iff ha hb h).1 hp
  have hle := hE ε hε a b c ha hb h hcop
  have hR2 := radical_ge_two_of_triple ha hb h
  have hpos : 0 < (radical (a * b * c) : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by linarith) _
  calc (c : ℝ) ≤ (cutoff ε : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + ε) := hle
    _ < ((cutoff ε : ℝ) + 1) * (radical (a * b * c) : ℝ) ^ (1 + ε) := by
        rw [add_mul, one_mul]; linarith

theorem explicit_imp_abc : ExplicitStmt → AbcStmt := fun h => constMul_imp_abc (explicit_imp_constMul h)

theorem explicit_imp_quality : ExplicitStmt → QualityStmt :=
  fun h => abc_iff_quality.1 (explicit_imp_abc h)


/-! ## Comparison with the preprints' tower constant `tow₆(10¹⁵ N)`

Both preprints (abc, Thm 1.1; Vojta, Thm A.1 `thm:tower`) state
`c ≤ max {tow₆(10¹⁵ N), rad(abc)^(1+ε)}` with `N = 1 + ⌈1/ε⌉`. The Lean challenge uses its own,
much smaller constants (`cutoff`, `heightThreshold`). We prove the challenge statements imply the
preprints' statements with the preprints' constant. -/

/-- `tow 0 t = t`, `tow (j+1) t = 2 ^ tow j t`, as in both preprints. -/
def tow : ℕ → ℕ → ℕ
  | 0, t => t
  | j + 1, t => 2 ^ tow j t

lemma tow_succ (j t : ℕ) : tow (j + 1) t = 2 ^ tow j t := rfl

lemma tow_add (a b t : ℕ) : tow (a + b) t = tow a (tow b t) := by
  induction a with
  | zero => simp [tow]
  | succ a ih => rw [Nat.succ_add, tow_succ, ih, tow_succ]

lemma tow_mono (j : ℕ) {s t : ℕ} (h : s ≤ t) : tow j s ≤ tow j t := by
  induction j with
  | zero => exact h
  | succ j ih => exact Nat.pow_le_pow_right (by norm_num) ih

/-- The preprints' headline theorem, with their constant. -/
def PaperTowerStmt : Prop := ∀ (ε : ℝ), 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b →
    Nat.Coprime a b → a + b = c →
    (c : ℝ) ≤ max (tow 6 (10 ^ 15 * (1 + ⌈1 / ε⌉₊)) : ℝ) ((radical (a * b * c) : ℝ) ^ (1 + ε))

/-- The preprints' multiplicative corollary `c ≤ K_ε rad(abc)^(1+ε)`, `K_ε = tow₆(10¹⁵ N)`. -/
def PaperMultiplierStmt : Prop := ∀ (ε : ℝ), 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b →
    Nat.Coprime a b → a + b = c →
    (c : ℝ) ≤ (tow 6 (10 ^ 15 * (1 + ⌈1 / ε⌉₊)) : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + ε)

lemma heightThreshold_le (η : ℝ) (m : ℕ) (hx : ⌈64000 / η⌉₊ ≤ m) :
    2 * heightThreshold η ≤ tow 3 (50 * m + 3) := by
  unfold heightThreshold digitCount wittLength
  have hW : (2 ^ ⌈64000 / η⌉₊) ^ 50 ≤ 2 ^ (50 * m) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD : (2 ^ (2 ^ ⌈64000 / η⌉₊) ^ 50) ^ 3 ≤ 2 ^ (2 ^ (50 * m + 2)) := by
    calc (2 ^ (2 ^ ⌈64000 / η⌉₊) ^ 50) ^ 3 ≤ (2 ^ 2 ^ (50 * m)) ^ 3 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hW) 3
      _ = 2 ^ (2 ^ (50 * m) * 3) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 ^ (50 * m + 2)) := by
          apply Nat.pow_le_pow_right (by norm_num)
          rw [pow_add]
          exact Nat.mul_le_mul_left (2 ^ (50 * m)) (by norm_num)
  have hT : 2 * 2 ^ (2 ^ (2 ^ ⌈64000 / η⌉₊) ^ 50) ^ 3 ≤ 2 ^ (2 ^ (2 ^ (50 * m + 2)) + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by norm_num) hD)
  have hk : 1 ≤ 2 ^ (50 * m + 2) := Nat.one_le_two_pow
  have hA : 2 ≤ 2 ^ 2 ^ (50 * m + 2) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ (50 * m + 2) := Nat.pow_le_pow_right (by norm_num) hk
  have hstep : 2 ^ (2 ^ (50 * m + 2)) + 1 ≤ 2 ^ (2 ^ (50 * m + 3)) := by
    have h2 : 2 ^ (50 * m + 3) = 2 ^ (50 * m + 2) + 2 ^ (50 * m + 2) := by
      rw [pow_succ]; ring
    rw [h2]
    generalize 2 ^ (50 * m + 2) = K at hA ⊢
    rw [pow_add]
    nlinarith
  calc 2 * 2 ^ (2 ^ (2 ^ ⌈64000 / η⌉₊) ^ 50) ^ 3 ≤ 2 ^ (2 ^ (2 ^ (50 * m + 2)) + 1) := hT
    _ ≤ 2 ^ (2 ^ (2 ^ (50 * m + 3))) := Nat.pow_le_pow_right (by norm_num) hstep
    _ = tow 3 (50 * m + 3) := rfl

lemma ceil_le_of_eta (ε : ℝ) (hε : 0 < ε) : ⌈64000 / eta ε⌉₊ ≤ 128000 * (1 + ⌈1 / ε⌉₊) := by
  apply Nat.ceil_le.2
  have h1 : 64000 / eta ε = 64000 * (1 / ε) + 128000 := by
    unfold eta; field_simp; ring
  have h2 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : 0 < 1 / ε := by positivity
  rw [h1]; push_cast; linarith

/-- The challenge's height threshold sits far below the preprints' tower:
`2 · heightThreshold(eta ε) ≤ tow₅(10¹⁵ N)`. -/
lemma two_mul_heightThreshold_le_tow5 (ε : ℝ) (hε : 0 < ε) :
    2 * heightThreshold (eta ε) ≤ tow 5 (10 ^ 15 * (1 + ⌈1 / ε⌉₊)) := by
  set N := 1 + ⌈1 / ε⌉₊ with hNdef
  have h1 := heightThreshold_le (eta ε) (128000 * N) (ceil_le_of_eta ε hε)
  refine h1.trans ?_
  rw [show tow 5 (10 ^ 15 * N) = tow 3 (tow 2 (10 ^ 15 * N)) from tow_add 3 2 _]
  apply tow_mono
  have hN : 1 ≤ N := by omega
  calc 50 * (128000 * N) + 3 ≤ 10 ^ 15 * N := by nlinarith
    _ ≤ 2 ^ (10 ^ 15 * N) := (Nat.lt_two_pow_self).le
    _ ≤ 2 ^ 2 ^ (10 ^ 15 * N) := Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le
    _ = tow 2 (10 ^ 15 * N) := rfl

/-- The challenge's multiplier is below the preprints' multiplier: `cutoff ε ≤ tow₆(10¹⁵ N)`. -/
lemma cutoff_le_tow6 (ε : ℝ) (hε : 0 < ε) : cutoff ε ≤ tow 6 (10 ^ 15 * (1 + ⌈1 / ε⌉₊)) := by
  have hT := two_mul_heightThreshold_le_tow5 ε hε
  unfold cutoff
  calc 3 ^ heightThreshold (eta ε) ≤ 4 ^ heightThreshold (eta ε) :=
        Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * heightThreshold (eta ε)) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ tow 5 (10 ^ 15 * (1 + ⌈1 / ε⌉₊)) := Nat.pow_le_pow_right (by norm_num) hT
    _ = tow 6 (10 ^ 15 * (1 + ⌈1 / ε⌉₊)) := rfl

/-- **`explicit_abc_bound` implies the preprints' multiplicative statement with `K_ε = tow₆`.** -/
theorem explicit_imp_paperMultiplier : ExplicitStmt → PaperMultiplierStmt := by
  intro hE ε hε a b c ha hb hcop h
  have hle := hE ε hε a b c ha hb h hcop
  have hR2 := radical_ge_two_of_triple ha hb h
  have hpos : 0 ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) := Real.rpow_nonneg (by linarith) _
  have hK : (cutoff ε : ℝ) ≤ (tow 6 (10 ^ 15 * (1 + ⌈1 / ε⌉₊)) : ℝ) := by
    exact_mod_cast cutoff_le_tow6 ε hε
  exact hle.trans (mul_le_mul_of_nonneg_right hK hpos)

/-- **`log_radical_bound` implies the preprints' headline theorem
`c ≤ max {tow₆(10¹⁵ N), rad(abc)^(1+ε)}` (abc preprint Thm 1.1 = Vojta preprint Thm A.1).** -/
theorem logRadical_imp_paperTower : LogRadicalStmt → PaperTowerStmt := by
  intro hL ε hε a b c ha hb hcop h
  set y := 10 ^ 15 * (1 + ⌈1 / ε⌉₊) with hy
  by_cases hc : (c : ℝ) ≤ (tow 6 y : ℝ)
  · exact le_max_of_le_left hc
  · push Not at hc
    apply le_max_of_le_right
    have hη := eta_pos hε
    have hη2 := eta_lt_half hε
    have h6pos : (0 : ℝ) < (tow 6 y : ℝ) := by
      have : 0 < tow 6 y := by rw [show tow 6 y = 2 ^ tow 5 y from rfl]; positivity
      exact_mod_cast this
    have hcpos : (0 : ℝ) < c := h6pos.trans hc
    have hlog6 : Real.log (tow 6 y : ℝ) = (tow 5 y : ℝ) * Real.log 2 := by
      rw [show tow 6 y = 2 ^ tow 5 y from rfl]; push_cast; rw [Real.log_pow]
    have hT := two_mul_heightThreshold_le_tow5 ε hε
    have hTr : (heightThreshold (eta ε) : ℝ) ≤ Real.log c := by
      have hlt : Real.log (tow 6 y : ℝ) < Real.log c := Real.log_lt_log h6pos hc
      have hl2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hT' : (2 * heightThreshold (eta ε) : ℝ) ≤ (tow 5 y : ℝ) := by exact_mod_cast hT
      have h5nn : (0 : ℝ) ≤ (tow 5 y : ℝ) := Nat.cast_nonneg _
      have hHnn : (0 : ℝ) ≤ (heightThreshold (eta ε) : ℝ) := Nat.cast_nonneg _
      rw [hlog6] at hlt
      nlinarith
    have key := hL (eta ε) hη hη2 a b c ha hb h hcop hTr
    have hR2 := radical_ge_two_of_triple ha hb h
    have hRpos : (0 : ℝ) < radical (a * b * c) := by linarith
    have hlogR : 0 ≤ Real.log (radical (a * b * c) : ℝ) := Real.log_nonneg (by linarith)
    have h1η : 1 - eta ε = (1 + ε) / (1 + 2 * ε) := by unfold eta; field_simp; ring
    rw [h1η, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at key
    have hlogc : Real.log c ≤ (1 + ε) * Real.log (radical (a * b * c)) := by
      nlinarith [sq_nonneg ε]
    calc (c : ℝ) = Real.exp (Real.log c) := (Real.exp_log hcpos).symm
      _ ≤ Real.exp ((1 + ε) * Real.log (radical (a * b * c))) := Real.exp_le_exp.2 hlogc
      _ = (radical (a * b * c) : ℝ) ^ (1 + ε) := by rw [Real.rpow_def_of_pos hRpos, mul_comm]

end Audit.ABC.Effective


/-! ## Mechanical copy of ClassicalABC.lean -/
/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/

/-!
# *abc* conjecture

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Abc_conjecture)
-/


namespace Challenge.ABC

/--
The radical of `n` is the product of the distinct prime factors of `n`.
-/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/--
Quality `q(a, b, c)` of the triple `(a, b, c)` is defined as `q(a,b,c) = log (c) / log (rad(abc))`.
-/
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

/--
For every positive real number `ε`, there exist only finitely many triples `(a, b, c)` of coprime
positive integers with `a + b = c` such that `c > rad(abc)^(1+ε)`.
-/
def abc_stmt : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε),
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite


/--
For every positive real number `ε`, there exists a constant `K_ε` such that for all triples
`(a, b, c)` of coprime positive integers with `a + b = c` we have `c < K_ε rad(abc)^(1+ε)`.
-/
def abc_variants_lt_constant_mul_stmt : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε),
  ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε)


/--
For every positive real number `ε`, there exist only finitely many triples `(a, b, c)` of coprime
positive integers with `a + b = c` such that `q(a, b, c) > 1 + ε`.
-/
def abc_variants_quality_stmt : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε),
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite


end Challenge.ABC

/-! ## Mechanical copy of EffectiveABC.lean -/

/-! # Effective abc and the optimal multiplier -/


namespace Challenge.EffABC

/-- The product of the distinct prime divisors. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

namespace Effective

/-! ## Constants -/

/-- The radical saving parameter for exponent increment δ. -/
noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)

/-- The Witt length parameter for the explicit bound. -/
noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊

/-- The digit count for the explicit bound. -/
noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)

/-- The height threshold. -/
noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)

/-- The cutoff and a valid multiplier for exponent increment `δ`. -/
noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

/-! ## The optimum -/

/-- Ordered triples (a, b, c). -/
abbrev RawTriple := ℕ × ℕ × ℕ

/-- Primitive positive triples, with no ordering condition on the two summands. -/
abbrev Admissible (t : RawTriple) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1

/-- The finite search space with c strictly below the cutoff. -/
def cut (δ : ℝ) : Set RawTriple := {t | Admissible t ∧ t.2.2 < cutoff δ}

/-- Ratio used to compare triples. -/
noncomputable def ratio (δ : ℝ) (t : RawTriple) : ℝ :=
  (t.2.2 : ℝ) / (radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + δ)

/-- The supremum of the ratios below the cutoff. -/
noncomputable def optimum (δ : ℝ) : ℝ := sSup (ratio δ '' cut δ)

/-- Multipliers that work for all triples. -/
def multipliers (δ : ℝ) : Set ℝ :=
  {C | ∀ a b c : ℕ, Admissible (a, b, c) →
    (c : ℝ) ≤ C * (radical (a * b * c) : ℝ) ^ (1 + δ)}

/-- Above the height threshold, the logarithm of the radical exceeds
`(1 - η) * log c`. -/
def log_radical_bound_stmt : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c))


/-- The explicit abc inequality for any positive real exponent increment. -/
def explicit_abc_bound_stmt : Prop :=
  ∀ (δ : ℝ) (hδ : 0 < δ) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c) (hcop : Nat.Coprime a b),
  (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)


/-- Every admissible triple at or beyond the cutoff has smaller ratio than `(1, 1, 2)`. -/
def strict_cutoff_stmt : Prop :=
  ∀ (δ : ℝ) (hδ : 0 < δ) (t : RawTriple)
    (ht : Admissible t) (hc : cutoff δ ≤ t.2.2),
  ratio δ t < ratio δ (1, 1, 2)


/-- The least valid multiplier is attained by a triple below the cutoff. -/
def optimal_multiplier_stmt : Prop :=
  ∀ (δ : ℝ) (hδ : 0 < δ),
  (cut δ).Finite ∧ 0 < optimum δ ∧ IsLeast (multipliers δ) (optimum δ) ∧
      IsGreatest (ratio δ '' cut δ) (optimum δ)


/-- For positive rational increments the cutoff and all maximizing triples are
uniformly primitive recursive. -/
def primrec_maximizers_stmt : Prop :=
  ∃ (limit : ℕ → ℕ → ℕ) (best : ℕ → ℕ → List RawTriple),
      Primrec₂ limit ∧ Primrec₂ best ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        limit p q = cutoff δ ∧ best p q ≠ [] ∧
        ∀ t, t ∈ best p q ↔ Admissible t ∧ ratio δ t = optimum δ


/-- For increment `p/q`, primitive recursive functions compute the rational
`q`-th power of the optimum and its dyadic approximations at every precision. -/
def primrec_optimum_stmt : Prop :=
  ∃ (power : ℕ → ℕ → ℕ × ℕ) (digits : ℕ × ℕ → ℕ → ℕ),
      Primrec₂ power ∧ Primrec₂ digits ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        let v := power p q
        0 < v.2 ∧ optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
        optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
        ∀ n : ℕ, digits (p, q) n = ⌊optimum δ * 2 ^ n⌋₊


end Effective

end Challenge.EffABC

/-! ## Matching -/
theorem match_abc : Audit.ABC.AbcStmt ↔ Challenge.ABC.abc_stmt := Iff.rfl
theorem match_constMul : Audit.ABC.ConstMulStmt ↔ Challenge.ABC.abc_variants_lt_constant_mul_stmt := Iff.rfl
theorem match_quality : Audit.ABC.QualityStmt ↔ Challenge.ABC.abc_variants_quality_stmt := Iff.rfl
theorem match_explicit : Audit.ABC.Effective.ExplicitStmt ↔ Challenge.EffABC.Effective.explicit_abc_bound_stmt := Iff.rfl
theorem match_logRadical : Audit.ABC.Effective.LogRadicalStmt ↔ Challenge.EffABC.Effective.log_radical_bound_stmt := Iff.rfl

/-- So the challenge's `log_radical_bound` implies the preprints' `tow₆` theorem. -/
theorem challenge_logRadical_imp_paperTower :
    Challenge.EffABC.Effective.log_radical_bound_stmt → Audit.ABC.Effective.PaperTowerStmt :=
  fun h => Audit.ABC.Effective.logRadical_imp_paperTower (match_logRadical.2 h)

theorem challenge_explicit_imp_abc :
    Challenge.EffABC.Effective.explicit_abc_bound_stmt → Challenge.ABC.abc_stmt :=
  fun h => match_abc.1 (Audit.ABC.Effective.explicit_imp_abc (match_explicit.2 h))

#print axioms match_abc
#print axioms match_explicit
#print axioms match_logRadical
#print axioms challenge_logRadical_imp_paperTower
#print axioms challenge_explicit_imp_abc
