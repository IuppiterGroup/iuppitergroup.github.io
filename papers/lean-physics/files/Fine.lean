-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
import Mathlib

/-!
# Fine's theorem

A. Fine, *Hidden variables, joint probability, and the Bell inequalities*, Phys. Rev. Lett. 48
(1982) 291, and *Joint distributions, quantum correlations, and commuting observables*,
J. Math. Phys. 23 (1982) 1306.

For non-signaling CHSH data `p x y a b` the following are equivalent:

* the four tables are the marginals of one joint distribution of `(A₀, A₁, B₀, B₁)`;
* the eight CHSH inequalities hold;
* there is a local hidden-variable model.

The definitions and the two main statements are copied from `Physics/Spec/FineSpec.lean`.

## Proof

* Joint distribution ⇒ local model: take the hidden state to be the four values themselves,
  distributed by the joint law, with deterministic responses (`FineAux.local_of_joint`).
* Local model ⇒ CHSH: each correlation is `∫ A_x B_y`, with `A_x, B_y ∈ [-1, 1]` the response
  biases, and `|Σ ± A_x B_y| ≤ 2` pointwise (`FineAux.chsh_of_local`).
* CHSH ⇒ joint distribution (by gluing): for each Alice setting build a joint table of
  `(A_x, B₀, B₁)` with the right pair marginals, both sharing the same `(B₀, B₁)` table; the CHSH
  inequalities are exactly what makes the free cells fit (`FineAux.key`). Glue the two tables
  along the common `(B₀, B₁)` marginal (`FineAux.joint_of_chsh`).
-/

namespace Physics

open MeasureTheory

/-- The `±1` value of an outcome. -/
def pmValue (b : Bool) : ℝ := if b then 1 else -1

/-- Four probability tables `p x y a b` for the CHSH experiment: nonnegative, normalized and
non-signaling. -/
structure IsCHSHBehavior (p : Bool → Bool → Bool → Bool → ℝ) : Prop where
  nonneg : ∀ x y a b, 0 ≤ p x y a b
  normalized : ∀ x y, ∑ a, ∑ b, p x y a b = 1
  no_signal_alice : ∀ x a, ∑ b, p x false a b = ∑ b, p x true a b
  no_signal_bob : ∀ y b, ∑ a, p false y a b = ∑ a, p true y a b

/-- The correlation `⟨A_x B_y⟩` of the table for settings `(x, y)`. -/
noncomputable def chshCorrelation (p : Bool → Bool → Bool → Bool → ℝ) (x y : Bool) : ℝ :=
  ∑ a, ∑ b, pmValue a * pmValue b * p x y a b

/-- The eight CHSH inequalities `|E₀₀ + E₀₁ + E₁₀ + E₁₁ - 2 E_{x₀y₀}| ≤ 2`: each of the four
setting pairs in turn gets the minus sign. -/
def CHSHInequalities (p : Bool → Bool → Bool → Bool → ℝ) : Prop :=
  ∀ x₀ y₀ : Bool,
    |∑ x, ∑ y, (if x = x₀ ∧ y = y₀ then (-1 : ℝ) else 1) * chshCorrelation p x y| ≤ 2

/-- The four tables are marginals of one joint distribution `P α β` of all four quantities, where
`α x` is the value of `A_x` and `β y` the value of `B_y`. -/
def HasJointDistribution (p : Bool → Bool → Bool → Bool → ℝ) : Prop :=
  ∃ P : (Bool → Bool) → (Bool → Bool) → ℝ, (∀ α β, 0 ≤ P α β) ∧
    ∀ x y a b, ∑ α ∈ Finset.univ.filter (fun α : Bool → Bool => α x = a),
      ∑ β ∈ Finset.univ.filter (fun β : Bool → Bool => β y = b), P α β = p x y a b

/-- A local hidden-variable model (Bell's local causality): a hidden state `ω` with probability
law `μ`, and outcome probabilities `qa ω x a` for Alice and `qb ω y b` for Bob, each depending only
on the hidden state and that party's own setting. -/
def HasLocalModel (p : Bool → Bool → Bool → Bool → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
    ∃ qa qb : Ω → Bool → Bool → ℝ,
      (∀ x a, Measurable fun ω => qa ω x a) ∧ (∀ y b, Measurable fun ω => qb ω y b) ∧
      (∀ ω x a, 0 ≤ qa ω x a) ∧ (∀ ω x, ∑ a, qa ω x a = 1) ∧
      (∀ ω y b, 0 ≤ qb ω y b) ∧ (∀ ω y, ∑ b, qb ω y b = 1) ∧
      ∀ x y a b, p x y a b = ∫ ω, qa ω x a * qb ω y b ∂μ

namespace FineAux

/-! ## Bookkeeping: `±1` values, CHSH sums, sums over `Bool → Bool` -/

lemma pmValue_true : pmValue true = 1 := by simp [pmValue]

lemma pmValue_false : pmValue false = -1 := by simp [pmValue]

lemma chsh_eq (p : Bool → Bool → Bool → Bool → ℝ) (x y : Bool) :
    chshCorrelation p x y =
      p x y true true - p x y true false - p x y false true + p x y false false := by
  simp only [chshCorrelation, Fintype.sum_bool, pmValue_true, pmValue_false]
  ring

/-- The signed CHSH sum with the minus sign at `(x₀, y₀)`, written out. -/
lemma sgn_sum (E : Bool → Bool → ℝ) (x₀ y₀ : Bool) :
    ∑ x, ∑ y, (if x = x₀ ∧ y = y₀ then (-1 : ℝ) else 1) * E x y =
      E true true + E true false + E false true + E false false - 2 * E x₀ y₀ := by
  cases x₀ <;> cases y₀ <;>
    simp only [Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true, and_false, false_and,
      and_self, ↓reduceIte] <;> ring

/-- `Bool → Bool` is a pair of Booleans `(α true, α false)`. -/
def boolFunEquiv : (Bool → Bool) ≃ Bool × Bool where
  toFun α := (α true, α false)
  invFun u := fun b => cond b u.1 u.2
  left_inv α := by funext b; cases b <;> rfl
  right_inv u := rfl

lemma sum_boolFun (g : (Bool → Bool) → ℝ) :
    ∑ α, g α = ∑ u, ∑ v, g (fun b => cond b u v) :=
  (Equiv.sum_comp boolFunEquiv.symm g).symm.trans (Fintype.sum_prod_type _)

lemma sum_filter_false (g : (Bool → Bool) → ℝ) (a : Bool) :
    ∑ α ∈ Finset.univ.filter (fun α : Bool → Bool => α false = a), g α =
      g (fun b => cond b true a) + g (fun b => cond b false a) := by
  rw [Finset.sum_filter, sum_boolFun]
  cases a <;> simp

lemma sum_filter_true (g : (Bool → Bool) → ℝ) (a : Bool) :
    ∑ α ∈ Finset.univ.filter (fun α : Bool → Bool => α true = a), g α =
      g (fun b => cond b a true) + g (fun b => cond b a false) := by
  rw [Finset.sum_filter, sum_boolFun]
  cases a <;> simp

/-! ## Local model ⇒ CHSH -/

lemma chsh_two (a₀ a₁ b₀ b₁ : ℝ) (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1)
    (hb₁ : |b₁| ≤ 1) : |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| ≤ 2 := by
  have h1 : |a₀ * (b₀ + b₁)| ≤ |b₀ + b₁| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha₀
  have h2 : |a₁ * (b₀ - b₁)| ≤ |b₀ - b₁| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha₁
  have h3 : |b₀ + b₁| + |b₀ - b₁| ≤ 2 := by
    rw [abs_le] at hb₀ hb₁
    obtain ⟨hb₀', hb₀''⟩ := hb₀
    obtain ⟨hb₁', hb₁''⟩ := hb₁
    rcases abs_cases (b₀ + b₁) with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
      rcases abs_cases (b₀ - b₁) with ⟨e2, -⟩ | ⟨e2, -⟩ <;> linarith
  calc _ ≤ |a₀ * (b₀ + b₁)| + |a₁ * (b₀ - b₁)| := abs_add_le _ _
    _ ≤ 2 := by linarith

/-- The bilinear CHSH bound on `[-1, 1]⁴`, for each position of the minus sign. -/
lemma chsh_bilinear (A B : Bool → ℝ) (hA : ∀ x, |A x| ≤ 1) (hB : ∀ y, |B y| ≤ 1)
    (x₀ y₀ : Bool) :
    |A true * B true + A true * B false + A false * B true + A false * B false -
      2 * (A x₀ * B y₀)| ≤ 2 := by
  cases x₀ <;> cases y₀
  · have k := chsh_two (A true) (A false) (B true) (B false) (hA _) (hA _) (hB _) (hB _)
    rw [abs_le] at k ⊢; constructor <;> linarith [k.1, k.2]
  · have k := chsh_two (A true) (A false) (B false) (B true) (hA _) (hA _) (hB _) (hB _)
    rw [abs_le] at k ⊢; constructor <;> linarith [k.1, k.2]
  · have k := chsh_two (A false) (A true) (B true) (B false) (hA _) (hA _) (hB _) (hB _)
    rw [abs_le] at k ⊢; constructor <;> linarith [k.1, k.2]
  · have k := chsh_two (A false) (A true) (B false) (B true) (hA _) (hA _) (hB _) (hB _)
    rw [abs_le] at k ⊢; constructor <;> linarith [k.1, k.2]

/-- Linearity of the integral for a double sum over Booleans. -/
lemma sum_sum_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c : Bool → Bool → ℝ)
    (g : Bool → Bool → Ω → ℝ) (hg : ∀ i j, Integrable (g i j) μ) :
    ∑ i, ∑ j, c i j * ∫ ω, g i j ω ∂μ = ∫ ω, ∑ i, ∑ j, c i j * g i j ω ∂μ := by
  rw [integral_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun j _ => (hg i j).const_mul (c i j)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => (hg i j).const_mul (c i j))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul]

theorem chsh_of_local (p : Bool → Bool → Bool → Bool → ℝ) (h : HasLocalModel p) :
    CHSHInequalities p := by
  obtain ⟨Ω, mΩ, μ, hμ, qa, qb, hqa, hqb, hqa0, hqa1, hqb0, hqb1, hrep⟩ := h
  have hsa : ∀ ω x, qa ω x true + qa ω x false = 1 := fun ω x => by
    simpa [Fintype.sum_bool] using hqa1 ω x
  have hsb : ∀ ω y, qb ω y true + qb ω y false = 1 := fun ω y => by
    simpa [Fintype.sum_bool] using hqb1 ω y
  have hint : ∀ x y a b, Integrable (fun ω => qa ω x a * qb ω y b) μ := by
    intro x y a b
    refine Integrable.of_bound (C := 1) ((hqa x a).mul (hqb y b)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    have h1 := hqa0 ω x a
    have h2 := hqb0 ω y b
    have h3 : qa ω x a ≤ 1 := by
      cases a <;> linarith [hsa ω x, hqa0 ω x true, hqa0 ω x false]
    have h4 : qb ω y b ≤ 1 := by
      cases b <;> linarith [hsb ω y, hqb0 ω y true, hqb0 ω y false]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
    linarith [mul_nonneg (sub_nonneg.2 h3) h2]
  have hE : ∀ x y, chshCorrelation p x y =
      ∫ ω, ∑ a, ∑ b, pmValue a * pmValue b * (qa ω x a * qb ω y b) ∂μ := by
    intro x y
    simp only [chshCorrelation, hrep]
    exact sum_sum_integral μ (fun a b => pmValue a * pmValue b)
      (fun a b ω => qa ω x a * qb ω y b) (fun a b => hint x y a b)
  have hEint : ∀ x y, Integrable
      (fun ω => ∑ a, ∑ b, pmValue a * pmValue b * (qa ω x a * qb ω y b)) μ :=
    fun x y => integrable_finsetSum _ (fun a _ => integrable_finsetSum _
      (fun b _ => (hint x y a b).const_mul (pmValue a * pmValue b)))
  intro x₀ y₀
  simp only [hE]
  rw [sum_sum_integral μ _ _ hEint, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 2) (ae_of_all _ fun ω => ?_)).trans (by simp)
  have hAB : ∀ x y, ∑ a, ∑ b, pmValue a * pmValue b * (qa ω x a * qb ω y b) =
      (qa ω x true - qa ω x false) * (qb ω y true - qb ω y false) := by
    intro x y
    simp only [Fintype.sum_bool, pmValue_true, pmValue_false]
    ring
  rw [Real.norm_eq_abs, sgn_sum]
  simp only [hAB]
  exact chsh_bilinear (fun x => qa ω x true - qa ω x false) (fun y => qb ω y true - qb ω y false)
    (fun x => abs_le.mpr ⟨by linarith [hsa ω x, hqa0 ω x true, hqa0 ω x false],
      by linarith [hsa ω x, hqa0 ω x true, hqa0 ω x false]⟩)
    (fun y => abs_le.mpr ⟨by linarith [hsb ω y, hqb0 ω y true, hqb0 ω y false],
      by linarith [hsb ω y, hqb0 ω y true, hqb0 ω y false]⟩) x₀ y₀

/-! ## Joint distribution ⇒ local model -/

theorem local_of_joint (p : Bool → Bool → Bool → Bool → ℝ) (hp : IsCHSHBehavior p)
    (h : HasJointDistribution p) : HasLocalModel p := by
  obtain ⟨P, hP, hmarg⟩ := h
  have htot : ∑ α, ∑ β, P α β = 1 := by
    refine Eq.trans ?_ (hp.normalized false false)
    simp only [← hmarg false false]
    rw [← Finset.sum_fiberwise Finset.univ (fun α : Bool → Bool => α false)
      (fun α => ∑ β, P α β)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    calc ∑ α ∈ Finset.univ.filter (fun α : Bool → Bool => α false = a), ∑ β, P α β
        = ∑ α ∈ Finset.univ.filter (fun α : Bool → Bool => α false = a), ∑ b,
            ∑ β ∈ Finset.univ.filter (fun β : Bool → Bool => β false = b), P α β :=
          Finset.sum_congr rfl (fun α _ =>
            (Finset.sum_fiberwise Finset.univ (fun β : Bool → Bool => β false) (P α)).symm)
      _ = _ := Finset.sum_comm
  have hsum : ∑ ω : (Bool → Bool) × (Bool → Bool), ENNReal.ofReal (P ω.1 ω.2) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hP ω.1 ω.2), Fintype.sum_prod_type', htot,
      ENNReal.ofReal_one]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : PMF ((Bool → Bool) × (Bool → Bool)),
      ∀ ω, ρ ω = ENNReal.ofReal (P ω.1 ω.2) := ⟨PMF.ofFintype _ hsum, fun ω => rfl⟩
  refine ⟨(Bool → Bool) × (Bool → Bool), inferInstance, ρ.toMeasure, inferInstance,
    fun ω x a => if ω.1 x = a then 1 else 0, fun ω y b => if ω.2 y = b then 1 else 0,
    fun x a => measurable_of_finite _, fun y b => measurable_of_finite _,
    fun ω x a => ite_nonneg zero_le_one le_rfl, fun ω x => by simp,
    fun ω y b => ite_nonneg zero_le_one le_rfl, fun ω y => by simp, ?_⟩
  intro x y a b
  rw [PMF.integral_eq_sum, ← hmarg x y a b]
  simp only [hρ, ENNReal.toReal_ofReal, hP, smul_eq_mul, Fintype.sum_prod_type,
    Finset.sum_filter]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  by_cases h1 : α x = a <;> simp [h1]

/-! ## CHSH ⇒ joint distribution -/

/-- Lower end of the allowed range for the `(true, true)` cell of the `(A_x, B₀, B₁)` table at
`A_x = a`. -/
noncomputable def lo (p : Bool → Bool → Bool → Bool → ℝ) (x a : Bool) : ℝ :=
  max 0 (p x true a true - p x false a false)

/-- Upper end of the same range. -/
noncomputable def up (p : Bool → Bool → Bool → Bool → ℝ) (x a : Bool) : ℝ :=
  min (p x false a true) (p x true a true)

lemma lo_cases (p : Bool → Bool → Bool → Bool → ℝ) (x a : Bool) :
    lo p x a = 0 ∨ lo p x a = p x true a true - p x false a false := by
  unfold lo
  rcases max_cases (0 : ℝ) (p x true a true - p x false a false) with ⟨e, -⟩ | ⟨e, -⟩
  exacts [Or.inl e, Or.inr e]

lemma up_cases (p : Bool → Bool → Bool → Bool → ℝ) (x a : Bool) :
    up p x a = p x false a true ∨ up p x a = p x true a true := by
  unfold up
  rcases min_cases (p x false a true) (p x true a true) with ⟨e, -⟩ | ⟨e, -⟩
  exacts [Or.inl e, Or.inr e]

lemma lo_le_up (p : Bool → Bool → Bool → Bool → ℝ) (hp : IsCHSHBehavior p) (x a : Bool) :
    lo p x a ≤ up p x a := by
  have h1 := hp.nonneg x false a true
  have h2 := hp.nonneg x true a true
  have h3 := hp.nonneg x false a false
  have h4 := hp.nonneg x true a false
  have h5 := hp.no_signal_alice x a
  simp only [Fintype.sum_bool] at h5
  unfold lo up
  exact max_le (le_min h1 h2) (le_min (by linarith) (by linarith))

/-- The CHSH inequalities make the two ranges for the common `(true, true)` cell of the
`(B₀, B₁)` table overlap. -/
lemma key (p : Bool → Bool → Bool → Bool → ℝ) (hp : IsCHSHBehavior p)
    (h : CHSHInequalities p) :
    lo p false true + lo p false false ≤ up p true true + up p true false ∧
      lo p true true + lo p true false ≤ up p false true + up p false false := by
  have n1 := hp.nonneg false false false false
  have n2 := hp.nonneg false false false true
  have n3 := hp.nonneg false false true false
  have n4 := hp.nonneg false false true true
  have n5 := hp.nonneg false true false false
  have n6 := hp.nonneg false true false true
  have n7 := hp.nonneg false true true false
  have n8 := hp.nonneg false true true true
  have n9 := hp.nonneg true false false false
  have n10 := hp.nonneg true false false true
  have n11 := hp.nonneg true false true false
  have n12 := hp.nonneg true false true true
  have n13 := hp.nonneg true true false false
  have n14 := hp.nonneg true true false true
  have n15 := hp.nonneg true true true false
  have n16 := hp.nonneg true true true true
  have m1 := hp.normalized false false
  have m2 := hp.normalized false true
  have m3 := hp.normalized true false
  have m4 := hp.normalized true true
  have a1 := hp.no_signal_alice false false
  have a2 := hp.no_signal_alice false true
  have a3 := hp.no_signal_alice true false
  have a4 := hp.no_signal_alice true true
  have b1 := hp.no_signal_bob false false
  have b2 := hp.no_signal_bob false true
  have b3 := hp.no_signal_bob true false
  have b4 := hp.no_signal_bob true true
  simp only [Fintype.sum_bool] at m1 m2 m3 m4 a1 a2 a3 a4 b1 b2 b3 b4
  have c1 := h false false
  have c2 := h false true
  have c3 := h true false
  have c4 := h true true
  rw [sgn_sum, abs_le] at c1 c2 c3 c4
  simp only [chsh_eq] at c1 c2 c3 c4
  obtain ⟨c1, c1'⟩ := c1
  obtain ⟨c2, c2'⟩ := c2
  obtain ⟨c3, c3'⟩ := c3
  obtain ⟨c4, c4'⟩ := c4
  constructor
  · rcases lo_cases p false true with e1 | e1 <;> rcases lo_cases p false false with e2 | e2 <;>
      rcases up_cases p true true with e3 | e3 <;> rcases up_cases p true false with e4 | e4 <;>
      linarith
  · rcases lo_cases p true true with e1 | e1 <;> rcases lo_cases p true false with e2 | e2 <;>
      rcases up_cases p false true with e3 | e3 <;> rcases up_cases p false false with e4 | e4 <;>
      linarith

/-- Two pairs of intervals whose sums overlap: pick points with equal sums. -/
lemma exists_split (l u : Bool → Bool → ℝ) (hlu : ∀ x a, l x a ≤ u x a)
    (h1 : l false true + l false false ≤ u true true + u true false)
    (h2 : l true true + l true false ≤ u false true + u false false) :
    ∃ s : Bool → Bool → ℝ, (∀ x a, l x a ≤ s x a ∧ s x a ≤ u x a) ∧
      s false true + s false false = s true true + s true false := by
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ : ∃ r, l false true + l false false ≤ r ∧
      l true true + l true false ≤ r ∧ r ≤ u false true + u false false ∧
      r ≤ u true true + u true false :=
    ⟨max (l false true + l false false) (l true true + l true false), le_max_left _ _,
      le_max_right _ _, max_le (by linarith [hlu false true, hlu false false]) h2,
      max_le h1 (by linarith [hlu true true, hlu true false])⟩
  have hrx : ∀ x, l x true + l x false ≤ r ∧ r ≤ u x true + u x false := by
    intro x
    cases x
    · exact ⟨hr1, hr3⟩
    · exact ⟨hr2, hr4⟩
  refine ⟨fun x a => cond a (max (l x true) (r - u x false))
    (r - max (l x true) (r - u x false)), ?_, ?_⟩
  · intro x a
    obtain ⟨hx1, hx2⟩ := hrx x
    have e1 : l x true ≤ max (l x true) (r - u x false) := le_max_left _ _
    have e2 : r - u x false ≤ max (l x true) (r - u x false) := le_max_right _ _
    have e3 : max (l x true) (r - u x false) ≤ u x true := max_le (hlu x true) (by linarith)
    have e4 : max (l x true) (r - u x false) ≤ r - l x false :=
      max_le (by linarith) (by linarith [hlu x false])
    cases a
    · simp only [Bool.cond_false]
      constructor <;> linarith
    · simp only [Bool.cond_true]
      constructor <;> linarith
  · simp only [Bool.cond_true, Bool.cond_false]
    ring

/-- The joint table of `(A_x, B₀, B₁)` at `A_x = a`, with `s x a` in the `(true, true)` cell and
the other cells fixed by the pair tables. -/
noncomputable def tab (p : Bool → Bool → Bool → Bool → ℝ) (s : Bool → Bool → ℝ) (x a : Bool) :
    Bool → Bool → ℝ
  | true, true => s x a
  | true, false => p x false a true - s x a
  | false, true => p x true a true - s x a
  | false, false => p x false a false - p x true a true + s x a

lemma tab_nonneg (p : Bool → Bool → Bool → Bool → ℝ) (s : Bool → Bool → ℝ)
    (hs : ∀ x a, lo p x a ≤ s x a ∧ s x a ≤ up p x a) (x a b c : Bool) :
    0 ≤ tab p s x a b c := by
  obtain ⟨h1, h2⟩ := hs x a
  have h3 : 0 ≤ lo p x a := le_max_left _ _
  have h4 : p x true a true - p x false a false ≤ lo p x a := le_max_right _ _
  have h5 : up p x a ≤ p x false a true := min_le_left _ _
  have h6 : up p x a ≤ p x true a true := min_le_right _ _
  cases b <;> cases c <;> simp only [tab] <;> linarith

lemma tab_common (p : Bool → Bool → Bool → Bool → ℝ) (hp : IsCHSHBehavior p)
    (s : Bool → Bool → ℝ) (hsum : s false true + s false false = s true true + s true false)
    (b c : Bool) :
    tab p s false true b c + tab p s false false b c =
      tab p s true true b c + tab p s true false b c := by
  have b1 := hp.no_signal_bob false true
  have b2 := hp.no_signal_bob false false
  have b3 := hp.no_signal_bob true true
  have b4 := hp.no_signal_bob true false
  simp only [Fintype.sum_bool] at b1 b2 b3 b4
  cases b <;> cases c <;> simp only [tab] <;> linarith

lemma tab_marg (p : Bool → Bool → Bool → Bool → ℝ) (hp : IsCHSHBehavior p)
    (s : Bool → Bool → ℝ) (x a b : Bool) :
    tab p s x a b true + tab p s x a b false = p x false a b ∧
      tab p s x a true b + tab p s x a false b = p x true a b := by
  have h := hp.no_signal_alice x a
  simp only [Fintype.sum_bool] at h
  cases b <;> simp only [tab] <;> constructor <;> linarith

/-- Glue two tables of `(A, B₀, B₁)` along their common `(B₀, B₁)` marginal. -/
noncomputable def glueP (q0 q1 : Bool → Bool → Bool → ℝ) (α β : Bool → Bool) : ℝ :=
  q0 (α false) (β false) (β true) * q1 (α true) (β false) (β true) /
    (q0 true (β false) (β true) + q0 false (β false) (β true))

lemma glueP_nonneg (q0 q1 : Bool → Bool → Bool → ℝ) (h0 : ∀ a b c, 0 ≤ q0 a b c)
    (h1 : ∀ a b c, 0 ≤ q1 a b c) (α β : Bool → Bool) : 0 ≤ glueP q0 q1 α β :=
  div_nonneg (mul_nonneg (h0 _ _ _) (h1 _ _ _)) (add_nonneg (h0 _ _ _) (h0 _ _ _))

lemma glueP_marg_false (q0 q1 : Bool → Bool → Bool → ℝ) (h0 : ∀ a b c, 0 ≤ q0 a b c)
    (hR : ∀ b c, q0 true b c + q0 false b c = q1 true b c + q1 false b c)
    (a : Bool) (β : Bool → Bool) :
    ∑ α ∈ Finset.univ.filter (fun α : Bool → Bool => α false = a), glueP q0 q1 α β =
      q0 a (β false) (β true) := by
  rw [sum_filter_false]
  simp only [glueP, Bool.cond_true, Bool.cond_false]
  rw [← add_div, ← mul_add, ← hR]
  by_cases hz : q0 true (β false) (β true) + q0 false (β false) (β true) = 0
  · have ht := h0 true (β false) (β true)
    have hf := h0 false (β false) (β true)
    have hzero : q0 a (β false) (β true) = 0 := by cases a <;> linarith
    rw [hzero, zero_mul, zero_div]
  · rw [mul_div_assoc, div_self hz, mul_one]

lemma glueP_marg_true (q0 q1 : Bool → Bool → Bool → ℝ) (h1 : ∀ a b c, 0 ≤ q1 a b c)
    (hR : ∀ b c, q0 true b c + q0 false b c = q1 true b c + q1 false b c)
    (a : Bool) (β : Bool → Bool) :
    ∑ α ∈ Finset.univ.filter (fun α : Bool → Bool => α true = a), glueP q0 q1 α β =
      q1 a (β false) (β true) := by
  rw [sum_filter_true]
  simp only [glueP, Bool.cond_true, Bool.cond_false]
  rw [← add_div, ← add_mul]
  by_cases hz : q0 true (β false) (β true) + q0 false (β false) (β true) = 0
  · have ht := h1 true (β false) (β true)
    have hf := h1 false (β false) (β true)
    have hRb := hR (β false) (β true)
    have hzero : q1 a (β false) (β true) = 0 := by cases a <;> linarith
    rw [hzero, mul_zero, zero_div]
  · rw [mul_div_right_comm, div_self hz, one_mul]

theorem joint_of_chsh (p : Bool → Bool → Bool → Bool → ℝ) (hp : IsCHSHBehavior p)
    (h : CHSHInequalities p) : HasJointDistribution p := by
  obtain ⟨k1, k2⟩ := key p hp h
  obtain ⟨s, hs, hsum⟩ := exists_split (lo p) (up p) (lo_le_up p hp) k1 k2
  have h0 := tab_nonneg p s hs
  have hc := tab_common p hp s hsum
  have hm := tab_marg p hp s
  refine ⟨glueP (tab p s false) (tab p s true),
    fun α β => glueP_nonneg _ _ (h0 false) (h0 true) α β, ?_⟩
  intro x y a b
  rw [Finset.sum_comm]
  cases x
  · simp only [glueP_marg_false _ _ (h0 false) hc]
    cases y
    · rw [sum_filter_false]; simp only [Bool.cond_true, Bool.cond_false]; exact (hm false a b).1
    · rw [sum_filter_true]; simp only [Bool.cond_true, Bool.cond_false]; exact (hm false a b).2
  · simp only [glueP_marg_true _ _ (h0 true) hc]
    cases y
    · rw [sum_filter_false]; simp only [Bool.cond_true, Bool.cond_false]; exact (hm true a b).1
    · rw [sum_filter_true]; simp only [Bool.cond_true, Bool.cond_false]; exact (hm true a b).2

end FineAux

open FineAux in
/-- **Fine's theorem (1982).** For non-signaling CHSH data, a joint distribution of all four
quantities exists if and only if the eight CHSH inequalities hold. -/
theorem fine (p : Bool → Bool → Bool → Bool → ℝ) (hp : IsCHSHBehavior p) :
    HasJointDistribution p ↔ CHSHInequalities p :=
  ⟨fun h => chsh_of_local p (local_of_joint p hp h), joint_of_chsh p hp⟩

open FineAux in
/-- **Fine's theorem, local-model form.** For non-signaling CHSH data, a local hidden-variable
model exists if and only if the eight CHSH inequalities hold. -/
theorem fine_local (p : Bool → Bool → Bool → Bool → ℝ) (hp : IsCHSHBehavior p) :
    HasLocalModel p ↔ CHSHInequalities p :=
  ⟨chsh_of_local p, fun h => local_of_joint p hp (joint_of_chsh p hp h)⟩

end Physics

#print axioms Physics.fine
#print axioms Physics.fine_local
