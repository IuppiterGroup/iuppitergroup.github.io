-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import Mathlib

/-!
# Zeeman's theorem: causality implies the Lorentz group

E. C. Zeeman, *Causality implies the Lorentz group*, J. Math. Phys. 5 (1964) 490.

Spacetime with `n` space dimensions is `ℝ × ℝⁿ` (time, space), units with `c = 1`.
`x ≤ y` causally when `y` lies in the closed future light cone of `x`.
The definitions and the three statements below are copied verbatim from
`Physics/Spec/ZeemanSpec.lean`.

## Route of the proof of `zeeman`

Write `Q` for the Minkowski form and `B` for its bilinear form. After a translation, `f 0 = 0`.

1. **Light-like separation is order-definable.** For `x ≤ y`, the vector `y - x` is null exactly
   when the order interval `[x, y]` is totally ordered (a timelike interval contains two
   spacelike-separated points). Hence `f` preserves `Q (y - x) = 0` in both directions.
2. **Light rays go onto light rays.** The light ray through `x` and `x + v` (`v` null) is the
   intersection of the light cones at `x` and `x + v`; this uses the elementary fact that a null
   vector `B`-orthogonal to a nonzero null vector is a multiple of it.
3. **Parallel light rays go to parallel light rays.** For two light rays in a common timelike
   plane, each point of the first is null-related to exactly one point of the second. For two
   non-parallel light rays this fails at one explicit point (a short computation with `B`), and
   the property is order-definable, so it transfers. Hence `f` maps every null parallelogram
   `x, x + u, x + w, x + u + w` to a parallelogram.
4. **Additivity (here `n ≥ 2` is used).** The null vectors not parallel to a given null `u` span
   spacetime when there are at least two space dimensions, so `f (x + u) - f x` does not depend
   on `x`; then `f` is additive.
5. **Linearity.** An additive map is `ℚ`-linear; since it also maps the closed future cone into
   itself, a squeeze argument gives `ℝ`-linearity (no continuity assumed).
6. **Conformality.** A linear map sending null vectors to null vectors satisfies
   `Q (L v) = Q (L e₀) · Q v`, and `Q (L e₀) > 0`; dividing by `√(Q (L e₀))` gives an
   orthochronous Lorentz map.

`causal_of_lorentz` uses the reverse Cauchy-Schwarz inequality `B p q ≥ 0` for future causal
`p, q`. `zeeman_fails_one_space_dim` uses the light-cone coordinate `u = t + s`, reparametrized
by the increasing, non-affine bijection `u ↦ u + max u 0`.
-/

namespace Physics

/-- Minkowski spacetime with `n` space dimensions: (time, space). -/
abbrev Spacetime (n : ℕ) := ℝ × EuclideanSpace ℝ (Fin n)

/-- The causal order: `y` is in the closed future light cone of `x`. -/
def CausalLE {n : ℕ} (x y : Spacetime n) : Prop := ‖y.2 - x.2‖ ≤ y.1 - x.1

/-- The Minkowski quadratic form `t² - |x|²`. -/
noncomputable def minkowskiQuad {n : ℕ} (v : Spacetime n) : ℝ := v.1 ^ 2 - ‖v.2‖ ^ 2

/-- A linear map is an orthochronous Lorentz transformation when it preserves the Minkowski
form and sends the time direction to the future. -/
def IsOrthochronousLorentz {n : ℕ} (L : Spacetime n →ₗ[ℝ] Spacetime n) : Prop :=
  (∀ v, minkowskiQuad (L v) = minkowskiQuad v) ∧ 0 < (L (1, 0)).1

namespace ZeemanAux

variable {n : ℕ}

/-! ### The Minkowski bilinear form and the future cone -/

/-- The Minkowski bilinear form associated with `minkowskiQuad`. -/
noncomputable def mB (v w : Spacetime n) : ℝ := v.1 * w.1 - inner ℝ v.2 w.2

/-- Membership in the closed future cone. -/
def InK (v : Spacetime n) : Prop := ‖v.2‖ ≤ v.1

lemma causalLE_iff_InK (x y : Spacetime n) : CausalLE x y ↔ InK (y - x) := Iff.rfl

lemma quad_eq_mB (v : Spacetime n) : minkowskiQuad v = mB v v := by
  simp only [minkowskiQuad, mB, real_inner_self_eq_norm_sq]; ring

lemma mB_comm (v w : Spacetime n) : mB v w = mB w v := by
  simp only [mB, real_inner_comm]; ring

lemma mB_add_left (u v w : Spacetime n) : mB (u + v) w = mB u w + mB v w := by
  simp only [mB, Prod.fst_add, Prod.snd_add, inner_add_left]; ring

lemma mB_add_right (u v w : Spacetime n) : mB u (v + w) = mB u v + mB u w := by
  simp only [mB, Prod.fst_add, Prod.snd_add, inner_add_right]; ring

lemma mB_sub_left (u v w : Spacetime n) : mB (u - v) w = mB u w - mB v w := by
  simp only [mB, Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring

lemma mB_sub_right (u v w : Spacetime n) : mB u (v - w) = mB u v - mB u w := by
  simp only [mB, Prod.fst_sub, Prod.snd_sub, inner_sub_right]; ring

lemma mB_smul_left (c : ℝ) (v w : Spacetime n) : mB (c • v) w = c * mB v w := by
  simp only [mB, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]; ring

lemma mB_smul_right (c : ℝ) (v w : Spacetime n) : mB v (c • w) = c * mB v w := by
  simp only [mB, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right]; ring

lemma mB_neg_left (v w : Spacetime n) : mB (-v) w = -mB v w := by
  simp only [mB, Prod.fst_neg, Prod.snd_neg, inner_neg_left]; ring

lemma mB_zero_left (w : Spacetime n) : mB 0 w = 0 := by
  simp [mB]

lemma quad_add (v w : Spacetime n) :
    minkowskiQuad (v + w) = minkowskiQuad v + 2 * mB v w + minkowskiQuad w := by
  rw [quad_eq_mB, quad_eq_mB, quad_eq_mB, mB_add_left, mB_add_right, mB_add_right, mB_comm w v]
  ring

lemma quad_sub (v w : Spacetime n) :
    minkowskiQuad (v - w) = minkowskiQuad v - 2 * mB v w + minkowskiQuad w := by
  rw [quad_eq_mB, quad_eq_mB, quad_eq_mB, mB_sub_left, mB_sub_right, mB_sub_right, mB_comm w v]
  ring

lemma quad_smul (c : ℝ) (v : Spacetime n) :
    minkowskiQuad (c • v) = c ^ 2 * minkowskiQuad v := by
  rw [quad_eq_mB, quad_eq_mB, mB_smul_left, mB_smul_right]; ring

lemma quad_neg (v : Spacetime n) : minkowskiQuad (-v) = minkowskiQuad v := by
  simp only [minkowskiQuad, Prod.fst_neg, Prod.snd_neg, norm_neg, neg_sq]

/-- A null vector Minkowski-orthogonal to a nonzero null vector `v` is a multiple of `v`. -/
lemma parallel_of_null_orth {v a : Spacetime n} (hv : minkowskiQuad v = 0) (hv0 : v ≠ 0)
    (ha : minkowskiQuad a = 0) (hB : mB a v = 0) : ∃ t : ℝ, a = t • v := by
  simp only [minkowskiQuad] at hv ha
  simp only [mB] at hB
  have hv1 : v.1 ≠ 0 := by
    intro h
    apply hv0
    rw [h] at hv
    have h2 : ‖v.2‖ = 0 := by nlinarith [norm_nonneg v.2]
    exact Prod.ext h (norm_eq_zero.mp h2)
  have hin : inner ℝ a.2 v.2 = a.1 * v.1 := by linarith
  have e1 : ‖a.2‖ ^ 2 = a.1 ^ 2 := by linarith
  have e2 : ‖v.2‖ ^ 2 = v.1 ^ 2 := by linarith
  have key : ‖(v.1 ^ 2) • a.2 - (a.1 * v.1) • v.2‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    rw [hin, e1, e2]; ring
  have h2 : (v.1 ^ 2) • a.2 = (a.1 * v.1) • v.2 := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    exact (pow_eq_zero_iff two_ne_zero).mp key
  have hv2 : v.1 ^ 2 ≠ 0 := pow_ne_zero 2 hv1
  refine ⟨a.1 / v.1, Prod.ext ?_ ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul]
    exact (div_mul_cancel₀ a.1 hv1).symm
  · simp only [Prod.smul_snd]
    calc a.2 = (v.1 ^ 2)⁻¹ • ((v.1 ^ 2) • a.2) := by
          rw [smul_smul, inv_mul_cancel₀ hv2, one_smul]
      _ = (v.1 ^ 2)⁻¹ • ((a.1 * v.1) • v.2) := by rw [h2]
      _ = (a.1 / v.1) • v.2 := by
          rw [smul_smul]; congr 1; field_simp

lemma InK.smul {v : Spacetime n} (hv : InK v) {c : ℝ} (hc : 0 ≤ c) : InK (c • v) := by
  unfold InK at *
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hv hc

lemma InK_smul_iff {a : ℝ} (ha : 0 < a) (v : Spacetime n) : InK (a • v) ↔ InK v := by
  unfold InK
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha]
  constructor
  · intro h; exact le_of_mul_le_mul_left h ha
  · intro h; exact mul_le_mul_of_nonneg_left h ha.le

lemma quad_nonneg_of_InK {p : Spacetime n} (hp : InK p) : 0 ≤ minkowskiQuad p := by
  unfold InK at hp
  simp only [minkowskiQuad]
  nlinarith [mul_le_mul hp hp (norm_nonneg _) ((norm_nonneg _).trans hp)]

lemma mB_nonneg_of_InK {p q : Spacetime n} (hp : InK p) (hq : InK q) : 0 ≤ mB p q := by
  unfold InK at hp hq
  unfold mB
  have h1 := real_inner_le_norm p.2 q.2
  have h2 : ‖p.2‖ * ‖q.2‖ ≤ p.1 * q.1 :=
    mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp)
  linarith

lemma InK_of_sq {p : Spacetime n} (h1 : 0 ≤ p.1) (h2 : 0 ≤ minkowskiQuad p) : InK p := by
  unfold InK
  simp only [minkowskiQuad] at h2
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg p.2]

lemma InK_antisymm {D : Spacetime n} (h1 : InK D) (h2 : InK (-D)) : D = 0 := by
  unfold InK at h1 h2
  simp only [Prod.fst_neg, Prod.snd_neg, norm_neg] at h2
  have hD1 : D.1 = 0 := by linarith [norm_nonneg D.2]
  have hD2 : D.2 = 0 := norm_eq_zero.mp (by linarith [norm_nonneg D.2])
  exact Prod.ext hD1 hD2

/-! ### Lorentz maps preserve the cone (the converse direction) -/

lemma lorentz_mB {L : Spacetime n →ₗ[ℝ] Spacetime n}
    (hQ : ∀ v, minkowskiQuad (L v) = minkowskiQuad v) (v w : Spacetime n) :
    mB (L v) (L w) = mB v w := by
  have h := hQ (v + w)
  rw [map_add, quad_add, quad_add, hQ, hQ] at h
  linarith

lemma lorentz_InK_iff {L : Spacetime n →ₗ[ℝ] Spacetime n} (hL : IsOrthochronousLorentz L)
    (v : Spacetime n) : InK (L v) ↔ InK v := by
  obtain ⟨hQ, hpos⟩ := hL
  have hQw : minkowskiQuad (L (1, 0)) = 1 := by rw [hQ]; simp [minkowskiQuad]
  have hw : InK (L (1, 0)) := InK_of_sq hpos.le (by rw [hQw]; norm_num)
  have hBe : ∀ u, mB (L u) (L (1, 0)) = u.1 := by
    intro u; rw [lorentz_mB hQ]; simp [mB]
  constructor
  · intro hLv
    have h1 : 0 ≤ v.1 := by rw [← hBe v]; exact mB_nonneg_of_InK hLv hw
    have h2 : 0 ≤ minkowskiQuad v := by rw [← hQ]; exact quad_nonneg_of_InK hLv
    exact InK_of_sq h1 h2
  · intro hv
    have h2 : 0 ≤ minkowskiQuad (L v) := by rw [hQ]; exact quad_nonneg_of_InK hv
    by_cases h1 : 0 ≤ (L v).1
    · exact InK_of_sq h1 h2
    · exfalso
      push Not at h1
      have hK : InK (-(L v)) :=
        InK_of_sq (by simp only [Prod.fst_neg]; linarith) (by rw [quad_neg]; exact h2)
      have h3 := mB_nonneg_of_InK hK hw
      rw [mB_neg_left, hBe] at h3
      unfold InK at hv
      have hv1 : v.1 = 0 := by linarith [norm_nonneg v.2]
      have hv2 : v.2 = 0 := norm_eq_zero.mp (by linarith [norm_nonneg v.2])
      have : v = 0 := Prod.ext hv1 hv2
      rw [this, map_zero] at h1
      simp at h1

/-! ### Null separation is definable from the order -/

/-- The order interval `[x, y]` is totally ordered. -/
def Chain (x y : Spacetime n) : Prop :=
  ∀ z w, CausalLE x z → CausalLE z y → CausalLE x w → CausalLE w y →
    CausalLE z w ∨ CausalLE w z

/-- If `a` and `v - a` are future causal and `v` is future null, then `a` lies on the ray of `v`. -/
lemma seg_parallel {v a : Spacetime n} (hv : ‖v.2‖ = v.1) (ha : InK a) (hb : InK (v - a)) :
    ∃ t : ℝ, a = t • v := by
  unfold InK at ha hb
  simp only [Prod.fst_sub, Prod.snd_sub] at hb
  have htri : ‖v.2‖ ≤ ‖a.2‖ + ‖v.2 - a.2‖ := by
    calc ‖v.2‖ = ‖a.2 + (v.2 - a.2)‖ := by congr 1; abel
      _ ≤ ‖a.2‖ + ‖v.2 - a.2‖ := norm_add_le _ _
  have ea : ‖a.2‖ = a.1 := by linarith
  have eb : ‖v.2 - a.2‖ = v.1 - a.1 := by linarith
  by_cases hv0 : v = 0
  · refine ⟨0, ?_⟩
    subst hv0
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, norm_neg] at eb
    have h1 : a.1 = 0 := by linarith [norm_nonneg a.2]
    have h2 : a.2 = 0 := norm_eq_zero.mp (by linarith)
    rw [zero_smul]; exact Prod.ext h1 h2
  · have hqv : minkowskiQuad v = 0 := by simp only [minkowskiQuad, hv]; ring
    have hqa : minkowskiQuad a = 0 := by simp only [minkowskiQuad, ea]; ring
    have hq : minkowskiQuad (v - a) = 0 := by
      simp only [minkowskiQuad, Prod.fst_sub, Prod.snd_sub, eb]; ring
    rw [quad_sub, hqv, hqa] at hq
    have hB : mB a v = 0 := by rw [mB_comm]; linarith
    exact parallel_of_null_orth hqv hv0 hqa hB

lemma chain_of_null {x y : Spacetime n} (h : ‖y.2 - x.2‖ = y.1 - x.1) : Chain x y := by
  intro z w hxz hzy hxw hwy
  have hv : ‖(y - x).2‖ = (y - x).1 := h
  have hvK : InK (y - x) := le_of_eq h
  have e1 : y - x - (z - x) = y - z := by abel
  have e2 : y - x - (w - x) = y - w := by abel
  obtain ⟨t, ht⟩ := seg_parallel (a := z - x) hv hxz (by rw [e1]; exact hzy)
  obtain ⟨t', ht'⟩ := seg_parallel (a := w - x) hv hxw (by rw [e2]; exact hwy)
  rcases le_total t t' with htt | htt
  · left
    show InK (w - z)
    have : w - z = (t' - t) • (y - x) := by rw [sub_smul, ← ht, ← ht']; abel
    rw [this]; exact hvK.smul (by linarith)
  · right
    show InK (z - w)
    have : z - w = (t - t') • (y - x) := by rw [sub_smul, ← ht, ← ht']; abel
    rw [this]; exact hvK.smul (by linarith)

lemma exists_unit (hn : 1 ≤ n) : ∃ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩

/-- A timelike order interval contains two incomparable points. -/
lemma null_of_chain (hn : 1 ≤ n) {x y : Spacetime n} (hxy : CausalLE x y) (hc : Chain x y) :
    ‖y.2 - x.2‖ = y.1 - x.1 := by
  by_contra hne
  have hlt : ‖y.2 - x.2‖ < y.1 - x.1 := lt_of_le_of_ne hxy hne
  obtain ⟨e, he⟩ := exists_unit hn
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (y.1 - x.1 - ‖y.2 - x.2‖) / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hbound : ∀ s : ℝ, |s| = ε →
      ‖(1 / 2 : ℝ) • (y.2 - x.2) + s • e‖ ≤ (y.1 - x.1) / 2 := by
    intro s hs
    calc ‖(1 / 2 : ℝ) • (y.2 - x.2) + s • e‖
        ≤ ‖(1 / 2 : ℝ) • (y.2 - x.2)‖ + ‖s • e‖ := norm_add_le _ _
      _ = (1 / 2) * ‖y.2 - x.2‖ + ε := by
          rw [norm_smul, norm_smul, he, Real.norm_eq_abs, Real.norm_eq_abs, hs]; norm_num
      _ = (y.1 - x.1) / 2 := by rw [hε]; ring
  have hz1 : CausalLE x ((x.1 + (y.1 - x.1) / 2,
      x.2 + (1 / 2 : ℝ) • (y.2 - x.2) + ε • e) : Spacetime n) := by
    show ‖x.2 + (1 / 2 : ℝ) • (y.2 - x.2) + ε • e - x.2‖ ≤ x.1 + (y.1 - x.1) / 2 - x.1
    have e1 : x.2 + (1 / 2 : ℝ) • (y.2 - x.2) + ε • e - x.2
        = (1 / 2 : ℝ) • (y.2 - x.2) + ε • e := by abel
    rw [e1]
    have := hbound ε (abs_of_pos hε0)
    linarith
  have hz2 : CausalLE ((x.1 + (y.1 - x.1) / 2,
      x.2 + (1 / 2 : ℝ) • (y.2 - x.2) + ε • e) : Spacetime n) y := by
    show ‖y.2 - (x.2 + (1 / 2 : ℝ) • (y.2 - x.2) + ε • e)‖ ≤ y.1 - (x.1 + (y.1 - x.1) / 2)
    have e1 : y.2 - (x.2 + (1 / 2 : ℝ) • (y.2 - x.2) + ε • e)
        = (1 / 2 : ℝ) • (y.2 - x.2) + (-ε) • e := by module
    rw [e1]
    have := hbound (-ε) (by rw [abs_neg, abs_of_pos hε0])
    linarith
  have hw1 : CausalLE x ((x.1 + (y.1 - x.1) / 2,
      x.2 + (1 / 2 : ℝ) • (y.2 - x.2) - ε • e) : Spacetime n) := by
    show ‖x.2 + (1 / 2 : ℝ) • (y.2 - x.2) - ε • e - x.2‖ ≤ x.1 + (y.1 - x.1) / 2 - x.1
    have e1 : x.2 + (1 / 2 : ℝ) • (y.2 - x.2) - ε • e - x.2
        = (1 / 2 : ℝ) • (y.2 - x.2) + (-ε) • e := by module
    rw [e1]
    have := hbound (-ε) (by rw [abs_neg, abs_of_pos hε0])
    linarith
  have hw2 : CausalLE ((x.1 + (y.1 - x.1) / 2,
      x.2 + (1 / 2 : ℝ) • (y.2 - x.2) - ε • e) : Spacetime n) y := by
    show ‖y.2 - (x.2 + (1 / 2 : ℝ) • (y.2 - x.2) - ε • e)‖ ≤ y.1 - (x.1 + (y.1 - x.1) / 2)
    have e1 : y.2 - (x.2 + (1 / 2 : ℝ) • (y.2 - x.2) - ε • e)
        = (1 / 2 : ℝ) • (y.2 - x.2) + ε • e := by module
    rw [e1]
    have := hbound ε (abs_of_pos hε0)
    linarith
  have h2e : |2 * ε| = 2 * ε := abs_of_pos (by linarith)
  rcases hc _ _ hz1 hz2 hw1 hw2 with h | h
  · have h' : ‖(x.2 + (1 / 2 : ℝ) • (y.2 - x.2) - ε • e)
        - (x.2 + (1 / 2 : ℝ) • (y.2 - x.2) + ε • e)‖
        ≤ (x.1 + (y.1 - x.1) / 2) - (x.1 + (y.1 - x.1) / 2) := h
    have e1 : (x.2 + (1 / 2 : ℝ) • (y.2 - x.2) - ε • e)
        - (x.2 + (1 / 2 : ℝ) • (y.2 - x.2) + ε • e) = (-(2 * ε)) • e := by module
    rw [e1, norm_smul, he, Real.norm_eq_abs, abs_neg, h2e] at h'
    linarith
  · have h' : ‖(x.2 + (1 / 2 : ℝ) • (y.2 - x.2) + ε • e)
        - (x.2 + (1 / 2 : ℝ) • (y.2 - x.2) - ε • e)‖
        ≤ (x.1 + (y.1 - x.1) / 2) - (x.1 + (y.1 - x.1) / 2) := h
    have e1 : (x.2 + (1 / 2 : ℝ) • (y.2 - x.2) + ε • e)
        - (x.2 + (1 / 2 : ℝ) • (y.2 - x.2) - ε • e) = (2 * ε) • e := by module
    rw [e1, norm_smul, he, Real.norm_eq_abs, h2e] at h'
    linarith

/-- Null separation in order-theoretic terms (needs at least one space dimension). -/
lemma null_iff_chain (hn : 1 ≤ n) (x y : Spacetime n) :
    minkowskiQuad (y - x) = 0 ↔ (CausalLE x y ∧ Chain x y) ∨ (CausalLE y x ∧ Chain y x) := by
  constructor
  · intro h
    simp only [minkowskiQuad, Prod.fst_sub, Prod.snd_sub] at h
    rcases le_total 0 (y.1 - x.1) with h0 | h0
    · have e : ‖y.2 - x.2‖ = y.1 - x.1 :=
        (sq_eq_sq₀ (norm_nonneg _) h0).mp (by linarith)
      exact Or.inl ⟨le_of_eq e, chain_of_null e⟩
    · have e : ‖x.2 - y.2‖ = x.1 - y.1 := by
        rw [norm_sub_rev]
        refine (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp ?_
        rw [show (x.1 - y.1) ^ 2 = (y.1 - x.1) ^ 2 by ring]; linarith
      exact Or.inr ⟨le_of_eq e, chain_of_null e⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have e := null_of_chain hn h1 h2
      simp only [minkowskiQuad, Prod.fst_sub, Prod.snd_sub, e]; ring
    · have e := null_of_chain hn h1 h2
      rw [norm_sub_rev] at e
      simp only [minkowskiQuad, Prod.fst_sub, Prod.snd_sub, e]; ring

section Transfer

variable {f : Spacetime n → Spacetime n}

lemma chain_map (hsurj : Function.Surjective f)
    (h : ∀ x y, CausalLE x y ↔ CausalLE (f x) (f y)) (x y : Spacetime n) :
    Chain x y ↔ Chain (f x) (f y) := by
  constructor
  · intro hc Z W h1 h2 h3 h4
    obtain ⟨z, rfl⟩ := hsurj Z
    obtain ⟨w, rfl⟩ := hsurj W
    rcases hc z w ((h _ _).2 h1) ((h _ _).2 h2) ((h _ _).2 h3) ((h _ _).2 h4) with h5 | h5
    · exact Or.inl ((h _ _).1 h5)
    · exact Or.inr ((h _ _).1 h5)
  · intro hc z w h1 h2 h3 h4
    rcases hc (f z) (f w) ((h _ _).1 h1) ((h _ _).1 h2) ((h _ _).1 h3) ((h _ _).1 h4)
      with h5 | h5
    · exact Or.inl ((h _ _).2 h5)
    · exact Or.inr ((h _ _).2 h5)

/-- A causal automorphism preserves null separation in both directions. -/
lemma null_map (hn : 1 ≤ n) (hsurj : Function.Surjective f)
    (h : ∀ x y, CausalLE x y ↔ CausalLE (f x) (f y)) (x y : Spacetime n) :
    minkowskiQuad (f y - f x) = 0 ↔ minkowskiQuad (y - x) = 0 := by
  rw [null_iff_chain hn, null_iff_chain hn, ← h, ← h, ← chain_map hsurj h,
    ← chain_map hsurj h]

/-! ### Light rays go to light rays -/

lemma line_fwd (hinj : Function.Injective f)
    (hnul : ∀ x y, minkowskiQuad (f y - f x) = 0 ↔ minkowskiQuad (y - x) = 0)
    {x v : Spacetime n} (hv : minkowskiQuad v = 0) (hv0 : v ≠ 0) (t : ℝ) :
    ∃ s : ℝ, f (x + t • v) = f x + s • (f (x + v) - f x) := by
  have hW : minkowskiQuad (f (x + v) - f x) = 0 :=
    (hnul x (x + v)).2 (by rwa [add_sub_cancel_left])
  have hW0 : f (x + v) - f x ≠ 0 := by
    intro h0
    apply hv0
    have := hinj (sub_eq_zero.mp h0)
    simpa using this
  have ha : minkowskiQuad (f (x + t • v) - f x) = 0 :=
    (hnul x _).2 (by rw [add_sub_cancel_left, quad_smul, hv, mul_zero])
  have hb : minkowskiQuad (f (x + t • v) - f x - (f (x + v) - f x)) = 0 := by
    rw [sub_sub_sub_cancel_right, hnul]
    have : x + t • v - (x + v) = (t - 1) • v := by rw [sub_smul, one_smul]; abel
    rw [this, quad_smul, hv, mul_zero]
  have hB : mB (f (x + t • v) - f x) (f (x + v) - f x) = 0 := by
    rw [quad_sub, ha, hW] at hb; linarith
  obtain ⟨s, hs⟩ := parallel_of_null_orth hW hW0 ha hB
  exact ⟨s, by rw [← hs]; abel⟩

lemma line_bwd (hsurj : Function.Surjective f)
    (hnul : ∀ x y, minkowskiQuad (f y - f x) = 0 ↔ minkowskiQuad (y - x) = 0)
    {x v : Spacetime n} (hv : minkowskiQuad v = 0) (hv0 : v ≠ 0) (s : ℝ) :
    ∃ t : ℝ, f (x + t • v) = f x + s • (f (x + v) - f x) := by
  have hW : minkowskiQuad (f (x + v) - f x) = 0 :=
    (hnul x (x + v)).2 (by rwa [add_sub_cancel_left])
  obtain ⟨z, hz⟩ := hsurj (f x + s • (f (x + v) - f x))
  have h1 : minkowskiQuad (z - x) = 0 := by
    rw [← hnul, hz, add_sub_cancel_left, quad_smul, hW, mul_zero]
  have h2 : minkowskiQuad (z - x - v) = 0 := by
    have e : z - x - v = z - (x + v) := by abel
    rw [e, ← hnul, hz]
    have e2 : f x + s • (f (x + v) - f x) - f (x + v) = (s - 1) • (f (x + v) - f x) := by
      rw [sub_smul, one_smul]; abel
    rw [e2, quad_smul, hW, mul_zero]
  have hB : mB (z - x) v = 0 := by rw [quad_sub, h1, hv] at h2; linarith
  obtain ⟨t, ht⟩ := parallel_of_null_orth hv hv0 h1 hB
  refine ⟨t, ?_⟩
  rw [← ht, show x + (z - x) = z by abel, hz]

/-! ### Parallel light rays go to parallel light rays -/

/-- Two non-parallel null lines: some point of the first is null-related to no point or to
every point of the second, so the null correspondence cannot be a bijection. -/
lemma not_unique_partner {A A' d : Spacetime n} (hA : minkowskiQuad A = 0)
    (hA' : minkowskiQuad A' = 0) (hB : mB A A' ≠ 0)
    (hex : ∀ s : ℝ, ∃ s' : ℝ, minkowskiQuad (d + s' • A' - s • A) = 0)
    (huniq : ∀ s s₁ s₂ : ℝ, minkowskiQuad (d + s₁ • A' - s • A) = 0 →
      minkowskiQuad (d + s₂ • A' - s • A) = 0 → s₁ = s₂) : False := by
  have hexp : ∀ s s' : ℝ, minkowskiQuad (d + s' • A' - s • A) = minkowskiQuad d
      + 2 * s' * mB d A' - 2 * s * mB d A - 2 * s * s' * mB A A' := by
    intro s s'
    rw [quad_sub, quad_add, quad_smul, quad_smul, hA, hA']
    simp only [mB_add_left, mB_smul_left, mB_smul_right]
    rw [mB_comm A' A]
    ring
  obtain ⟨s', hs'⟩ := hex (mB d A' / mB A A')
  have h1 : minkowskiQuad (d + (s' + 1) • A' - (mB d A' / mB A A') • A) = 0 := by
    rw [hexp] at hs' ⊢
    have e : mB d A' / mB A A' * mB A A' = mB d A' := div_mul_cancel₀ _ hB
    linear_combination hs' - 2 * e
  have := huniq _ s' (s' + 1) hs' h1
  linarith

lemma image_parallel (hinj : Function.Injective f) (hsurj : Function.Surjective f)
    (hnul : ∀ x y, minkowskiQuad (f y - f x) = 0 ↔ minkowskiQuad (y - x) = 0)
    {x u w : Spacetime n} (hu : minkowskiQuad u = 0) (hw : minkowskiQuad w = 0)
    (huw : mB u w ≠ 0) :
    ∃ α : ℝ, f (x + w + u) - f (x + w) = α • (f (x + u) - f x) := by
  have hu0 : u ≠ 0 := by rintro rfl; exact huw (mB_zero_left w)
  have hA : minkowskiQuad (f (x + u) - f x) = 0 :=
    (hnul _ _).2 (by rwa [add_sub_cancel_left])
  have hA' : minkowskiQuad (f (x + w + u) - f (x + w)) = 0 :=
    (hnul _ _).2 (by rwa [add_sub_cancel_left])
  have hA0 : f (x + u) - f x ≠ 0 := by
    intro h0; apply hu0; have := hinj (sub_eq_zero.mp h0); simpa using this
  have hA'0 : f (x + w + u) - f (x + w) ≠ 0 := by
    intro h0; apply hu0; have := hinj (sub_eq_zero.mp h0); simpa using this
  have key : mB (f (x + w + u) - f (x + w)) (f (x + u) - f x) = 0 := by
    by_contra hne
    refine not_unique_partner (d := f (x + w) - f x) hA hA' (by rwa [mB_comm]) ?_ ?_
    · intro s
      obtain ⟨t, ht⟩ := line_bwd hsurj hnul (x := x) hu hu0 s
      obtain ⟨s', hs'⟩ := line_fwd hinj hnul (x := x + w) hu hu0 t
      refine ⟨s', ?_⟩
      have e : f (x + w) - f x + s' • (f (x + w + u) - f (x + w)) - s • (f (x + u) - f x)
          = f (x + w + t • u) - f (x + t • u) := by rw [hs', ht]; abel
      rw [e, hnul]
      have e2 : x + w + t • u - (x + t • u) = w := by abel
      rw [e2, hw]
    · intro s s₁ s₂ h₁ h₂
      obtain ⟨t, ht⟩ := line_bwd hsurj hnul (x := x) hu hu0 s
      have step : ∀ s'' : ℝ, minkowskiQuad (f (x + w) - f x
          + s'' • (f (x + w + u) - f (x + w)) - s • (f (x + u) - f x)) = 0 →
          f (x + w) + s'' • (f (x + w + u) - f (x + w)) = f (x + w + t • u) := by
        intro s'' h
        obtain ⟨t'', ht''⟩ := line_bwd hsurj hnul (x := x + w) hu hu0 s''
        have e : f (x + w) - f x + s'' • (f (x + w + u) - f (x + w)) - s • (f (x + u) - f x)
            = f (x + w + t'' • u) - f (x + t • u) := by rw [ht'', ht]; abel
        rw [e, hnul] at h
        have e2 : x + w + t'' • u - (x + t • u) = w + (t'' - t) • u := by rw [sub_smul]; abel
        rw [e2, quad_add, quad_smul, hw, hu, mB_smul_right, mB_comm w u] at h
        have h3 : (t'' - t) * mB u w = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h4 | h4
        · rw [← ht'', show t'' = t by linarith]
        · exact absurd h4 huw
      have e3 : s₁ • (f (x + w + u) - f (x + w)) = s₂ • (f (x + w + u) - f (x + w)) :=
        add_left_cancel ((step s₁ h₁).trans (step s₂ h₂).symm)
      have e4 : (s₁ - s₂) • (f (x + w + u) - f (x + w)) = 0 := by rw [sub_smul, e3, sub_self]
      rcases smul_eq_zero.mp e4 with h | h
      · linarith
      · exact absurd h hA'0
  exact parallel_of_null_orth hA hA0 hA' key

/-- Null parallelograms are preserved. -/
lemma parallelogram (hinj : Function.Injective f) (hsurj : Function.Surjective f)
    (hnul : ∀ x y, minkowskiQuad (f y - f x) = 0 ↔ minkowskiQuad (y - x) = 0)
    {x u w : Spacetime n} (hu : minkowskiQuad u = 0) (hw : minkowskiQuad w = 0)
    (huw : mB u w ≠ 0) :
    f (x + u + w) = f (x + u) + f (x + w) - f x := by
  obtain ⟨α, hα⟩ := image_parallel hinj hsurj hnul (x := x) hu hw huw
  obtain ⟨β, hβ⟩ := image_parallel hinj hsurj hnul (x := x) hw hu (by rwa [mB_comm])
  rw [add_right_comm x w u] at hα
  by_cases hα1 : α = 1
  · rw [hα1, one_smul, sub_eq_iff_eq_add] at hα
    rw [hα]; abel
  · exfalso
    have key : (α - 1) • (f (x + u) - f x) = (β - 1) • (f (x + w) - f x) := by
      rw [sub_smul, sub_smul, one_smul, one_smul, ← hα, ← hβ]; abel
    have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    have hA : f (x + u) - f x = ((β - 1) / (α - 1)) • (f (x + w) - f x) := by
      rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ hsub, one_smul]
    have hBv : minkowskiQuad (f (x + w) - f x) = 0 :=
      (hnul _ _).2 (by rwa [add_sub_cancel_left])
    have h1 : minkowskiQuad (f (x + u) - f (x + w)) = 0 := by
      have e : f (x + u) - f (x + w) = ((β - 1) / (α - 1) - 1) • (f (x + w) - f x) := by
        rw [sub_smul, one_smul, ← hA]; abel
      rw [e, quad_smul, hBv, mul_zero]
    rw [hnul] at h1
    have e : x + u - (x + w) = u - w := by abel
    rw [e, quad_sub, hu, hw] at h1
    exact huw (by linarith)

end Transfer

/-! ### From null parallelograms to additivity (uses two space dimensions) -/

lemma span_induct (hn : 1 ≤ n) (P : Spacetime n → Prop) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hgen : ∀ (c : ℝ) (e : EuclideanSpace ℝ (Fin n)), ‖e‖ = 1 → P (c • ((1 : ℝ), e))) :
    ∀ y, P y := by
  rintro ⟨s, p⟩
  obtain ⟨e₀, he₀⟩ := exists_unit hn
  have hs : P (s, 0) := by
    have e : ((s, 0) : Spacetime n) = (s / 2) • ((1 : ℝ), e₀) + (s / 2) • ((1 : ℝ), -e₀) := by
      refine Prod.ext ?_ ?_
      · simp
      · simp
    rw [e]; exact hadd _ _ (hgen _ _ he₀) (hgen _ _ (by rwa [norm_neg]))
  have hp : P (0, p) := by
    by_cases hp0 : p = 0
    · rw [hp0, Prod.mk_zero_zero]; exact h0
    · have hc : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
      have hê : ‖‖p‖⁻¹ • p‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc]
      have e : ((0, p) : Spacetime n) = (‖p‖ / 2) • ((1 : ℝ), ‖p‖⁻¹ • p)
          + (-(‖p‖ / 2)) • ((1 : ℝ), -(‖p‖⁻¹ • p)) := by
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add, Prod.smul_snd]
          have : (‖p‖ / 2) • (‖p‖⁻¹ • p) + (-(‖p‖ / 2)) • (-(‖p‖⁻¹ • p))
              = (‖p‖ * ‖p‖⁻¹) • p := by module
          rw [this, mul_inv_cancel₀ hc, one_smul]
      rw [e]; exact hadd _ _ (hgen _ _ hê) (hgen _ _ (by rwa [norm_neg]))
  have e : ((s, p) : Spacetime n) = (s, 0) + (0, p) := by simp
  rw [e]; exact hadd _ _ hs hp

lemma eq_of_inner_eq_one {e e' : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (h : inner ℝ e e' = (1 : ℝ)) : e = e' := by
  have : ‖e - e'‖ ^ 2 = 0 := by rw [norm_sub_sq_real, he, he', h]; norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this))

lemma exists_unit_not_pm (hn : 2 ≤ n) (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    ∃ e' : EuclideanSpace ℝ (Fin n), ‖e'‖ = 1 ∧ inner ℝ e e' ≠ (1 : ℝ) ∧
      inner ℝ e e' ≠ (-1 : ℝ) := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  obtain ⟨e₀, he₀def⟩ : ∃ e₀ : EuclideanSpace ℝ (Fin n),
      e₀ = EuclideanSpace.single ⟨0, h0⟩ 1 := ⟨_, rfl⟩
  obtain ⟨e₁, he₁def⟩ : ∃ e₁ : EuclideanSpace ℝ (Fin n),
      e₁ = EuclideanSpace.single ⟨1, h1⟩ 1 := ⟨_, rfl⟩
  have he₀ : ‖e₀‖ = 1 := by simp [he₀def]
  have he₁ : ‖e₁‖ = 1 := by simp [he₁def]
  have h01 : inner ℝ e₀ e₁ = (0 : ℝ) := by
    simp [he₀def, he₁def, EuclideanSpace.inner_single_left]
  by_cases h : inner ℝ e e₀ ≠ (1 : ℝ) ∧ inner ℝ e e₀ ≠ (-1 : ℝ)
  · exact ⟨e₀, he₀, h.1, h.2⟩
  · refine ⟨e₁, he₁, ?_⟩
    have hpm : e = e₀ ∨ e = -e₀ := by
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h
      · exact Or.inl (eq_of_inner_eq_one he he₀ h)
      · refine Or.inr (eq_of_inner_eq_one he (by rw [norm_neg, he₀]) ?_)
        rw [inner_neg_right, h]; norm_num
    have : inner ℝ e e₁ = (0 : ℝ) := by
      rcases hpm with rfl | rfl
      · exact h01
      · rw [inner_neg_left, h01, neg_zero]
    rw [this]; norm_num

section Additive

variable {f : Spacetime n → Spacetime n}

lemma delta_const (hn : 2 ≤ n)
    (hpar : ∀ x u w : Spacetime n, minkowskiQuad u = 0 → minkowskiQuad w = 0 → mB u w ≠ 0 →
      f (x + u + w) = f (x + u) + f (x + w) - f x)
    {u : Spacetime n} (hu : minkowskiQuad u = 0) :
    ∀ y x, f (x + y + u) - f (x + y) = f (x + u) - f x := by
  by_cases hu0 : u = 0
  · intro y x; simp [hu0]
  have hadd : ∀ a b : Spacetime n, (∀ x, f (x + a + u) - f (x + a) = f (x + u) - f x) →
      (∀ x, f (x + b + u) - f (x + b) = f (x + u) - f x) →
      (∀ x, f (x + (a + b) + u) - f (x + (a + b)) = f (x + u) - f x) := by
    intro a b ha hb x
    rw [← add_assoc, hb (x + a), ha x]
  have hG : ∀ w, minkowskiQuad w = 0 → mB u w ≠ 0 → ∀ c : ℝ,
      ∀ x, f (x + c • w + u) - f (x + c • w) = f (x + u) - f x := by
    intro w hw hB c x
    by_cases hc : c = 0
    · simp [hc]
    · have h := hpar x u (c • w) hu (by rw [quad_smul, hw, mul_zero])
        (by rw [mB_smul_right]; exact mul_ne_zero hc hB)
      rw [add_right_comm x u (c • w)] at h
      rw [h]; abel
  have hnull1 : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      minkowskiQuad (((1 : ℝ), e) : Spacetime n) = 0 := by
    intro e he; simp [minkowskiQuad, he]
  refine span_induct (by omega) (fun y => ∀ x, f (x + y + u) - f (x + y) = f (x + u) - f x)
    (fun x => by simp) hadd ?_
  intro c e he
  show ∀ x, f (x + c • ((1 : ℝ), e) + u) - f (x + c • ((1 : ℝ), e)) = f (x + u) - f x
  by_cases hB : mB u ((1 : ℝ), e) = 0
  · obtain ⟨α, hα⟩ := parallel_of_null_orth hu hu0 (hnull1 e he) (by rw [mB_comm]; exact hB)
    have hα0 : α ≠ 0 := by
      rintro rfl
      have := congrArg Prod.fst hα
      simp at this
    have hu_eq : u = α⁻¹ • ((1 : ℝ), e) := by
      rw [hα, smul_smul, inv_mul_cancel₀ hα0, one_smul]
    obtain ⟨e', he', h1, h2⟩ := exists_unit_not_pm hn e he
    have hmB : ∀ a : EuclideanSpace ℝ (Fin n),
        mB u ((1 : ℝ), a) = α⁻¹ * (1 - inner ℝ e a) := by
      intro a; rw [hu_eq, mB_smul_left]; simp [mB]
    have hB1 : mB u ((1 : ℝ), e') ≠ 0 := by
      rw [hmB]; exact mul_ne_zero (inv_ne_zero hα0) (sub_ne_zero.mpr (Ne.symm h1))
    have hB2 : mB u ((1 : ℝ), -e') ≠ 0 := by
      rw [hmB, inner_neg_right]
      refine mul_ne_zero (inv_ne_zero hα0) ?_
      intro h3; apply h2; linarith
    have hB3 : mB u ((1 : ℝ), -e) ≠ 0 := by
      rw [hmB, inner_neg_right, real_inner_self_eq_norm_sq, he]
      refine mul_ne_zero (inv_ne_zero hα0) ?_
      norm_num
    have hdec : c • ((1 : ℝ), e) = c • ((1 : ℝ), e') + c • ((1 : ℝ), -e')
        + (-c) • ((1 : ℝ), -e) := by
      refine Prod.ext ?_ ?_
      · simp
      · simp
    rw [hdec]
    exact hadd _ _ (hadd _ _ (hG _ (hnull1 e' he') hB1 c)
      (hG _ (hnull1 (-e') (by rwa [norm_neg])) hB2 c))
      (hG _ (hnull1 (-e) (by rwa [norm_neg])) hB3 (-c))
  · exact hG _ (hnull1 e he) hB c

lemma additive (hn : 2 ≤ n)
    (hpar : ∀ x u w : Spacetime n, minkowskiQuad u = 0 → minkowskiQuad w = 0 → mB u w ≠ 0 →
      f (x + u + w) = f (x + u) + f (x + w) - f x)
    (hf0 : f 0 = 0) : ∀ x y, f (x + y) = f x + f y := by
  have hnull_add : ∀ u, minkowskiQuad u = 0 → ∀ y, f (y + u) = f y + f u := by
    intro u hu y
    have h := delta_const hn hpar hu y 0
    simp only [zero_add, hf0, sub_zero] at h
    rw [← h]; abel
  intro x y
  revert x
  refine span_induct (by omega) (fun y => ∀ x, f (x + y) = f x + f y) ?_ ?_ ?_ y
  · intro x; simp [hf0]
  · intro a b ha hb x
    have ha' : ∀ x, f (x + a) = f x + f a := ha
    have hb' : ∀ x, f (x + b) = f x + f b := hb
    rw [← add_assoc, hb' (x + a), ha' x, hb' a]; abel
  · intro c e he x
    exact hnull_add _ (by rw [quad_smul]; simp [minkowskiQuad, he]) x

end Additive

/-! ### Additive and order preserving implies linear -/

lemma InK_of_approx {D F : Spacetime n}
    (h : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < ε ∧ InK (D + η • F)) : InK D := by
  by_contra hD
  unfold InK at hD
  push Not at hD
  have hM : 0 < ‖F.2‖ + |F.1| + 1 := by positivity
  obtain ⟨η, hη0, hηε, hK⟩ :=
    h ((‖D.2‖ - D.1) / (‖F.2‖ + |F.1| + 1)) (div_pos (by linarith) hM)
  unfold InK at hK
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hK
  have h1 : ‖D.2‖ ≤ ‖D.2 + η • F.2‖ + η * ‖F.2‖ := by
    have := norm_sub_le (D.2 + η • F.2) (η • F.2)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hη0] at this
    exact this
  have h2 : η * (‖F.2‖ + |F.1| + 1) < ‖D.2‖ - D.1 := by rwa [lt_div_iff₀ hM] at hηε
  have h3 : η * F.1 ≤ η * |F.1| := mul_le_mul_of_nonneg_left (le_abs_self _) hη0.le
  have e : η * (‖F.2‖ + |F.1| + 1) = η * ‖F.2‖ + η * |F.1| + η := by ring
  linarith

lemma map_smul_of_additive_monotone {g : Spacetime n → Spacetime n}
    (hadd : ∀ x y, g (x + y) = g x + g y) (hmono : ∀ v, InK v → InK (g v))
    (c : ℝ) (x : Spacetime n) : g (c • x) = c • g x := by
  let G : Spacetime n →+ Spacetime n := AddMonoidHom.mk' g hadd
  have hq : ∀ (q : ℚ) (v : Spacetime n), g ((q : ℝ) • v) = (q : ℝ) • g v :=
    fun q v => map_ratCast_smul G ℝ ℝ q v
  have hsub : ∀ v w, g (v - w) = g v - g w := fun v w => map_sub G v w
  have hK : ∀ v, InK v → g (c • v) = c • g v := by
    intro v hv
    have hD1 : InK (g (c • v) - c • g v) := by
      apply InK_of_approx (F := g v)
      intro ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c - ε < c by linarith)
      refine ⟨c - q, by linarith, by linarith, ?_⟩
      have e : g (c • v) - c • g v + (c - (q : ℝ)) • g v = g ((c - (q : ℝ)) • v) := by
        rw [sub_smul c (q : ℝ) v, hsub, hq, sub_smul]; abel
      rw [e]; exact hmono _ (hv.smul (by linarith))
    have hD2 : InK (-(g (c • v) - c • g v)) := by
      apply InK_of_approx (F := g v)
      intro ε hε
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show c < c + ε by linarith)
      refine ⟨r - c, by linarith, by linarith, ?_⟩
      have e : -(g (c • v) - c • g v) + ((r : ℝ) - c) • g v = g (((r : ℝ) - c) • v) := by
        rw [sub_smul (r : ℝ) c v, hsub, hq, sub_smul]; abel
      rw [e]; exact hmono _ (hv.smul (by linarith))
    exact sub_eq_zero.mp (InK_antisymm hD1 hD2)
  obtain ⟨T, hT⟩ : ∃ T : Spacetime n, T = ((|x.1| + ‖x.2‖ : ℝ), 0) := ⟨_, rfl⟩
  have h1 : InK (x + T) := by
    unfold InK; rw [hT]; simp only [Prod.fst_add, Prod.snd_add, add_zero]
    linarith [neg_abs_le x.1]
  have h2 : InK T := by
    unfold InK; rw [hT]; simp only [norm_zero]; positivity
  have e : c • x = c • (x + T) - c • T := by rw [smul_add]; abel
  rw [e, hsub, hK _ h1, hK _ h2, hadd, smul_add]; abel

/-! ### A linear map preserving the null cone is conformal -/

lemma conformal (L : Spacetime n →ₗ[ℝ] Spacetime n)
    (hnull : ∀ v, minkowskiQuad v = 0 → minkowskiQuad (L v) = 0) :
    ∀ v, minkowskiQuad (L v) = minkowskiQuad (L (1, 0)) * minkowskiQuad v := by
  have hunit : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      mB (L (1, 0)) (L (0, e)) = 0 ∧ minkowskiQuad (L (0, e)) = -minkowskiQuad (L (1, 0)) := by
    intro e he
    have h1 := hnull ((1, 0) + (0, e)) (by simp [minkowskiQuad, he])
    have h2 := hnull ((1, 0) - (0, e)) (by simp [minkowskiQuad, he])
    rw [map_add, quad_add] at h1
    rw [map_sub, quad_sub] at h2
    constructor <;> linarith
  rintro ⟨t, p⟩
  have hQv : minkowskiQuad ((t, p) : Spacetime n) = t ^ 2 - ‖p‖ ^ 2 := rfl
  rw [hQv]
  by_cases hp : p = 0
  · subst hp
    have e : ((t, 0) : Spacetime n) = t • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [e, map_smul, quad_smul]
    simp; ring
  · have hc : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    have hê : ‖‖p‖⁻¹ • p‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc]
    obtain ⟨hB0, hQ0⟩ := hunit _ hê
    have e : ((t, p) : Spacetime n) = t • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
        + ‖p‖ • ((0 : ℝ), ‖p‖⁻¹ • p) := by
      refine Prod.ext ?_ ?_
      · simp
      · simp [smul_smul, mul_inv_cancel₀ hc]
    rw [e, map_add, map_smul, map_smul, quad_add, quad_smul, quad_smul, mB_smul_left,
      mB_smul_right, hB0, hQ0]
    ring

end ZeemanAux

open ZeemanAux in
/-- **Zeeman's theorem (1964).** With at least two space dimensions, every bijection of
spacetime that preserves the causal order in both directions is an orthochronous Lorentz
transformation, followed by a positive rescaling and a translation. No linearity or continuity
is assumed. -/
theorem zeeman {n : ℕ} (hn : 2 ≤ n) (f : Spacetime n → Spacetime n) (hf : Function.Bijective f)
    (h : ∀ x y, CausalLE x y ↔ CausalLE (f x) (f y)) :
    ∃ a : ℝ, 0 < a ∧ ∃ L : Spacetime n →ₗ[ℝ] Spacetime n, IsOrthochronousLorentz L ∧
      ∃ b : Spacetime n, ∀ x, f x = a • L x + b := by
  obtain ⟨g, hg⟩ : ∃ g : Spacetime n → Spacetime n, ∀ x, g x = f x - f 0 := ⟨_, fun _ => rfl⟩
  have hg0 : g 0 = 0 := by rw [hg, sub_self]
  have hginj : Function.Injective g := by
    intro x y hxy; rw [hg, hg] at hxy; exact hf.1 (sub_left_injective hxy)
  have hgsurj : Function.Surjective g := by
    intro z; obtain ⟨x, hx⟩ := hf.2 (z + f 0); exact ⟨x, by rw [hg, hx, add_sub_cancel_right]⟩
  have hgle : ∀ x y, CausalLE x y ↔ CausalLE (g x) (g y) := by
    intro x y
    rw [h, causalLE_iff_InK, causalLE_iff_InK, hg, hg, sub_sub_sub_cancel_right]
  have hgnul := null_map (by omega) hgsurj hgle
  have hpar : ∀ x u w : Spacetime n, minkowskiQuad u = 0 → minkowskiQuad w = 0 →
      mB u w ≠ 0 → g (x + u + w) = g (x + u) + g (x + w) - g x :=
    fun x u w hu hw huw => parallelogram hginj hgsurj hgnul hu hw huw
  have hadd := additive hn hpar hg0
  have hmono : ∀ v, InK v → InK (g v) := by
    intro v hv
    have := (hgle 0 v).1 (by rw [causalLE_iff_InK, sub_zero]; exact hv)
    rwa [causalLE_iff_InK, hg0, sub_zero] at this
  let L : Spacetime n →ₗ[ℝ] Spacetime n :=
    { toFun := g, map_add' := hadd, map_smul' := map_smul_of_additive_monotone hadd hmono }
  have hLg : ∀ v, L v = g v := fun _ => rfl
  have hLnull : ∀ v, minkowskiQuad v = 0 → minkowskiQuad (L v) = 0 := by
    intro v hv
    have := (hgnul 0 v).2 (by rwa [sub_zero])
    rwa [hg0, sub_zero] at this
  have hconf := conformal L hLnull
  obtain ⟨lam, hlam_def⟩ : ∃ lam, lam = minkowskiQuad (L (1, 0)) := ⟨_, rfl⟩
  have hK0 : InK (L (1, 0)) := hmono _ (by unfold InK; simp)
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have := (hgnul 0 (1, 0)).1 (by rw [hg0, sub_zero, ← hLg, ← hlam_def, h0])
    simp [minkowskiQuad] at this
  have hlam : 0 < lam :=
    lt_of_le_of_ne (by rw [hlam_def]; exact quad_nonneg_of_InK hK0) (Ne.symm hlam_ne)
  have hsq : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  refine ⟨Real.sqrt lam, hsq, (Real.sqrt lam)⁻¹ • L, ⟨?_, ?_⟩, f 0, ?_⟩
  · intro v
    rw [LinearMap.smul_apply, quad_smul, hconf, ← hlam_def, inv_pow, Real.sq_sqrt hlam.le]
    field_simp
  · rw [LinearMap.smul_apply, Prod.smul_fst, smul_eq_mul]
    apply mul_pos (inv_pos.mpr hsq)
    unfold InK at hK0
    by_contra hle
    push Not at hle
    have h1 : (L (1, 0)).1 = 0 := le_antisymm hle ((norm_nonneg _).trans hK0)
    have h2 : ‖(L (1, 0)).2‖ = 0 := le_antisymm (hK0.trans hle) (norm_nonneg _)
    apply hlam_ne
    rw [hlam_def]; simp [minkowskiQuad, h1, h2]
  · intro x
    rw [LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hsq.ne', one_smul, hLg, hg,
      sub_add_cancel]

open ZeemanAux in
/-- The converse: such maps are bijections that preserve the causal order. -/
theorem causal_of_lorentz {n : ℕ} (a : ℝ) (ha : 0 < a) (L : Spacetime n →ₗ[ℝ] Spacetime n)
    (hL : IsOrthochronousLorentz L) (b : Spacetime n) :
    Function.Bijective (fun x => a • L x + b) ∧
      ∀ x y, CausalLE x y ↔ CausalLE (a • L x + b) (a • L y + b) := by
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : ∀ w, mB v w = 0 := fun w => by
      rw [← lorentz_mB hL.1, hv, mB_zero_left]
    have e1 := h1 (1, 0)
    have e2 := h1 (0, v.2)
    simp only [mB, mul_one, mul_zero, inner_zero_right, sub_zero, zero_sub,
      real_inner_self_eq_norm_sq, neg_eq_zero] at e1 e2
    exact Prod.ext e1 (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp e2))
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  refine ⟨⟨fun x y hxy => ?_, fun z => ?_⟩, fun x y => ?_⟩
  · simp only at hxy
    have h1 : a • L x = a • L y := add_right_cancel hxy
    have h2 : L x = L y := by
      have := congrArg (fun z => a⁻¹ • z) h1
      simpa [smul_smul, inv_mul_cancel₀ ha.ne'] using this
    exact hinj h2
  · obtain ⟨x, hx⟩ := hsurj (a⁻¹ • (z - b))
    refine ⟨x, ?_⟩
    simp only [hx, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, sub_add_cancel]
  · rw [causalLE_iff_InK, causalLE_iff_InK]
    have : (a • L y + b) - (a • L x + b) = a • L (y - x) := by rw [map_sub, smul_sub]; abel
    rw [this, InK_smul_iff ha, lorentz_InK_iff hL]

/-- The dimension hypothesis is needed: with one space dimension there are causal bijections
that are not affine (for example, a nonlinear reparametrization of one light-cone coordinate). -/
theorem zeeman_fails_one_space_dim :
    ∃ f : Spacetime 1 → Spacetime 1, Function.Bijective f ∧
      (∀ x y, CausalLE x y ↔ CausalLE (f x) (f y)) ∧
      ¬ ∃ (L : Spacetime 1 →ₗ[ℝ] Spacetime 1) (b : Spacetime 1), ∀ x, f x = L x + b := by
  obtain ⟨e, he, hdec⟩ : ∃ e : EuclideanSpace ℝ (Fin 1), ‖e‖ = 1 ∧
      ∀ p : EuclideanSpace ℝ (Fin 1), p = inner ℝ e p • e := by
    refine ⟨EuclideanSpace.single 0 1, by simp, fun p => ?_⟩
    ext i
    fin_cases i
    simp [EuclideanSpace.inner_single_left]
  have hnorm : ∀ p : EuclideanSpace ℝ (Fin 1), ‖p‖ = |inner ℝ e p| := by
    intro p
    conv_lhs => rw [hdec p]
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  obtain ⟨U, hU⟩ : ∃ U : Spacetime 1 → ℝ, ∀ x, U x = x.1 + inner ℝ e x.2 := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Spacetime 1 → ℝ, ∀ x, W x = x.1 - inner ℝ e x.2 := ⟨_, fun _ => rfl⟩
  have hcaus : ∀ x y : Spacetime 1, CausalLE x y ↔ (U x ≤ U y ∧ W x ≤ W y) := by
    intro x y
    unfold CausalLE
    rw [hnorm, abs_le, hU, hU, hW, hW, inner_sub_right]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hUk : ∀ (x : Spacetime 1) (c : ℝ), U (x + c • ((1 : ℝ), e)) = U x + 2 * c := by
    intro x c
    rw [hU, hU]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      inner_add_right, real_inner_smul_right, hee]
    ring
  have hWk : ∀ (x : Spacetime 1) (c : ℝ), W (x + c • ((1 : ℝ), e)) = W x := by
    intro x c
    rw [hW, hW]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      inner_add_right, real_inner_smul_right, hee]
    ring
  obtain ⟨F, hF⟩ : ∃ F : Spacetime 1 → Spacetime 1,
      ∀ x, F x = x + (max (U x) 0 / 2) • ((1 : ℝ), e) := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Spacetime 1 → Spacetime 1,
      ∀ x, G x = x + (-(max (U x) 0 / 4)) • ((1 : ℝ), e) := ⟨_, fun _ => rfl⟩
  have hUF : ∀ x, U (F x) = U x + max (U x) 0 := by intro x; rw [hF, hUk]; ring
  have hWF : ∀ x, W (F x) = W x := by intro x; rw [hF, hWk]
  have hφ : ∀ a b : ℝ, a + max a 0 ≤ b + max b 0 ↔ a ≤ b := by
    intro a b
    constructor
    · intro hab
      by_contra hlt
      push Not at hlt
      have : max b 0 ≤ max a 0 := max_le_max hlt.le le_rfl
      linarith
    · intro hab
      have : max a 0 ≤ max b 0 := max_le_max hab le_rfl
      linarith
  have hm1 : ∀ a : ℝ, max (a + max a 0) 0 / 4 = max a 0 / 2 := by
    intro a
    rcases le_total a 0 with h | h
    · rw [max_eq_right h, add_zero, max_eq_right h]; norm_num
    · rw [max_eq_left h, max_eq_left (by linarith : (0 : ℝ) ≤ a + a)]; ring
  have hm2 : ∀ a : ℝ, max (a + 2 * -(max a 0 / 4)) 0 / 2 = max a 0 / 4 := by
    intro a
    rcases le_total a 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith : a + 2 * -((0 : ℝ) / 4) ≤ 0)]; norm_num
    · rw [max_eq_left h, max_eq_left (by linarith : (0 : ℝ) ≤ a + 2 * -(a / 4))]; ring
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨G, fun x => ?_, fun y => ?_⟩
    · rw [hG, hUF, hF, hm1, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    · rw [hF, hG, hUk, hm2, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
  · intro x y
    rw [hcaus, hcaus, hUF, hUF, hWF, hWF, hφ]
  · rintro ⟨L, b, hLb⟩
    have h1 := hLb ((1 : ℝ), 0)
    have h2 := hLb (-((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))))
    have h3 := hLb 0
    rw [map_neg] at h2
    rw [map_zero, zero_add] at h3
    have key : F ((1 : ℝ), 0) + F (-((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))))
        = (2 : ℝ) • F 0 := by
      rw [h1, h2, h3, two_smul]; abel
    have hU1 : U ((1 : ℝ), 0) = 1 := by rw [hU]; simp
    have hU2 : U (-((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = -1 := by rw [hU]; simp
    have hU0 : U 0 = 0 := by rw [hU]; simp
    have m1 : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
    have m2 : max (-1 : ℝ) 0 = 0 := max_eq_right (by norm_num)
    have m0 : max (0 : ℝ) 0 = 0 := max_self 0
    have := congrArg Prod.fst key
    rw [hF, hF, hF, hU1, hU2, hU0, m1, m2, m0] at this
    simp at this

end Physics

#print axioms Physics.zeeman
#print axioms Physics.causal_of_lorentz
#print axioms Physics.zeeman_fails_one_space_dim
