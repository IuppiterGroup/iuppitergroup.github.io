-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import Mathlib

/-!
# Bertrand's theorem, part 4: second-order jets

luppiter Group LLC, prepared with Claude.

A small calculus of second-order expansions at `0`: `Jet2 f c₀ c₁ c₂` means
`f x = c₀ + c₁ x + c₂ x² + O(x³)`. We prove that jets add, multiply, invert, take square roots,
compose, and invert functionally, plus the order-raising lemma `bigO_of_deriv` (integrating a
`O(xⁿ)` derivative gives `O(xⁿ⁺¹)`) and the averaging lemma `jet2_coeff_eq_zero_of_iso`
(if `∫₀^{2π} ψ (ε sin t) dt` does not depend on `ε` then the `x²` coefficient of `ψ` vanishes).
-/

open Set Filter Topology Asymptotics

namespace Physics.Bertrand

/-- `f x = c₀ + c₁ x + c₂ x² + O(x³)` as `x → 0`. -/
def Jet2 (f : ℝ → ℝ) (c₀ c₁ c₂ : ℝ) : Prop :=
  (fun x => f x - (c₀ + c₁ * x + c₂ * x ^ 2)) =O[𝓝 0] fun x => x ^ 3

theorem pow_isBigO {m n : ℕ} (h : n ≤ m) :
    (fun x : ℝ => x ^ m) =O[𝓝 0] fun x => x ^ n := by
  apply IsBigO.of_bound 1
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  simp only [norm_pow, Real.norm_eq_abs, one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg x) hx.le h

theorem tendsto_poly (c₀ c₁ c₂ : ℝ) :
    Tendsto (fun x : ℝ => c₀ + c₁ * x + c₂ * x ^ 2) (𝓝 0) (𝓝 c₀) := by
  have := (by fun_prop : Continuous fun x : ℝ => c₀ + c₁ * x + c₂ * x ^ 2).tendsto 0
  simpa using this

theorem poly_isBigO_one (c₀ c₁ c₂ : ℝ) :
    (fun x : ℝ => c₀ + c₁ * x + c₂ * x ^ 2) =O[𝓝 0] fun _ => (1 : ℝ) :=
  (tendsto_poly c₀ c₁ c₂).isBigO_one ℝ

theorem tendsto_pow_three : Tendsto (fun x : ℝ => x ^ 3) (𝓝 0) (𝓝 0) := by
  have := ((continuous_pow 3).tendsto (0 : ℝ))
  simpa using this

theorem Jet2.tendsto {f : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (h : Jet2 f c₀ c₁ c₂) :
    Tendsto f (𝓝 0) (𝓝 c₀) := by
  have h1 := h.trans_tendsto tendsto_pow_three
  have := h1.add (tendsto_poly c₀ c₁ c₂)
  rw [zero_add] at this
  exact this.congr fun x => by ring

theorem Jet2.isBigO_one {f : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (h : Jet2 f c₀ c₁ c₂) :
    f =O[𝓝 0] fun _ => (1 : ℝ) := h.tendsto.isBigO_one ℝ

theorem Jet2.congr {f g : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (h : Jet2 f c₀ c₁ c₂) (hfg : f =ᶠ[𝓝 0] g) :
    Jet2 g c₀ c₁ c₂ := by
  unfold Jet2 at *
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [hfg] with x hx
  rw [hx]

theorem Jet2.add {f g : ℝ → ℝ} {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} (hf : Jet2 f c₀ c₁ c₂)
    (hg : Jet2 g d₀ d₁ d₂) : Jet2 (fun x => f x + g x) (c₀ + d₀) (c₁ + d₁) (c₂ + d₂) := by
  unfold Jet2 at *
  exact (hf.add hg).congr_left fun x => by ring

theorem Jet2.mul {f g : ℝ → ℝ} {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} (hf : Jet2 f c₀ c₁ c₂)
    (hg : Jet2 g d₀ d₁ d₂) :
    Jet2 (fun x => f x * g x) (c₀ * d₀) (c₀ * d₁ + c₁ * d₀) (c₀ * d₂ + c₁ * d₁ + c₂ * d₀) := by
  have hgO := hg.isBigO_one
  unfold Jet2 at hf hg
  have h1 := hf.mul hgO
  have h2 := (poly_isBigO_one c₀ c₁ c₂).mul hg
  have h3 := (isBigO_refl (fun x : ℝ => x ^ 3) (𝓝 0)).mul
    ((by fun_prop : Continuous fun x : ℝ => c₁ * d₂ + c₂ * d₁ + c₂ * d₂ * x).tendsto 0
      |>.isBigO_one ℝ)
  simp only [mul_one, one_mul] at h1 h2 h3
  unfold Jet2
  exact ((h1.add h2).add h3).congr_left fun x => by ring

theorem Jet2.x_mul {f : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hf : Jet2 f c₀ c₁ c₂) :
    Jet2 (fun x => x * f x) 0 c₀ c₁ := by
  have h1 := (isBigO_refl (fun x : ℝ => x) (𝓝 0)).mul hf
  have h2 : (fun x : ℝ => x * x ^ 3) =O[𝓝 0] fun x => x ^ 3 :=
    (pow_isBigO (by norm_num : 3 ≤ 4)).congr_left fun x => by ring
  have h3 := (isBigO_refl (fun x : ℝ => x ^ 3) (𝓝 0)).const_mul_left c₂
  unfold Jet2
  exact ((h1.trans h2).add h3).congr_left fun x => by ring

theorem Jet2.inv {f : ℝ → ℝ} {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} (hf : Jet2 f c₀ c₁ c₂) (hc : c₀ ≠ 0)
    (h0 : c₀ * d₀ = 1) (h1 : c₀ * d₁ + c₁ * d₀ = 0) (h2 : c₀ * d₂ + c₁ * d₁ + c₂ * d₀ = 0) :
    Jet2 (fun x => (f x)⁻¹) d₀ d₁ d₂ := by
  -- `f q - 1 = O(x³)` with `q` the candidate jet
  have hq : Jet2 (fun x => f x * (d₀ + d₁ * x + d₂ * x ^ 2)) 1 0 0 := by
    have hpoly : Jet2 (fun x => d₀ + d₁ * x + d₂ * x ^ 2) d₀ d₁ d₂ := by
      unfold Jet2; exact (isBigO_zero _ _).congr_left fun x => by ring
    have := hf.mul hpoly
    rw [h0, h1, h2] at this
    exact this
  have hinv : (fun x => (f x)⁻¹) =O[𝓝 0] fun _ => (1 : ℝ) :=
    (hf.tendsto.inv₀ hc).isBigO_one ℝ
  have hne : ∀ᶠ x in 𝓝 0, f x ≠ 0 := hf.tendsto.eventually_ne hc
  unfold Jet2 at hq
  have := (hq.mul hinv).neg_left
  simp only [mul_one] at this
  unfold Jet2
  refine this.congr' ?_ EventuallyEq.rfl
  filter_upwards [hne] with x hx
  field_simp
  ring

theorem Jet2.sqrt {f : ℝ → ℝ} {c₀ c₁ c₂ e₀ e₁ e₂ : ℝ} (hf : Jet2 f c₀ c₁ c₂) (he₀ : 0 < e₀)
    (h0 : e₀ ^ 2 = c₀) (h1 : 2 * e₀ * e₁ = c₁) (h2 : 2 * e₀ * e₂ + e₁ ^ 2 = c₂) :
    Jet2 (fun x => Real.sqrt (f x)) e₀ e₁ e₂ := by
  set q : ℝ → ℝ := fun x => e₀ + e₁ * x + e₂ * x ^ 2 with hq
  have hc₀ : 0 < c₀ := by rw [← h0]; positivity
  -- `f - q² = O(x³)`
  have hfq : (fun x => f x - q x ^ 2) =O[𝓝 0] fun x => x ^ 3 := by
    have h3 := (isBigO_refl (fun x : ℝ => x ^ 3) (𝓝 0)).mul
      ((by fun_prop : Continuous fun x : ℝ => 2 * e₁ * e₂ + e₂ ^ 2 * x).tendsto 0
        |>.isBigO_one ℝ)
    simp only [mul_one] at h3
    unfold Jet2 at hf
    refine (hf.sub h3).congr_left fun x => ?_
    simp only [hq]
    rw [← h0, ← h1, ← h2]
    ring
  have hsq : Tendsto (fun x => Real.sqrt (f x)) (𝓝 0) (𝓝 e₀) := by
    have := (Real.continuous_sqrt.tendsto c₀).comp hf.tendsto
    rwa [← h0, Real.sqrt_sq he₀.le] at this
  have hqt : Tendsto q (𝓝 0) (𝓝 e₀) := tendsto_poly e₀ e₁ e₂
  have hsum := hsq.add hqt
  have hpos : ∀ᶠ x in 𝓝 0, 0 < Real.sqrt (f x) + q x := hsum.eventually_const_lt (by linarith)
  have hfpos : ∀ᶠ x in 𝓝 0, 0 < f x := hf.tendsto.eventually_const_lt hc₀
  have hinv : (fun x => (Real.sqrt (f x) + q x)⁻¹) =O[𝓝 0] fun _ => (1 : ℝ) :=
    (hsum.inv₀ (by linarith)).isBigO_one ℝ
  have := hfq.mul hinv
  simp only [mul_one] at this
  unfold Jet2
  refine this.congr' ?_ EventuallyEq.rfl
  filter_upwards [hpos, hfpos] with x hx hfx
  have hs : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hfx.le
  field_simp
  rw [show f x - q x ^ 2 = Real.sqrt (f x) ^ 2 - q x ^ 2 by rw [hs]]
  simp only [hq]
  ring

/-- Little helper: a jet with zero constant term is `O(x)`. -/
theorem Jet2.isBigO_id {X : ℝ → ℝ} {e₁ e₂ : ℝ} (hX : Jet2 X 0 e₁ e₂) :
    X =O[𝓝 0] fun x => x := by
  have h1 : (fun x : ℝ => e₁ * x + e₂ * x ^ 2) =O[𝓝 0] fun x => x := by
    have := (isBigO_refl (fun x : ℝ => x) (𝓝 0)).const_mul_left e₁
    have h2 := ((pow_isBigO (by norm_num : 1 ≤ 2)).const_mul_left e₂)
    simp only [pow_one] at h2
    exact this.add h2
  have h3 : (fun x : ℝ => x ^ 3) =O[𝓝 0] fun x => x := by
    simpa using (pow_isBigO (by norm_num : 1 ≤ 3))
  unfold Jet2 at hX
  exact ((hX.trans h3).add h1).congr_left fun x => by ring

theorem Jet2.comp {f X : ℝ → ℝ} {c₀ c₁ c₂ e₁ e₂ : ℝ} (hf : Jet2 f c₀ c₁ c₂)
    (hX : Jet2 X 0 e₁ e₂) :
    Jet2 (fun s => f (X s)) c₀ (c₁ * e₁) (c₁ * e₂ + c₂ * e₁ ^ 2) := by
  have hXt : Tendsto X (𝓝 0) (𝓝 0) := hX.tendsto
  have hXO := hX.isBigO_id
  -- the remainder of `f` along `X`
  have hR : (fun s => f (X s) - (c₀ + c₁ * X s + c₂ * X s ^ 2)) =O[𝓝 0] fun s => s ^ 3 := by
    have := hf.comp_tendsto hXt
    exact this.trans (hXO.pow 3)
  -- `X - e₁ s = O(s²)` and `X + e₁ s = O(s)`
  have hA : (fun s => X s - e₁ * s) =O[𝓝 0] fun s => s ^ 2 := by
    unfold Jet2 at hX
    have h1 := hX.trans (pow_isBigO (by norm_num : 2 ≤ 3))
    have h2 := (isBigO_refl (fun x : ℝ => x ^ 2) (𝓝 0)).const_mul_left e₂
    exact (h1.add h2).congr_left fun x => by ring
  have hB : (fun s => X s + e₁ * s) =O[𝓝 0] fun s => s :=
    hXO.add ((isBigO_refl (fun x : ℝ => x) (𝓝 0)).const_mul_left e₁)
  have hAB := (hA.mul hB).const_mul_left c₂
  have hAB' : (fun s => c₂ * ((X s - e₁ * s) * (X s + e₁ * s))) =O[𝓝 0] fun s => s ^ 3 :=
    hAB.congr_right fun s => by ring
  have hX' := hX.const_mul_left c₁
  unfold Jet2 at *
  exact ((hR.add hX').add hAB').congr_left fun s => by ring

/-- Functional inversion: if `σ (X s) = s` near `0`, `X → 0` and `σ` has a jet with `σ₁ ≠ 0`,
then `X` has the inverse jet. -/
theorem Jet2.inverse {σ X : ℝ → ℝ} {σ₁ σ₂ X₁ X₂ : ℝ} (hσ : Jet2 σ 0 σ₁ σ₂)
    (hXt : Tendsto X (𝓝 0) (𝓝 0)) (hσX : ∀ᶠ s in 𝓝 0, σ (X s) = s) (h1 : X₁ * σ₁ = 1)
    (h2 : σ₁ * X₂ + σ₂ * X₁ ^ 2 = 0) : Jet2 X 0 X₁ X₂ := by
  have hσ₁ : σ₁ ≠ 0 := by rintro rfl; simp at h1
  -- the remainder of `σ` along `X`
  have hR0 := hσ.comp_tendsto hXt
  have hRX : (fun s => σ (X s) - (0 + σ₁ * X s + σ₂ * X s ^ 2)) =O[𝓝 0] fun s => X s ^ 3 :=
    hR0
  -- step 1: `X = O(s)`
  have hXo : X =o[𝓝 0] fun _ => (1 : ℝ) := (isLittleO_one_iff ℝ).2 hXt
  have hX2o : (fun s => X s ^ 2) =o[𝓝 0] X := by
    have := hXo.mul_isBigO (isBigO_refl X (𝓝 0))
    exact this.congr_left (fun s => by ring) |>.congr_right fun s => by ring
  have hX3o : (fun s => X s ^ 3) =o[𝓝 0] X := by
    have := (hXo.pow two_pos).mul_isBigO (isBigO_refl X (𝓝 0))
    exact this.congr_left (fun s => by ring) |>.congr_right fun s => by ring
  have hsmall : (fun s => s - σ₁ * X s) =o[𝓝 0] fun s => σ₁ * X s := by
    have h := ((hRX.trans_isLittleO hX3o).add (hX2o.const_mul_left σ₂))
    have h' : (fun s => s - σ₁ * X s) =ᶠ[𝓝 0]
        fun s => (σ (X s) - (0 + σ₁ * X s + σ₂ * X s ^ 2)) + σ₂ * X s ^ 2 := by
      filter_upwards [hσX] with s hs
      rw [hs]; ring
    exact (h.congr' h'.symm EventuallyEq.rfl).trans_isBigO
      ((isBigO_refl X (𝓝 0)).const_mul_right' (c := σ₁) (isUnit_iff_ne_zero.2 hσ₁))
  have hXO : X =O[𝓝 0] fun s => s := by
    have := hsmall.right_isTheta_add
    have h3 : (fun s => σ₁ * X s) =O[𝓝 0] fun s => s :=
      this.isBigO.congr_right fun s => by simp only [Pi.add_apply]; ring
    have := h3.const_mul_left σ₁⁻¹
    exact this.congr_left fun s => by field_simp
  -- step 2: `X - X₁ s = O(s²)`
  have hX2 : (fun s => X s ^ 2) =O[𝓝 0] fun s => s ^ 2 := hXO.pow 2
  have hR3 : (fun s => σ (X s) - (0 + σ₁ * X s + σ₂ * X s ^ 2)) =O[𝓝 0] fun s => s ^ 3 :=
    hRX.trans (hXO.pow 3)
  have hA : (fun s => X s - X₁ * s) =O[𝓝 0] fun s => s ^ 2 := by
    have h := ((hR3.trans (pow_isBigO (by norm_num : 2 ≤ 3))).add
      (hX2.const_mul_left σ₂)).const_mul_left (-X₁)
    refine h.congr' ?_ EventuallyEq.rfl
    filter_upwards [hσX] with s hs
    rw [hs]
    linear_combination (X s) * h1
  have hB : (fun s => X s + X₁ * s) =O[𝓝 0] fun s => s :=
    hXO.add ((isBigO_refl (fun x : ℝ => x) (𝓝 0)).const_mul_left X₁)
  have hAB : (fun s => (X s - X₁ * s) * (X s + X₁ * s)) =O[𝓝 0] fun s => s ^ 3 :=
    (hA.mul hB).congr_right fun s => by ring
  unfold Jet2
  have h := (hAB.const_mul_left (-X₁ * σ₂)).add (hR3.const_mul_left (-X₁))
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [hσX] with s hs
  rw [hs]
  have hX₂ : X₂ = -σ₂ * X₁ ^ 3 := by
    have : X₂ = X₁ * (σ₁ * X₂) := by linear_combination (-X₂) * h1
    rw [this]; linear_combination X₁ * h2
  rw [hX₂]
  linear_combination (X s) * h1

/-- **Order raising.** If `R 0 = 0` and `R' = O(xⁿ)` near `0`, then `R = O(xⁿ⁺¹)`. -/
theorem bigO_of_deriv {R R' : ℝ → ℝ} {n : ℕ} (hd : ∀ᶠ x in 𝓝 0, HasDerivAt R (R' x) x)
    (h0 : R 0 = 0) (hR' : R' =O[𝓝 0] fun x => x ^ n) : R =O[𝓝 0] fun x => x ^ (n + 1) := by
  obtain ⟨C, hC, hb⟩ := isBigO_iff'.1 hR'
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hd.and hb)
  apply IsBigO.of_bound C
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hmem : ∀ y ∈ Icc (-|x|) |x|, |y| ≤ |x| := fun y hy => abs_le.2 hy
  have hin : ∀ y ∈ Icc (-|x|) |x|, dist y 0 < r := fun y hy => by
    rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (hmem y hy) hx
  have hder : ∀ y ∈ Icc (-|x|) |x|, HasDerivWithinAt R (R' y) (Icc (-|x|) |x|) y :=
    fun y hy => (hball (hin y hy)).1.hasDerivWithinAt
  have hbd : ∀ y ∈ Icc (-|x|) |x|, ‖R' y‖ ≤ C * |x| ^ n := by
    intro y hy
    have hb' := (hball (hin y hy)).2
    simp only [norm_pow, Real.norm_eq_abs] at hb' ⊢
    calc |R' y| ≤ C * |y| ^ n := hb'
      _ ≤ C * |x| ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (hmem y hy) n) hC.le
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Icc _ _)
    (⟨by linarith [abs_nonneg x], abs_nonneg x⟩ : (0 : ℝ) ∈ Icc (-|x|) |x|)
    (⟨neg_abs_le x, le_abs_self x⟩ : x ∈ Icc (-|x|) |x|)
  rw [h0, sub_zero, sub_zero] at key
  simp only [Real.norm_eq_abs, pow_succ, abs_mul, abs_pow] at key ⊢
  linarith

/-- **Averaging.** If `∫₀^{2π} ψ (ε sin t) dt` is the same for all small `ε > 0` as at `ε = 0`,
the second-order coefficient of `ψ` vanishes. -/
theorem jet2_coeff_eq_zero_of_iso {ψ : ℝ → ℝ} {ψ₀ ψ₁ ψ₂ δ : ℝ} (hψ : Jet2 ψ ψ₀ ψ₁ ψ₂)
    (hc : Continuous ψ) (hδ : 0 < δ)
    (hiso : ∀ ε, 0 < ε → ε < δ → ∫ t in (0 : ℝ)..2 * Real.pi, ψ (ε * Real.sin t) =
      2 * Real.pi * ψ₀) : ψ₂ = 0 := by
  obtain ⟨C, hC, hb⟩ := isBigO_iff'.1 hψ
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hb
  have key : ∀ ε, 0 < ε → ε < min r δ → |Real.pi * ψ₂ * ε ^ 2| ≤ 2 * Real.pi * (C * ε ^ 3) := by
    intro ε hε hεm
    have hεr : ε < r := lt_of_lt_of_le hεm (min_le_left _ _)
    have hεδ : ε < δ := lt_of_lt_of_le hεm (min_le_right _ _)
    set R : ℝ → ℝ := fun s => ψ s - (ψ₀ + ψ₁ * s + ψ₂ * s ^ 2) with hR
    have hRc : Continuous R := by fun_prop
    have hsplit : ∀ t, ψ (ε * Real.sin t) = (ψ₀ + ψ₁ * ε * Real.sin t +
        ψ₂ * ε ^ 2 * Real.sin t ^ 2) + R (ε * Real.sin t) := fun t => by simp only [hR]; ring
    have hint : ∫ t in (0 : ℝ)..2 * Real.pi, ψ (ε * Real.sin t) =
        (∫ t in (0 : ℝ)..2 * Real.pi, (ψ₀ + ψ₁ * ε * Real.sin t + ψ₂ * ε ^ 2 * Real.sin t ^ 2))
        + ∫ t in (0 : ℝ)..2 * Real.pi, R (ε * Real.sin t) := by
      simp_rw [hsplit]
      apply intervalIntegral.integral_add
      · exact (by fun_prop : Continuous fun t : ℝ => ψ₀ + ψ₁ * ε * Real.sin t +
          ψ₂ * ε ^ 2 * Real.sin t ^ 2).intervalIntegrable _ _
      · exact (hRc.comp (by fun_prop : Continuous fun t : ℝ => ε * Real.sin t)).intervalIntegrable _ _
    have hpoly : ∫ t in (0 : ℝ)..2 * Real.pi, (ψ₀ + ψ₁ * ε * Real.sin t +
        ψ₂ * ε ^ 2 * Real.sin t ^ 2) = 2 * Real.pi * ψ₀ + Real.pi * ψ₂ * ε ^ 2 := by
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_sin, integral_sin_sq]
      · simp only [Real.cos_two_pi, Real.cos_zero, Real.sin_two_pi, Real.sin_zero, smul_eq_mul]
        ring
      all_goals first
        | exact (by fun_prop : Continuous fun t : ℝ => ψ₀ + ψ₁ * ε * Real.sin t).intervalIntegrable _ _
        | exact (by fun_prop : Continuous fun t : ℝ => ψ₂ * ε ^ 2 * Real.sin t ^ 2).intervalIntegrable _ _
        | exact (by fun_prop : Continuous fun t : ℝ => ψ₀).intervalIntegrable _ _
        | exact (by fun_prop : Continuous fun t : ℝ => ψ₁ * ε * Real.sin t).intervalIntegrable _ _
    have hRb : ‖∫ t in (0 : ℝ)..2 * Real.pi, R (ε * Real.sin t)‖ ≤
        C * ε ^ 3 * |2 * Real.pi - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t _
      have hs : |ε * Real.sin t| ≤ ε := by
        rw [abs_mul, abs_of_pos hε]
        have := Real.abs_sin_le_one t
        nlinarith
      have := hball (show dist (ε * Real.sin t) 0 < r by
        rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hs hεr)
      simp only [norm_pow, Real.norm_eq_abs] at this ⊢
      calc |R (ε * Real.sin t)| ≤ C * |ε * Real.sin t| ^ 3 := this
        _ ≤ C * ε ^ 3 := by gcongr
    have h := hiso ε hε hεδ
    rw [hint, hpoly] at h
    have : Real.pi * ψ₂ * ε ^ 2 = -∫ t in (0 : ℝ)..2 * Real.pi, R (ε * Real.sin t) := by linarith
    rw [this, abs_neg]
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hRb
    linarith
  by_contra hne
  have hpos : 0 < |ψ₂| := abs_pos.2 hne
  set ε := min (min r δ / 2) (|ψ₂| / (4 * C)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεm : ε < min r δ := lt_of_le_of_lt (min_le_left _ _) (by
    have : 0 < min r δ := lt_min hr hδ
    linarith)
  have h := key ε hε0 hεm
  rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < ε ^ 2)] at h
  have hεC : ε * (4 * C) ≤ |ψ₂| := by
    have := min_le_right (min r δ / 2) (|ψ₂| / (4 * C))
    rw [← hε] at this
    rwa [le_div_iff₀ (by positivity)] at this
  have : Real.pi * |ψ₂| * ε ^ 2 ≤ Real.pi * (ε * (2 * C)) * ε ^ 2 := by nlinarith
  have h2 : |ψ₂| ≤ ε * (2 * C) := by
    have hp : 0 < Real.pi * ε ^ 2 := by positivity
    nlinarith
  nlinarith

end Physics.Bertrand
