-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import Mathlib

/-!
# Bertrand's theorem, part 1: orbits from a Morse chart

Generic tools for the proof of Bertrand's theorem (luppiter Group LLC, prepared with Claude).

* `exists_inverse`: a strictly increasing surjection `ℝ → ℝ` has a continuous inverse.
* `eq_of_rat_values`: a continuous function whose values on `(a, b]` are rational multiples of a
  fixed `c > 0` takes the same value at `a` and `b`.
* `orbit_of_morse`: given a "Morse chart" `Y` with `g (Y s) * Y' s = -s`, the curve
  `u θ = Y (ε sin φ θ)` (with `φ` the inverse of `φ ↦ ∫₀^φ Y' (ε sin t) dt`) solves `u'' = g u`,
  is bounded, and if it closes after `m` turns then `n Θ = 2 π m` for an integer `n`, where
  `Θ = ∫₀^{2π} Y' (ε sin t) dt` is its period.
-/

open Set Filter Topology

namespace Physics.Bertrand

/-- A strictly increasing surjection of `ℝ` has a continuous inverse. -/
theorem exists_inverse {f : ℝ → ℝ} (hf : StrictMono f) (hs : Function.Surjective f) :
    ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧ (∀ y, f (g y) = y) ∧ (∀ x, g (f x) = x) := by
  let e := StrictMono.orderIsoOfSurjective f hf hs
  have he : ∀ x, e x = f x := fun x => by
    simp [e, StrictMono.coe_orderIsoOfSurjective]
  refine ⟨e.symm, e.symm.continuous, e.symm.strictMono, fun y => ?_, fun x => ?_⟩
  · rw [← he]; exact e.apply_symm_apply y
  · rw [← he]; exact e.symm_apply_apply x

/-- A continuous function on `[a, b]` whose values on `(a, b]` are rational multiples of `c > 0`
takes the same value at both ends. -/
theorem eq_of_rat_values {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hf : ContinuousOn f (Icc a b)) (hq : ∀ x ∈ Ioc a b, ∃ q : ℚ, f x = q * c) : f b = f a := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨r, hr, h1, h2⟩ := exists_irrational_btwn (div_lt_div_of_pos_right h hc)
    have hy1 : f b < r * c := by rwa [div_lt_iff₀ hc] at h1
    have hy2 : r * c < f a := by rwa [lt_div_iff₀ hc] at h2
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hf ⟨hy1.le, hy2.le⟩
    have hxa : x ≠ a := by rintro rfl; linarith
    obtain ⟨q, hq⟩ := hq x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), hx.2⟩
    have : r = q := by
      have := hfx.symm.trans hq
      exact mul_right_cancel₀ hc.ne' this
    exact hr.ne_rat q this
  · obtain ⟨r, hr, h1, h2⟩ := exists_irrational_btwn (div_lt_div_of_pos_right h hc)
    have hy1 : f a < r * c := by rwa [div_lt_iff₀ hc] at h1
    have hy2 : r * c < f b := by rwa [lt_div_iff₀ hc] at h2
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf ⟨hy1.le, hy2.le⟩
    have hxa : x ≠ a := by rintro rfl; linarith
    obtain ⟨q, hq⟩ := hq x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), hx.2⟩
    have : r = q := by
      have := hfx.symm.trans hq
      exact mul_right_cancel₀ hc.ne' this
    exact hr.ne_rat q this

/-- **Orbits from a Morse chart.** -/
theorem orbit_of_morse {g Y ψ : ℝ → ℝ} {δ ε : ℝ} (hψc : Continuous ψ) (hψp : ∀ s, 0 < ψ s)
    (hY : ∀ s, |s| < δ → HasDerivAt Y (ψ s) s) (hYpos : ∀ s, |s| < δ → 0 < Y s)
    (hgY : ∀ s, |s| < δ → g (Y s) * ψ s = -s) (hε0 : 0 < ε) (hεδ : ε < δ) :
    ∃ u u' : ℝ → ℝ, (∀ θ, 0 < u θ) ∧
      (∀ θ, HasDerivAt u (u' θ) θ ∧ HasDerivAt u' (g (u θ)) θ) ∧
      (∃ c > 0, ∀ θ, c ≤ u θ ∧ u θ ≤ 1 / c) ∧
      (∀ m : ℕ, (∀ θ, u (θ + 2 * Real.pi * m) = u θ) →
        ∃ n : ℤ, (n : ℝ) * ∫ t in (0 : ℝ)..2 * Real.pi, ψ (ε * Real.sin t) =
          2 * Real.pi * m) := by
  set κ : ℝ → ℝ := fun t => ψ (ε * Real.sin t) with hκ
  have hκc : Continuous κ := hψc.comp (continuous_const.mul Real.continuous_sin)
  have hκp : ∀ t, 0 < κ t := fun t => hψp _
  have hκper : Function.Periodic κ (2 * Real.pi) := fun t => by
    simp only [hκ, Real.sin_add_two_pi]
  set T : ℝ → ℝ := fun φ => ∫ t in (0 : ℝ)..φ, κ t with hT
  set Θ := ∫ t in (0 : ℝ)..2 * Real.pi, κ t with hΘ
  have hTd : ∀ φ, HasDerivAt T (κ φ) φ := fun φ =>
    (hκc.integral_hasStrictDerivAt 0 φ).hasDerivAt
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun φ => (hTd φ).continuousAt
  have hTmono : StrictMono T := strictMono_of_hasDerivAt_pos hTd hκp
  have hT0 : T 0 = 0 := by simp [hT]
  have hTper : ∀ φ, T (φ + 2 * Real.pi) = T φ + Θ := by
    intro φ
    simp only [hT, hΘ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := φ)
      (hκc.intervalIntegrable _ _) (hκc.intervalIntegrable _ _),
      hκper.intervalIntegral_add_eq φ 0, zero_add]
  have hTint : ∀ n : ℤ, T (n * (2 * Real.pi)) = n * Θ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp [hT0]
    | succ n ih =>
      push_cast at ih ⊢
      rw [show ((n : ℝ) + 1) * (2 * Real.pi) = n * (2 * Real.pi) + 2 * Real.pi by ring, hTper,
        ih]
      ring
    | pred n ih =>
      push_cast at ih ⊢
      have := hTper ((-(n : ℝ) - 1) * (2 * Real.pi))
      rw [show (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = -(n : ℝ) * (2 * Real.pi) by ring,
        ih] at this
      linarith
  have hΘpos : 0 < Θ := by
    have := hTmono (show (0 : ℝ) < 2 * Real.pi by positivity)
    rw [hT0] at this
    exact this
  have hTsurj : Function.Surjective T := by
    intro y
    obtain ⟨n, hn⟩ := exists_nat_gt (|y| / Θ)
    have hn' : |y| < n * Θ := by rwa [div_lt_iff₀ hΘpos] at hn
    have h1 := hTint n
    have h2 := hTint (-n)
    push_cast at h1 h2
    have hle : -(n : ℝ) * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) := by
      have : (0 : ℝ) ≤ n * (2 * Real.pi) := by positivity
      linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hTc.continuousOn
      (show y ∈ Icc (T (-(n : ℝ) * (2 * Real.pi))) (T ((n : ℝ) * (2 * Real.pi))) from
        ⟨by rw [h2]; linarith [neg_abs_le y], by rw [h1]; linarith [le_abs_self y]⟩)
    exact ⟨x, hx⟩
  obtain ⟨Φ, hΦc, -, hTΦ, hΦT⟩ := exists_inverse hTmono hTsurj
  have hΦ0 : Φ 0 = 0 := by have := hΦT 0; rwa [hT0] at this
  have hΦd : ∀ θ, HasDerivAt Φ (κ (Φ θ))⁻¹ θ := fun θ =>
    (hTd (Φ θ)).of_local_left_inverse hΦc.continuousAt (hκp _).ne' (Eventually.of_forall hTΦ)
  have hs : ∀ θ, |ε * Real.sin (Φ θ)| < δ := by
    intro θ
    rw [abs_mul, abs_of_pos hε0]
    have := Real.abs_sin_le_one (Φ θ)
    nlinarith
  refine ⟨fun θ => Y (ε * Real.sin (Φ θ)), fun θ => ε * Real.cos (Φ θ), fun θ => hYpos _ (hs θ),
    fun θ => ⟨?_, ?_⟩, ?_, ?_⟩
  · -- first derivative
    have hsd := ((hΦd θ).sin).const_mul ε
    have := (hY _ (hs θ)).comp θ hsd
    have hp := (hψp (ε * Real.sin (Φ θ))).ne'
    have key : ψ (ε * Real.sin (Φ θ)) * (ε * (Real.cos (Φ θ) * (κ (Φ θ))⁻¹)) =
        ε * Real.cos (Φ θ) := by
      show ψ (ε * Real.sin (Φ θ)) * (ε * (Real.cos (Φ θ) * (ψ (ε * Real.sin (Φ θ)))⁻¹)) = _
      field_simp
    exact this.congr_deriv key
  · -- second derivative
    have := ((hΦd θ).cos).const_mul ε
    have e1 := hgY _ (hs θ)
    have hp := (hψp (ε * Real.sin (Φ θ))).ne'
    have key : ε * (-Real.sin (Φ θ) * (κ (Φ θ))⁻¹) = g (Y (ε * Real.sin (Φ θ))) := by
      show ε * (-Real.sin (Φ θ) * (ψ (ε * Real.sin (Φ θ)))⁻¹) = _
      field_simp
      linarith
    exact this.congr_deriv key
  · -- boundedness
    have hεle : ∀ x ∈ Icc (-ε) ε, |x| < δ := fun x hx => lt_of_le_of_lt (abs_le.2 hx) hεδ
    have hYmono : StrictMonoOn Y (Icc (-ε) ε) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun x hx => (hY x (hεle x hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hY x (hεle x (Ioo_subset_Icc_self hx))).deriv]
        exact hψp x
    have hm : -ε ∈ Icc (-ε) ε := ⟨le_rfl, by linarith⟩
    have hM : ε ∈ Icc (-ε) ε := ⟨by linarith, le_rfl⟩
    have hYm := hYpos _ (hεle _ hm)
    have hYM := hYpos _ (hεle _ hM)
    refine ⟨min (Y (-ε)) (1 / Y ε), lt_min hYm (by positivity), fun θ => ?_⟩
    have hsθ : ε * Real.sin (Φ θ) ∈ Icc (-ε) ε := abs_le.1 (by
      rw [abs_mul, abs_of_pos hε0]
      have := Real.abs_sin_le_one (Φ θ)
      nlinarith)
    have h1 := hYmono.monotoneOn hm hsθ hsθ.1
    have h2 := hYmono.monotoneOn hsθ hM hsθ.2
    constructor
    · exact (min_le_left _ _).trans h1
    · have hc : 0 < min (Y (-ε)) (1 / Y ε) := lt_min hYm (by positivity)
      have := one_div_le_one_div_of_le hc (min_le_right (Y (-ε)) (1 / Y ε))
      rw [one_div_one_div] at this
      exact h2.trans this
  · -- closure forces a rational period
    intro m hper
    have hud : ∀ θ, HasDerivAt (fun θ => Y (ε * Real.sin (Φ θ))) (ε * Real.cos (Φ θ)) θ := by
      intro θ
      have hsd := ((hΦd θ).sin).const_mul ε
      have := (hY _ (hs θ)).comp θ hsd
      have hp := (hψp (ε * Real.sin (Φ θ))).ne'
      have key : ψ (ε * Real.sin (Φ θ)) * (ε * (Real.cos (Φ θ) * (κ (Φ θ))⁻¹)) =
          ε * Real.cos (Φ θ) := by
        show ψ (ε * Real.sin (Φ θ)) * (ε * (Real.cos (Φ θ) * (ψ (ε * Real.sin (Φ θ)))⁻¹)) = _
        field_simp
      exact this.congr_deriv key
    have h1 := (hud (0 + 2 * Real.pi * m)).comp_add_const 0 (2 * Real.pi * m)
    have h2 : (fun θ => Y (ε * Real.sin (Φ (θ + 2 * Real.pi * m)))) =
        fun θ => Y (ε * Real.sin (Φ θ)) := funext hper
    rw [h2] at h1
    have h3 := h1.unique (hud 0)
    rw [zero_add, hΦ0, Real.cos_zero, mul_one] at h3
    have h4 : Real.cos (Φ (2 * Real.pi * m)) = 1 := by
      have := mul_left_cancel₀ hε0.ne' (h3.trans (mul_one ε).symm)
      exact this
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h4
    refine ⟨n, ?_⟩
    have := hTint n
    rw [hn, hTΦ] at this
    rw [← this]

end Physics.Bertrand
