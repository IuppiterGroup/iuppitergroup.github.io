-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import Physics.Bertrand.Period
import Physics.Bertrand.Jets

/-!
# Bertrand's theorem, part 5: the amplitude correction for a power law

luppiter Group LLC, prepared with Claude.

For the power law `F r = -k r^(β² - 3)` and the circular orbit `r = 1` (with `h² = k`) the Binet
equation reads `u'' = u^(1-β²) - u`; in the displacement `x = u - 1` the force is
`G x = (1 + x)^(1-β²) - (1 + x)`. We expand `G` to third order, the potential to fourth, and
push the expansion through the Morse chart: the period of the orbit of amplitude `ε` is
`2π/β + π ψ₂ ε² + O(ε³)` with `ψ₂ = (β² - 1)(β² - 4) / (12 β³)`, the classical
Lindstedt–Poincaré correction. Isochrony therefore forces `β² = 1` or `β² = 4`.
-/

open Set Filter Topology Asymptotics

namespace Physics.Bertrand

theorem rpow_hasDerivAt (q : ℝ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun x => (1 + x) ^ q) (q * (1 + x) ^ (q - 1)) x := by
  have := ((hasDerivAt_id' x).const_add 1).rpow_const (p := q)
    (Or.inl (by linarith : (1 + x) ≠ 0))
  convert this using 1; ring

theorem eventually_gt_neg_one : ∀ᶠ x in 𝓝 (0 : ℝ), -1 < x := Ioi_mem_nhds (by norm_num)

theorem rp0 (q : ℝ) : (fun x : ℝ => (1 + x) ^ q - 1) =O[𝓝 0] fun x => x ^ (0 + 1) := by
  apply bigO_of_deriv (R' := fun x => q * (1 + x) ^ (q - 1))
  · filter_upwards [eventually_gt_neg_one] with x hx
    exact (rpow_hasDerivAt q hx).sub_const 1
  · simp
  · have h : ContinuousAt (fun x : ℝ => q * (1 + x) ^ (q - 1)) 0 :=
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))).const_mul q
    simp only [pow_zero]
    exact h.tendsto.isBigO_one ℝ

theorem rp1 (q : ℝ) : (fun x : ℝ => (1 + x) ^ q - 1 - q * x) =O[𝓝 0] fun x => x ^ (1 + 1) := by
  apply bigO_of_deriv (R' := fun x => q * (1 + x) ^ (q - 1) - q)
  · filter_upwards [eventually_gt_neg_one] with x hx
    have := ((rpow_hasDerivAt q hx).sub_const 1).sub ((hasDerivAt_id' x).const_mul q)
    convert this using 1; ring
  · simp
  · exact ((rp0 (q - 1)).const_mul_left q).congr_left fun x => by ring

theorem rp2 (q : ℝ) : (fun x : ℝ => (1 + x) ^ q - 1 - q * x - q * (q - 1) / 2 * x ^ 2)
    =O[𝓝 0] fun x => x ^ (2 + 1) := by
  apply bigO_of_deriv (R' := fun x => q * (1 + x) ^ (q - 1) - q - q * (q - 1) * x)
  · filter_upwards [eventually_gt_neg_one] with x hx
    have := (((rpow_hasDerivAt q hx).sub_const 1).sub ((hasDerivAt_id' x).const_mul q)).sub
      ((hasDerivAt_pow 2 x).const_mul (q * (q - 1) / 2))
    convert this using 1
    norm_num; ring
  · simp
  · exact ((rp1 (q - 1)).const_mul_left q).congr_left fun x => by ring

theorem rp3 (q : ℝ) : (fun x : ℝ => (1 + x) ^ q - 1 - q * x - q * (q - 1) / 2 * x ^ 2 -
    q * (q - 1) * (q - 2) / 6 * x ^ 3) =O[𝓝 0] fun x => x ^ (3 + 1) := by
  apply bigO_of_deriv (R' := fun x => q * (1 + x) ^ (q - 1) - q - q * (q - 1) * x -
    q * (q - 1) * (q - 2) / 2 * x ^ 2)
  · filter_upwards [eventually_gt_neg_one] with x hx
    have := ((((rpow_hasDerivAt q hx).sub_const 1).sub ((hasDerivAt_id' x).const_mul q)).sub
      ((hasDerivAt_pow 2 x).const_mul (q * (q - 1) / 2))).sub
      ((hasDerivAt_pow 3 x).const_mul (q * (q - 1) * (q - 2) / 6))
    convert this using 1
    norm_num; ring
  · simp
  · exact ((rp2 (q - 1)).const_mul_left q).congr_left fun x => by ring

/-- Dividing an expansion by `x`. -/
theorem jet2_div_x {f : ℝ → ℝ} {c₁ c₂ c₃ : ℝ}
    (h : (fun x => f x - (c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)) =O[𝓝 0] fun x => x ^ 4) :
    Jet2 (fun x => if x = 0 then c₁ else f x / x) c₁ c₂ c₃ := by
  obtain ⟨C, hC, hb⟩ := isBigO_iff'.1 h
  apply IsBigO.of_bound C
  filter_upwards [hb] with x hx
  by_cases hx0 : x = 0
  · subst hx0; simp
  · simp only [hx0, ite_false]
    have e : f x / x - (c₁ + c₂ * x + c₃ * x ^ 2) =
        (f x - (c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)) / x := by field_simp
    rw [e, norm_div]
    have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
    rw [div_le_iff₀ hxp]
    simp only [norm_pow] at hx ⊢
    calc _ ≤ C * ‖x‖ ^ 4 := hx
      _ = C * ‖x‖ ^ 3 * ‖x‖ := by ring

/-- Dividing an expansion by `x²`. -/
theorem jet2_div_x2 {f : ℝ → ℝ} {c₂ c₃ c₄ : ℝ}
    (h : (fun x => f x - (c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4)) =O[𝓝 0] fun x => x ^ 5) :
    Jet2 (fun x => if x = 0 then c₂ else f x / x ^ 2) c₂ c₃ c₄ := by
  obtain ⟨C, hC, hb⟩ := isBigO_iff'.1 h
  apply IsBigO.of_bound C
  filter_upwards [hb] with x hx
  by_cases hx0 : x = 0
  · subst hx0; simp
  · simp only [hx0, ite_false]
    have e : f x / x ^ 2 - (c₂ + c₃ * x + c₄ * x ^ 2) =
        (f x - (c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4)) / x ^ 2 := by field_simp
    rw [e, norm_div]
    have hxp : 0 < ‖x ^ 2‖ := norm_pos_iff.2 (pow_ne_zero 2 hx0)
    rw [div_le_iff₀ hxp]
    simp only [norm_pow] at hx ⊢
    calc _ ≤ C * ‖x‖ ^ 5 := hx
      _ = C * ‖x‖ ^ 3 * ‖x‖ ^ 2 := by ring

/-- **The amplitude correction.** For the power-law force, if the Morse chart data of the
circular orbit `r = 1` make the period independent of the amplitude, then `β² ∈ {1, 4}`. -/
theorem power_law_iso {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) {X ψ : ℝ → ℝ}
    (hXc : Continuous X) (hψc : Continuous ψ) (hX0 : X 0 = 0)
    (hrel : ∀ s, |s| < δ →
      mσ (fun x => (1 + x) ^ (1 - β ^ 2) - (1 + x)) (β ^ 2) (X s) = s ∧
      ψ s = mP (fun x => (1 + x) ^ (1 - β ^ 2) - (1 + x)) (β ^ 2) (X s))
    (hiso : ∀ ε, 0 ≤ ε → ε < δ →
      ∫ t in (0 : ℝ)..2 * Real.pi, ψ (ε * Real.sin t) =
        2 * Real.pi * (Real.sqrt (β ^ 2) / β ^ 2)) :
    (β ^ 2 - 1) * (β ^ 2 - 4) = 0 := by
  set G : ℝ → ℝ := fun x => (1 + x) ^ (1 - β ^ 2) - (1 + x) with hGdef
  set p := 1 - β ^ 2 with hp
  set a := β ^ 2 with ha
  set b := p * (p - 1) / 2 with hb
  set c := p * (p - 1) * (p - 2) / 6 with hc
  have hβ0 : β ≠ 0 := hβ.ne'
  have ha0 : a ≠ 0 := by positivity
  -- third-order expansion of the force
  have hG3 : (fun x => G x - ((p - 1) * x + b * x ^ 2 + c * x ^ 3)) =O[𝓝 0]
      fun x => x ^ 4 :=
    (rp3 p).congr_left fun x => by simp only [hGdef, hb, hc]; ring
  -- continuity of `G` near `0`
  have hGc : ContinuousOn G (Ioo (-(1 / 2)) (1 / 2)) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have h1 : (1 + x) ≠ 0 := by linarith [hx.1]
    exact ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1)).sub
      (continuousAt_const.add continuousAt_id)
  -- fourth-order expansion of the potential
  have hV : (fun x => potV G x - (a / 2 * x ^ 2 + (-b / 3) * x ^ 3 + (-c / 4) * x ^ 4))
      =O[𝓝 0] fun x => x ^ (4 + 1) := by
    apply bigO_of_deriv (R' := fun x => -G x - (a * x + (-b) * x ^ 2 + (-c) * x ^ 3))
    · filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      have h1 := potV_hasDerivAt hGc hx
      have h2 := (((hasDerivAt_pow 2 x).const_mul (a / 2)).add
        ((hasDerivAt_pow 3 x).const_mul (-b / 3))).add ((hasDerivAt_pow 4 x).const_mul (-c / 4))
      convert h1.sub h2 using 1
      norm_num; ring
    · simp [potV_zero]
    · exact (hG3.neg_left).congr_left fun x => by simp only [hp, ha]; ring
  -- jets of `H = -G/x` and `W = 2V/x²`
  have hJH : Jet2 (mH G a) a (-b) (-c) := by
    have := jet2_div_x (f := fun x => -G x) (c₁ := a) (c₂ := -b) (c₃ := -c)
      ((hG3.neg_left).congr_left fun x => by simp only [hp, ha]; ring)
    exact this.congr (Eventually.of_forall fun x => by simp [mH])
  have hJW : Jet2 (mW G a) a (-2 * b / 3) (-c / 2) := by
    have := jet2_div_x2 (f := fun x => 2 * potV G x) (c₂ := a) (c₃ := -2 * b / 3) (c₄ := -c / 2)
      ((hV.const_mul_left 2).congr_left fun x => by ring)
    exact this.congr (Eventually.of_forall fun x => by simp [mW])
  -- `√W`, `1/H`, `P = √W/H` and `σ = x √W`
  set e₁ := (-2 * b / 3) / (2 * β) with he₁
  set e₂ := ((-c / 2) - e₁ ^ 2) / (2 * β) with he₂
  have hJs : Jet2 (fun x => Real.sqrt (mW G a x)) β e₁ e₂ :=
    hJW.sqrt hβ rfl (by rw [he₁]; field_simp) (by rw [he₂]; field_simp; ring)
  set d₀ := 1 / a with hd₀
  set d₁ := b * d₀ / a with hd₁
  set d₂ := (b * d₁ + c * d₀) / a with hd₂
  have hJi : Jet2 (fun x => (mH G a x)⁻¹) d₀ d₁ d₂ :=
    hJH.inv ha0 (by rw [hd₀]; field_simp) (by rw [hd₁]; field_simp; ring)
      (by rw [hd₂]; field_simp; ring)
  have hJP : Jet2 (mP G a) (β * d₀) (β * d₁ + e₁ * d₀) (β * d₂ + e₁ * d₁ + e₂ * d₀) :=
    (hJs.mul hJi).congr (Eventually.of_forall fun x => by simp [mP, div_eq_mul_inv])
  have hJσ : Jet2 (mσ G a) 0 β e₁ :=
    hJs.x_mul.congr (Eventually.of_forall fun x => by simp [mσ])
  -- the inverse chart `X`
  have hXt : Tendsto X (𝓝 0) (𝓝 0) := by
    have := hXc.tendsto 0; rwa [hX0] at this
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  set X₁ := 1 / β with hX₁
  set X₂ := -e₁ * X₁ ^ 2 / β with hX₂
  have hJX : Jet2 X 0 X₁ X₂ :=
    hJσ.inverse hXt (hnear.mono fun s hs => (hrel s hs).1) (by rw [hX₁]; field_simp)
      (by rw [hX₂]; field_simp; ring)
  -- the period density `ψ = P ∘ X`
  have hJψ := (hJP.comp hJX).congr (hnear.mono fun s hs => (hrel s hs).2.symm)
  have hcoef := jet2_coeff_eq_zero_of_iso hJψ hψc hδ (fun ε h0 h1 => by
    rw [hiso ε h0.le h1, Real.sqrt_sq hβ.le, hd₀, ha, mul_one_div])
  -- the coefficient is `(β² - 1)(β² - 4) / (12 β³)`
  have hval : (β * d₁ + e₁ * d₀) * X₂ + (β * d₂ + e₁ * d₁ + e₂ * d₀) * X₁ ^ 2 =
      (β ^ 2 - 1) * (β ^ 2 - 4) / (12 * β ^ 3) := by
    simp only [hX₁, hX₂, hd₀, hd₁, hd₂, he₁, he₂, hb, hc, hp, ha]
    field_simp
    ring
  rw [hval] at hcoef
  have h3 : (12 * β ^ 3) ≠ 0 := by positivity
  exact (div_eq_zero_iff.1 hcoef).resolve_right h3

end Physics.Bertrand
