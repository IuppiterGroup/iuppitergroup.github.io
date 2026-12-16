-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import Physics.Bertrand.PowerJet

/-!
# Bertrand's theorem

Copyright 2026 luppiter Group LLC. Prepared with Claude. Licensed under the Apache License,
Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

A particle moves in a plane under a central force of magnitude `F r` along the radius (per unit
mass; `F r < 0` means attraction). With angular momentum per unit mass `h ≠ 0`, the shape of the
orbit in polar coordinates `r = 1 / u(θ)` obeys Binet's orbit equation

  `u'' + u = -F (1 / u) / (h² u²)`.

The definitions and the three main statements below are copied verbatim from
`Physics/Spec/BertrandSpec.lean`.

Proof route.
* `bertrandHyp_hooke`: for Hooke's law `w = u²` solves `w'' + 4 w = const`, so every orbit has
  period `π` in the angle.
* `bertrand_power_law`: around the circular orbit of radius `r₀` the Binet equation is a
  one-degree-of-freedom oscillator `u'' = g u` with linear frequency `β(r₀) = √(3 + r₀ F'/F)`.
  The Morse chart of its potential well (`Physics/Bertrand/Morse.lean`) produces, for every small
  amplitude `ε`, an explicit bounded orbit whose period is `Θ ε = ∫₀^{2π} ψ (ε sin t) dt`
  (`Physics/Bertrand/Orbit.lean`). Closure makes every `Θ ε` a rational multiple of `2π`;
  `Θ` is continuous, so it is constant and `β(r₀)` is rational (`Physics/Bertrand/Period.lean`).
  A continuous rational-valued `β` is constant, and `r F'/F = β² - 3` integrates to a power law.
-/

open scoped ContDiff
open Set Filter Topology

namespace Physics

/-- `u` (as a function of the polar angle) is the shape `r = 1/u` of an orbit under the central
force `F` with angular momentum per unit mass `h`: a positive solution of Binet's equation. -/
def IsOrbitShape (F : ℝ → ℝ) (h : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ θ, 0 < u θ) ∧ ∃ u' : ℝ → ℝ, ∀ θ, HasDerivAt u (u' θ) θ ∧
    HasDerivAt u' (-F (1 / u θ) / (h ^ 2 * u θ ^ 2) - u θ) θ

/-- The orbit is bounded: the radius `1/u` stays between two positive constants. -/
def IsBoundedShape (u : ℝ → ℝ) : Prop := ∃ c > 0, ∀ θ, c ≤ u θ ∧ u θ ≤ 1 / c

/-- The orbit closes after `m ≥ 1` revolutions. -/
def IsClosedShape (u : ℝ → ℝ) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ θ, u (θ + 2 * Real.pi * m) = u θ

/-- Hypotheses of Bertrand's theorem: a smooth attractive central force whose circular orbits are
all stable (`3F + rF' < 0`), such that every bounded orbit closes. -/
structure BertrandHyp (F : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ F (Set.Ioi 0)
  attractive : ∀ r > 0, F r < 0
  stable : ∀ r > 0, 3 * F r + r * deriv F r < 0
  closed : ∀ h ≠ 0, ∀ u, IsOrbitShape F h u → IsBoundedShape u → IsClosedShape u

/-- Solutions of `e'' = -c e` (`c > 0`) with zero initial data vanish (energy argument). -/
theorem osc_eq_zero {c : ℝ} (hc : 0 < c) {e e' : ℝ → ℝ} (he : ∀ θ, HasDerivAt e (e' θ) θ)
    (he' : ∀ θ, HasDerivAt e' (-c * e θ) θ) (h0 : e 0 = 0) (h1 : e' 0 = 0) (θ : ℝ) :
    e θ = 0 := by
  have hN : ∀ x, HasDerivAt (fun x => e' x ^ 2 + c * e x ^ 2) 0 x := by
    intro x
    have := ((he' x).pow 2).add (((he x).pow 2).const_mul c)
    convert this using 1
    norm_num
    ring
  have hc0 := is_const_of_deriv_eq_zero (fun x => (hN x).differentiableAt)
    (fun x => (hN x).deriv) θ 0
  simp only [h0, h1] at hc0
  have : c * e θ ^ 2 = 0 := by nlinarith [sq_nonneg (e' θ), sq_nonneg (e θ)]
  have := (mul_eq_zero.1 this).resolve_left hc.ne'
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

/-- Under Hooke's law every orbit shape has period `π`. -/
theorem hooke_period (k h : ℝ) (hh : h ≠ 0) (u : ℝ → ℝ)
    (hu : IsOrbitShape (fun r => -k * r) h u) (θ : ℝ) : u (θ + Real.pi) = u θ := by
  obtain ⟨hpos, u', hd⟩ := hu
  set c := k / h ^ 2 with hc
  have hh2 : 0 < h ^ 2 := by positivity
  have hd1 : ∀ θ, HasDerivAt u (u' θ) θ := fun θ => (hd θ).1
  have hd2 : ∀ θ, HasDerivAt u' (c / u θ ^ 3 - u θ) θ := by
    intro θ
    convert (hd θ).2 using 1
    have := (hpos θ).ne'
    rw [hc]
    field_simp
  -- energy
  have hE : ∀ x, HasDerivAt (fun x => u' x ^ 2 + u x ^ 2 + c * (u x ^ 2)⁻¹) 0 x := by
    intro x
    have h1 := ((hd2 x).pow 2).add ((hd1 x).pow 2)
    have h2 := (((hd1 x).pow 2).inv (pow_ne_zero 2 (hpos x).ne')).const_mul c
    convert h1.add h2 using 1
    have := (hpos x).ne'
    simp only [Pi.pow_apply]
    field_simp
    ring
  set E₀ := u' 0 ^ 2 + u 0 ^ 2 + c * (u 0 ^ 2)⁻¹ with hE₀
  have hEc : ∀ x, u' x ^ 2 + u x ^ 2 + c * (u x ^ 2)⁻¹ = E₀ := fun x =>
    is_const_of_deriv_eq_zero (fun x => (hE x).differentiableAt) (fun x => (hE x).deriv) x 0
  -- z = u² - E₀/2 solves z'' = -4 z
  have hz1 : ∀ x, HasDerivAt (fun x => u x ^ 2 - E₀ / 2) (2 * u x * u' x) x := by
    intro x
    convert ((hd1 x).pow 2).sub_const (E₀ / 2) using 1
    ring
  have hz2 : ∀ x, HasDerivAt (fun x => 2 * u x * u' x) (-4 * (u x ^ 2 - E₀ / 2)) x := by
    intro x
    convert ((hd1 x).const_mul 2).mul (hd2 x) using 1
    have := (hpos x).ne'
    rw [← hEc x]
    field_simp
    ring
  set z := fun x => u x ^ 2 - E₀ / 2 with hz
  set z' := fun x => 2 * u x * u' x with hz'
  set e := fun x => z x - (z 0 * Real.cos (2 * x) + z' 0 / 2 * Real.sin (2 * x)) with he
  set e' := fun x => z' x - (-(2 * z 0) * Real.sin (2 * x) + z' 0 * Real.cos (2 * x)) with he'
  have hcos : ∀ x, HasDerivAt (fun x => Real.cos (2 * x)) (-(2 * Real.sin (2 * x))) x := by
    intro x
    convert ((hasDerivAt_id' x).const_mul 2).cos using 1
    ring
  have hsin : ∀ x, HasDerivAt (fun x => Real.sin (2 * x)) (2 * Real.cos (2 * x)) x := by
    intro x
    convert ((hasDerivAt_id' x).const_mul 2).sin using 1
    ring
  have hee : ∀ x, HasDerivAt e (e' x) x := by
    intro x
    convert (hz1 x).sub (((hcos x).const_mul (z 0)).add ((hsin x).const_mul (z' 0 / 2))) using 1
    simp only [he', hz']
    ring
  have hee' : ∀ x, HasDerivAt e' (-4 * e x) x := by
    intro x
    convert (hz2 x).sub (((hsin x).const_mul (-(2 * z 0))).add ((hcos x).const_mul (z' 0)))
      using 1
    simp only [he, hz]
    ring
  have he0 : e 0 = 0 := by simp [he]
  have he'0 : e' 0 = 0 := by simp [he']
  have key : ∀ x, z x = z 0 * Real.cos (2 * x) + z' 0 / 2 * Real.sin (2 * x) := by
    intro x
    have := osc_eq_zero (by norm_num : (0:ℝ) < 4) hee hee' he0 he'0 x
    simp only [he] at this
    linarith
  have hsq : u (θ + Real.pi) ^ 2 = u θ ^ 2 := by
    have h1 := key (θ + Real.pi)
    have h2 := key θ
    have hc2 : Real.cos (2 * (θ + Real.pi)) = Real.cos (2 * θ) := by
      rw [show 2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi by ring, Real.cos_add_two_pi]
    have hs2 : Real.sin (2 * (θ + Real.pi)) = Real.sin (2 * θ) := by
      rw [show 2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi by ring, Real.sin_add_two_pi]
    rw [hc2, hs2, ← h2] at h1
    simp only [hz] at h1
    linarith
  exact (pow_left_inj₀ (hpos _).le (hpos _).le (by norm_num)).1 hsq

/-- The hypotheses are not vacuous: Hooke's law satisfies them. -/
theorem bertrandHyp_hooke (k : ℝ) (hk : 0 < k) : BertrandHyp (fun r => -k * r) := by
  refine ⟨by fun_prop, fun r hr => by nlinarith, fun r hr => ?_, fun h hh u hu _ => ?_⟩
  · have : deriv (fun r => -k * r) r = -k := by
      simp
    rw [this]; nlinarith
  · refine ⟨1, one_pos, fun θ => ?_⟩
    have h1 := hooke_period k h hh u hu θ
    have h2 := hooke_period k h hh u hu (θ + Real.pi)
    rw [show θ + 2 * Real.pi * ((1 : ℕ) : ℝ) = θ + Real.pi + Real.pi by push_cast; ring, h2, h1]

/-- Under the inverse-square law every orbit shape has period `2π`. -/
theorem kepler_period (k h : ℝ) (hh : h ≠ 0) (u : ℝ → ℝ)
    (hu : IsOrbitShape (fun r => -k / r ^ 2) h u) (θ : ℝ) :
    u (θ + 2 * Real.pi) = u θ := by
  obtain ⟨hpos, u', hd⟩ := hu
  set c := k / h ^ 2 with hc
  have hd1 : ∀ θ, HasDerivAt u (u' θ) θ := fun θ => (hd θ).1
  have hd2 : ∀ θ, HasDerivAt u' (-1 * (u θ - c)) θ := by
    intro θ
    convert (hd θ).2 using 1
    have := (hpos θ).ne'
    rw [hc]
    field_simp
    ring
  set e := fun x => u x - c - ((u 0 - c) * Real.cos x + u' 0 * Real.sin x) with he
  set e' := fun x => u' x - (-(u 0 - c) * Real.sin x + u' 0 * Real.cos x) with he'
  have hee : ∀ x, HasDerivAt e (e' x) x := by
    intro x
    convert ((hd1 x).sub_const c).sub (((Real.hasDerivAt_cos x).const_mul (u 0 - c)).add
      ((Real.hasDerivAt_sin x).const_mul (u' 0))) using 1
    simp only [he']
    ring
  have hee' : ∀ x, HasDerivAt e' (-1 * e x) x := by
    intro x
    convert (hd2 x).sub (((Real.hasDerivAt_sin x).const_mul (-(u 0 - c))).add
      ((Real.hasDerivAt_cos x).const_mul (u' 0))) using 1
    simp only [he]
    ring
  have he0 : e 0 = 0 := by simp [he]
  have he'0 : e' 0 = 0 := by simp [he']
  have key : ∀ x, u x = c + ((u 0 - c) * Real.cos x + u' 0 * Real.sin x) := by
    intro x
    have := osc_eq_zero one_pos hee hee' he0 he'0 x
    simp only [he] at this
    linarith
  rw [key (θ + 2 * Real.pi), key θ, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The inverse-square law satisfies the hypotheses of Bertrand's theorem. -/
theorem bertrandHyp_gravity (k : ℝ) (hk : 0 < k) : BertrandHyp (fun r => -k / r ^ 2) where
  smooth := contDiffOn_const.div (contDiffOn_id.pow 2) fun r hr => pow_ne_zero _ (ne_of_gt hr)
  attractive := fun r hr => div_neg_of_neg_of_pos (by linarith) (by positivity)
  stable := fun r hr => by
    have hd : HasDerivAt (fun r => -k / r ^ 2) (2 * k / r ^ 3) r := by
      have := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 (ne_of_gt hr))).const_mul (-k)
      convert this using 1
      · funext x; simp [div_eq_mul_inv]
      · have := ne_of_gt hr
        field_simp
        ring
    rw [hd.deriv]
    have : 3 * (-k / r ^ 2) + r * (2 * k / r ^ 3) = -k / r ^ 2 := by
      have := ne_of_gt hr
      field_simp
      ring
    rw [this]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  closed := fun h hh u hu _ => ⟨1, one_pos, fun θ => by
    rw [Nat.cast_one, mul_one]; exact kepler_period k h hh u hu θ⟩

open Physics.Bertrand in
/-- Every circular orbit has a rational linear frequency `√(3 + r₀ F'(r₀) / F(r₀))`. -/
theorem frequency_rational (F : ℝ → ℝ) (hF : BertrandHyp F) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ q : ℚ, Real.sqrt (3 + r₀ * deriv F r₀ / F r₀) = q := by
  have hFr := hF.attractive r₀ hr₀
  set D := deriv F r₀ with hD
  set a := 3 + r₀ * D / F r₀ with ha_def
  have ha : 0 < a := by
    have e : a = (3 * F r₀ + r₀ * D) / F r₀ := by have := hFr.ne; rw [ha_def]; field_simp
    rw [e]; exact div_pos_of_neg_of_neg (hF.stable r₀ hr₀) hFr
  set u₀ := 1 / r₀ with hu₀
  have hu₀p : 0 < u₀ := by positivity
  have hinvu₀ : 1 / u₀ = r₀ := by rw [hu₀, one_div_one_div]
  have hh2p : 0 < -F r₀ * r₀ ^ 3 := by have : 0 < -F r₀ := by linarith
                                       positivity
  set h := Real.sqrt (-F r₀ * r₀ ^ 3) with hh
  have hh2 : h ^ 2 = -F r₀ * r₀ ^ 3 := Real.sq_sqrt hh2p.le
  have hh0 : h ≠ 0 := (Real.sqrt_pos.2 hh2p).ne'
  set g : ℝ → ℝ := fun v => -F (1 / v) / (h ^ 2 * v ^ 2) - v with hg
  have hFc : ContinuousOn F (Ioi 0) := hF.smooth.continuousOn
  have hFdiff : DifferentiableOn ℝ F (Ioi 0) := hF.smooth.differentiableOn (by simp)
  set ρ := u₀ / 2 with hρ
  have hρp : 0 < ρ := by positivity
  have hgc : ContinuousOn g (Ioo (u₀ - ρ) (u₀ + ρ)) := by
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun v : ℝ => F (1 / v)) v :=
      (hFc.continuousAt (isOpen_Ioi.mem_nhds (by positivity : (0 : ℝ) < 1 / v))).comp
        (continuousAt_const.div continuousAt_id hv0.ne')
    exact (h1.neg.div (continuousAt_const.mul (continuousAt_id.pow 2))
      (mul_ne_zero (pow_ne_zero 2 hh0) (pow_ne_zero 2 hv0.ne'))).sub continuousAt_id
  have hg0 : g u₀ = 0 := by
    simp only [hg, hh2, hu₀]
    have := hFr.ne
    field_simp
    ring
  have hgd : HasDerivAt g (-a) u₀ := by
    have hFd : HasDerivAt F D (1 / u₀) := by
      rw [hinvu₀]
      exact (hFdiff.differentiableAt (isOpen_Ioi.mem_nhds hr₀)).hasDerivAt
    have hinv : HasDerivAt (fun v : ℝ => 1 / v) (-(u₀ ^ 2)⁻¹) u₀ := by
      simpa only [one_div] using hasDerivAt_inv hu₀p.ne'
    have hFd' : HasDerivAt (fun v => F (1 / v)) (D * -(u₀ ^ 2)⁻¹) u₀ := hFd.comp u₀ hinv
    have h2 : HasDerivAt (fun v : ℝ => h ^ 2 * v ^ 2) (h ^ 2 * (2 * u₀)) u₀ := by
      convert (hasDerivAt_pow 2 u₀).const_mul (h ^ 2) using 1; norm_num
    have hne : h ^ 2 * u₀ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hh0) (pow_ne_zero 2 hu₀p.ne')
    have h3 : HasDerivAt g ((-(D * -(u₀ ^ 2)⁻¹) * (h ^ 2 * u₀ ^ 2) -
        -F (1 / u₀) * (h ^ 2 * (2 * u₀))) / (h ^ 2 * u₀ ^ 2) ^ 2 - 1) u₀ :=
      (hFd'.neg.div h2 hne).sub (hasDerivAt_id u₀)
    refine h3.congr_deriv ?_
    rw [hinvu₀, hh2, hu₀, ha_def]
    have := hFr.ne
    field_simp
    ring
  have hcl : ∀ u u' : ℝ → ℝ, (∀ θ, 0 < u θ) →
      (∀ θ, HasDerivAt u (u' θ) θ ∧ HasDerivAt u' (g (u θ)) θ) →
      (∃ c > 0, ∀ θ, c ≤ u θ ∧ u θ ≤ 1 / c) →
      ∃ m : ℕ, 0 < m ∧ ∀ θ, u (θ + 2 * Real.pi * m) = u θ :=
    fun u u' hpos hd hb => hF.closed h hh0 u ⟨hpos, u', hd⟩ hb
  obtain ⟨-, -, -, -, -, -, -, -, -, q, hq⟩ :=
    isochrony hρp (by linarith) hgc hg0 hgd ha hcl
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  rw [Real.sqrt_div_self'] at hq
  have hq0 : (q : ℝ) ≠ 0 := by rw [← hq]; positivity
  refine ⟨q⁻¹, ?_⟩
  push_cast
  rw [← hq, one_div, inv_inv]

/-- First half of Bertrand's theorem: the force is a power law `-k r^(β² - 3)`. -/
theorem bertrand_power_law (F : ℝ → ℝ) (hF : BertrandHyp F) :
    ∃ k > 0, ∃ β > (0 : ℝ), ∀ r > 0, F r = -k * r ^ (β ^ 2 - 3) := by
  set β : ℝ → ℝ := fun r => Real.sqrt (3 + r * deriv F r / F r) with hβ
  have hFc : ContinuousOn F (Ioi 0) := hF.smooth.continuousOn
  have hdc : ContinuousOn (deriv F) (Ioi 0) :=
    hF.smooth.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
  have hFdiff : DifferentiableOn ℝ F (Ioi 0) := hF.smooth.differentiableOn (by simp)
  have hβc : ContinuousOn β (Ioi 0) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add
      ((continuousOn_id.mul hdc).div hFc fun r hr => (hF.attractive r hr).ne))
  have hpos : ∀ r > 0, 0 < 3 + r * deriv F r / F r := by
    intro r hr
    have e : 3 + r * deriv F r / F r = (3 * F r + r * deriv F r) / F r := by
      have := (hF.attractive r hr).ne; field_simp
    rw [e]; exact div_pos_of_neg_of_neg (hF.stable r hr) (hF.attractive r hr)
  have hconst : ∀ r > 0, β r = β 1 := by
    intro r hr
    have hq : ∀ x > 0, ∃ q : ℚ, β x = q * 1 := fun x hx => by
      obtain ⟨q, hq⟩ := frequency_rational F hF x hx
      exact ⟨q, by rw [mul_one]; exact hq⟩
    rcases le_total 1 r with h1 | h1
    · exact Physics.Bertrand.eq_of_rat_values h1 one_pos
        (hβc.mono fun x hx => lt_of_lt_of_le one_pos hx.1)
        (fun x hx => hq x (by linarith [hx.1]))
    · exact (Physics.Bertrand.eq_of_rat_values h1 one_pos
        (hβc.mono fun x hx => lt_of_lt_of_le hr hx.1)
        (fun x hx => hq x (by linarith [hx.1]))).symm
  set b := β 1 with hb
  have hbpos : 0 < b := Real.sqrt_pos.2 (hpos 1 one_pos)
  set α := b ^ 2 - 3 with hα
  have hlog : ∀ r > 0, r * deriv F r / F r = α := by
    intro r hr
    have h1 := hconst r hr
    have h2 : β r ^ 2 = 3 + r * deriv F r / F r := Real.sq_sqrt (hpos r hr).le
    rw [h1] at h2
    rw [hα, h2]; ring
  set Q : ℝ → ℝ := fun r => F r * r ^ (-α) with hQ
  have hQd : ∀ r > 0, HasDerivAt Q 0 r := by
    intro r hr
    have hFd : HasDerivAt F (deriv F r) r :=
      (hFdiff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
    have hp := Real.hasDerivAt_rpow_const (p := -α) (Or.inl hr.ne')
    have := hFd.mul hp
    convert this using 1
    have hFr := (hF.attractive r hr).ne
    have hl := hlog r hr
    have hDr : deriv F r = α * F r / r := by
      field_simp at hl ⊢; linarith
    rw [Real.rpow_sub_one hr.ne', hDr]
    field_simp
    ring
  have hQc : ∀ r > 0, Q r = Q 1 := by
    intro r hr
    apply IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi (convex_Ioi 0).isPreconnected
    · exact fun x hx => (hQd x hx).differentiableAt.differentiableWithinAt
    · exact fun x hx => (hQd x hx).deriv
    · exact hr
    · exact (show (0 : ℝ) < 1 from one_pos)
  refine ⟨-F 1, by linarith [hF.attractive 1 one_pos], b, hbpos, fun r hr => ?_⟩
  have h1 := hQc r hr
  simp only [hQ, Real.one_rpow, mul_one] at h1
  have hrp : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  rw [Real.rpow_neg hr.le] at h1
  rw [← hα, neg_neg, ← h1]
  field_simp

open Physics.Bertrand in
/-- **Bertrand's theorem (1873).** If every bounded orbit closes, the force is either the
inverse-square law (gravity, Coulomb) or Hooke's law (an ideal spring). -/
theorem bertrand (F : ℝ → ℝ) (hF : BertrandHyp F) :
    ∃ k > 0, (∀ r > 0, F r = -k / r ^ 2) ∨ (∀ r > 0, F r = -k * r) := by
  obtain ⟨k, hk, β, hβ, hpow⟩ := bertrand_power_law F hF
  set g₁ : ℝ → ℝ := fun v => v ^ (1 - β ^ 2) - v with hg₁
  -- closure of the orbits of `u'' = u^(1-β²) - u` (Binet with `h² = k`)
  have hcl : ∀ u u' : ℝ → ℝ, (∀ θ, 0 < u θ) →
      (∀ θ, HasDerivAt u (u' θ) θ ∧ HasDerivAt u' (g₁ (u θ)) θ) →
      (∃ c > 0, ∀ θ, c ≤ u θ ∧ u θ ≤ 1 / c) →
      ∃ m : ℕ, 0 < m ∧ ∀ θ, u (θ + 2 * Real.pi * m) = u θ := by
    intro u u' hpos hd hb
    have hh2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
    have hh0 : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
    refine hF.closed (Real.sqrt k) hh0 u ⟨hpos, u', fun θ => ⟨(hd θ).1, ?_⟩⟩ hb
    have hu := hpos θ
    have e1 : u θ ^ (1 - β ^ 2) = (u θ ^ (β ^ 2 - 3))⁻¹ / u θ ^ 2 := by
      rw [show 1 - β ^ 2 = -(β ^ 2 - 3) - 2 by ring, Real.rpow_sub hu, Real.rpow_neg hu.le,
        Real.rpow_two]
    have e2 : (1 / u θ) ^ (β ^ 2 - 3) = (u θ ^ (β ^ 2 - 3))⁻¹ := by
      rw [one_div, Real.inv_rpow hu.le]
    have hp : 0 < u θ ^ (β ^ 2 - 3) := Real.rpow_pos_of_pos hu _
    convert (hd θ).2 using 1
    simp only [hg₁]
    rw [hpow (1 / u θ) (by positivity), hh2, e1, e2]
    field_simp
  have hgc : ContinuousOn g₁ (Ioo (1 - 1 / 2) (1 + 1 / 2)) := by
    intro v hv
    apply ContinuousAt.continuousWithinAt
    have hv0 : v ≠ 0 := by linarith [hv.1]
    exact (continuousAt_id.rpow_const (Or.inl hv0)).sub continuousAt_id
  have hg0 : g₁ 1 = 0 := by simp [hg₁]
  have hgd : HasDerivAt g₁ (-β ^ 2) 1 := by
    have := (Real.hasDerivAt_rpow_const (p := 1 - β ^ 2) (Or.inl one_ne_zero)).sub
      (hasDerivAt_id (1 : ℝ))
    have e : (1 - β ^ 2) * (1 : ℝ) ^ (1 - β ^ 2 - 1) - 1 = -β ^ 2 := by
      rw [Real.one_rpow]; ring
    rw [e] at this
    exact this
  obtain ⟨δ, hδ, X, ψ, hXc, hψc, hX0, hrel, hiso, -⟩ :=
    isochrony (u₀ := 1) (ρ := 1 / 2) (by norm_num) (by norm_num) hgc hg0 hgd (by positivity) hcl
  have key := power_law_iso hβ hδ hXc hψc hX0 hrel hiso
  refine ⟨k, hk, ?_⟩
  rcases mul_eq_zero.1 key with h1 | h4
  · left
    intro r hr
    rw [hpow r hr, show β ^ 2 - 3 = -2 by linarith, Real.rpow_neg hr.le, Real.rpow_two,
      div_eq_mul_inv]
  · right
    intro r hr
    rw [hpow r hr, show β ^ 2 - 3 = 1 by linarith, Real.rpow_one]

end Physics

#print axioms Physics.bertrand
#print axioms Physics.bertrandHyp_hooke
#print axioms Physics.bertrand_power_law
#print axioms Physics.bertrandHyp_gravity
