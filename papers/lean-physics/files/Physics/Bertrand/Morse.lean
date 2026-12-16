-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import Physics.Bertrand.Orbit

/-!
# Bertrand's theorem, part 2: the Morse chart of a potential well

luppiter Group LLC, prepared with Claude.

Let `G` be continuous near `0` with `G 0 = 0` and `G' 0 = -a < 0` (the force `x'' = G x` of a
one-degree-of-freedom oscillator near a stable equilibrium). With the potential
`V x = -∫₀ˣ G`, the Morse coordinate is `σ x = x √(2 V x / x²)`, so that `σ² = 2 V`. We show that
`σ` is a `C¹` chart near `0` with `σ' = H / √W` (`W = 2V/x²`, `H = -G/x`), invert it to get
`X = σ⁻¹`, and record `X' = P ∘ X` with `P = √W / H` and the identity `G (X s) X' s = -s`, which is
what `orbit_of_morse` needs.
-/

open Set Filter Topology

namespace Physics.Bertrand

/-- The potential `V x = -∫₀ˣ G`. -/
noncomputable def potV (G : ℝ → ℝ) (x : ℝ) : ℝ := -∫ y in (0 : ℝ)..x, G y

/-- `W x = 2 V x / x²`, extended by its limit `a` at `0`. -/
noncomputable def mW (G : ℝ → ℝ) (a x : ℝ) : ℝ := if x = 0 then a else 2 * potV G x / x ^ 2

/-- `H x = -G x / x`, extended by its limit `a` at `0`. -/
noncomputable def mH (G : ℝ → ℝ) (a x : ℝ) : ℝ := if x = 0 then a else -G x / x

/-- The Morse coordinate `σ x = x √(W x)`. -/
noncomputable def mσ (G : ℝ → ℝ) (a x : ℝ) : ℝ := x * Real.sqrt (mW G a x)

/-- `P = 1 / σ' = √W / H`. -/
noncomputable def mP (G : ℝ → ℝ) (a x : ℝ) : ℝ := Real.sqrt (mW G a x) / mH G a x

variable {G : ℝ → ℝ} {ρ a : ℝ}

theorem potV_zero : potV G 0 = 0 := by simp [potV]

theorem potV_hasDerivAt (hG : ContinuousOn G (Ioo (-ρ) ρ)) {x : ℝ} (hx : x ∈ Ioo (-ρ) ρ) :
    HasDerivAt (potV G) (-G x) x := by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have hsub : uIcc 0 x ⊆ Ioo (-ρ) ρ := ordConnected_Ioo.uIcc_subset h0 hx
  have := intervalIntegral.integral_hasDerivAt_right ((hG.mono hsub).intervalIntegrable)
    (hG.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hG.continuousAt (isOpen_Ioo.mem_nhds hx))
  exact this.neg

theorem mW_tendsto (hρ : 0 < ρ) (hG : ContinuousOn G (Ioo (-ρ) ρ)) (hG0 : G 0 = 0)
    (hGd : HasDerivAt G (-a) 0) :
    Tendsto (fun x => 2 * potV G x / x ^ 2) (𝓝[≠] 0) (𝓝 a) := by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  have hnhds : Ioo (-ρ) ρ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h0
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => 2 * -G x) (g' := fun x => 2 * x)
  · filter_upwards [nhdsWithin_le_nhds hnhds] with x hx
    exact (potV_hasDerivAt hG hx).const_mul 2
  · refine Eventually.of_forall fun x => ?_
    convert hasDerivAt_pow 2 x using 1
    norm_num
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero two_ne_zero hx
  · have h := (((potV_hasDerivAt hG h0).continuousAt).const_mul 2).tendsto
    rw [potV_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h := ((continuous_pow 2).tendsto (0 : ℝ))
    rw [zero_pow two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h := (hasDerivAt_iff_tendsto_slope.1 hGd).neg
    rw [neg_neg] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    rw [slope_def_field, hG0]
    field_simp
    ring

theorem mH_tendsto (hG0 : G 0 = 0) (hGd : HasDerivAt G (-a) 0) :
    Tendsto (fun x => -G x / x) (𝓝[≠] 0) (𝓝 a) := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hGd).neg
  rw [neg_neg] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field, hG0]
  ring

theorem mW_continuousAt_zero (hρ : 0 < ρ) (hG : ContinuousOn G (Ioo (-ρ) ρ)) (hG0 : G 0 = 0)
    (hGd : HasDerivAt G (-a) 0) : ContinuousAt (mW G a) 0 := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
  have : mW G a 0 = a := by simp [mW]
  rw [this]
  apply (mW_tendsto hρ hG hG0 hGd).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  simp [mW, hx']

theorem mH_continuousAt_zero (hG0 : G 0 = 0) (hGd : HasDerivAt G (-a) 0) :
    ContinuousAt (mH G a) 0 := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
  have : mH G a 0 = a := by simp [mH]
  rw [this]
  apply (mH_tendsto hG0 hGd).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  simp [mH, hx']

theorem mW_eventuallyEq {x : ℝ} (hx : x ≠ 0) :
    (fun y => 2 * potV G y / y ^ 2) =ᶠ[𝓝 x] mW G a := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  have hy' : y ≠ 0 := hy
  simp [mW, hy']

theorem mH_eventuallyEq {x : ℝ} (hx : x ≠ 0) :
    (fun y => -G y / y) =ᶠ[𝓝 x] mH G a := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  have hy' : y ≠ 0 := hy
  simp [mH, hy']

theorem mW_continuousAt (hρ : 0 < ρ) (hG : ContinuousOn G (Ioo (-ρ) ρ)) (hG0 : G 0 = 0)
    (hGd : HasDerivAt G (-a) 0) {x : ℝ} (hx : x ∈ Ioo (-ρ) ρ) : ContinuousAt (mW G a) x := by
  by_cases hx0 : x = 0
  · subst hx0; exact mW_continuousAt_zero hρ hG hG0 hGd
  · apply ContinuousAt.congr _ (mW_eventuallyEq hx0)
    exact (((potV_hasDerivAt hG hx).continuousAt).const_mul 2).div
      ((continuous_pow 2).continuousAt) (pow_ne_zero 2 hx0)

theorem mH_continuousAt (hG : ContinuousOn G (Ioo (-ρ) ρ)) (hG0 : G 0 = 0)
    (hGd : HasDerivAt G (-a) 0) {x : ℝ} (hx : x ∈ Ioo (-ρ) ρ) : ContinuousAt (mH G a) x := by
  by_cases hx0 : x = 0
  · subst hx0; exact mH_continuousAt_zero hG0 hGd
  · apply ContinuousAt.congr _ (mH_eventuallyEq hx0)
    exact ((hG.continuousAt (isOpen_Ioo.mem_nhds hx)).neg).div continuousAt_id hx0

/-- The derivative of the Morse coordinate. -/
theorem mσ_hasDerivAt (hρ : 0 < ρ) (hG : ContinuousOn G (Ioo (-ρ) ρ)) (hG0 : G 0 = 0)
    (hGd : HasDerivAt G (-a) 0) {x : ℝ} (hx : x ∈ Ioo (-ρ) ρ)
    (hWx : 0 < mW G a x) : HasDerivAt (mσ G a) (mH G a x / Real.sqrt (mW G a x)) x := by
  by_cases hx0 : x = 0
  · subst hx0
    have hW0 : mW G a 0 = a := by simp [mW]
    have hH0 : mH G a 0 = a := by simp [mH]
    rw [hW0, hH0, Real.div_sqrt, hasDerivAt_iff_tendsto_slope]
    have hc := ((Real.continuous_sqrt.continuousAt).comp
      (mW_continuousAt_zero hρ hG hG0 hGd)).tendsto
    simp only [Function.comp_def, hW0] at hc
    apply (hc.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    rw [slope_def_field]
    simp [mσ, mW, hy']
  · have hV := potV_hasDerivAt hG hx
    set D := (2 * -G x * x ^ 2 - 2 * potV G x * (↑2 * x ^ (2 - 1))) / (x ^ 2) ^ 2 with hD
    have hq : HasDerivAt (fun y => 2 * potV G y / y ^ 2) D x :=
      (hV.const_mul 2).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx0)
    have hWeq : mW G a x = 2 * potV G x / x ^ 2 := by simp [mW, hx0]
    have hHeq : mH G a x = -G x / x := by simp [mH, hx0]
    have hqx : (2 * potV G x / x ^ 2) ≠ 0 := by rw [← hWeq]; exact hWx.ne'
    have hs := hq.sqrt hqx
    have hm : HasDerivAt (fun y => y * Real.sqrt (2 * potV G y / y ^ 2))
        (1 * Real.sqrt (2 * potV G x / x ^ 2) + x * (D / (2 * Real.sqrt (2 * potV G x / x ^ 2))))
        x := (hasDerivAt_id' x).mul hs
    have hev : (fun y => y * Real.sqrt (2 * potV G y / y ^ 2)) =ᶠ[𝓝 x] mσ G a := by
      filter_upwards [mW_eventuallyEq (a := a) (G := G) hx0] with y hy
      simp only [mσ, ← hy]
    have hm' := hm.congr_of_eventuallyEq hev.symm
    convert hm' using 1
    rw [← hWeq, hHeq]
    set r := Real.sqrt (mW G a x) with hr
    have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hWx).ne'
    have hr2 : r ^ 2 = 2 * potV G x / x ^ 2 := by rw [hr, Real.sq_sqrt hWx.le, hWeq]
    have e1 : (1 : ℝ) * r + x * (D / (2 * r)) = (r ^ 2 + x * D / 2) / r := by
      field_simp
    rw [e1, hr2, hD]
    congr 1
    field_simp
    ring

theorem G_mul_mP (hG0 : G 0 = 0) {x : ℝ} (hH : 0 < mH G a x) :
    G x * mP G a x = -mσ G a x := by
  by_cases hx0 : x = 0
  · subst hx0; simp [mσ, hG0]
  · have hHeq : mH G a x = -G x / x := by simp [mH, hx0]
    have hGx : G x ≠ 0 := by intro h; rw [hHeq, h] at hH; simp at hH
    simp only [mP, mσ, hHeq]
    field_simp

theorem mP_zero : mP G a 0 = Real.sqrt a / a := by simp [mP, mW, mH]

theorem mP_continuousAt (hρ : 0 < ρ) (hG : ContinuousOn G (Ioo (-ρ) ρ)) (hG0 : G 0 = 0)
    (hGd : HasDerivAt G (-a) 0) {x : ℝ} (hx : x ∈ Ioo (-ρ) ρ) (hH : 0 < mH G a x) :
    ContinuousAt (mP G a) x :=
  ((Real.continuous_sqrt.continuousAt).comp (mW_continuousAt hρ hG hG0 hGd hx)).div
    (mH_continuousAt hG hG0 hGd hx) hH.ne'

/-- **The Morse chart.** Near a nondegenerate minimum of the potential there is a `C¹` chart
`X` with `X 0 = 0`, `X' = ψ > 0` and `G (X s) ψ s = -s`, given explicitly by `σ (X s) = s` and
`ψ = P ∘ X`. -/
theorem morse_chart (hρ : 0 < ρ) (hG : ContinuousOn G (Ioo (-ρ) ρ)) (hG0 : G 0 = 0)
    (hGd : HasDerivAt G (-a) 0) (ha : 0 < a) :
    ∃ δ > 0, ∃ X ψ : ℝ → ℝ, Continuous X ∧ Continuous ψ ∧ (∀ s, 0 < ψ s) ∧ X 0 = 0 ∧
      ∀ s, |s| < δ → HasDerivAt X (ψ s) s ∧ X s ∈ Ioo (-ρ) ρ ∧ G (X s) * ψ s = -s ∧
        mσ G a (X s) = s ∧ ψ s = mP G a (X s) := by
  have hW0 : mW G a 0 = a := by simp [mW]
  have hH0 : mH G a 0 = a := by simp [mH]
  have e1 : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Ioo (-ρ) ρ := isOpen_Ioo.mem_nhds ⟨by linarith, hρ⟩
  have e2 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < mW G a x :=
    (mW_continuousAt_zero hρ hG hG0 hGd).tendsto.eventually_const_lt (by rw [hW0]; exact ha)
  have e3 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < mH G a x :=
    (mH_continuousAt_zero hG0 hGd).tendsto.eventually_const_lt (by rw [hH0]; exact ha)
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  have hgood : ∀ x, |x| < ρ₁ → x ∈ Ioo (-ρ) ρ ∧ 0 < mW G a x ∧ 0 < mH G a x := fun x hx =>
    hball (by rwa [Real.dist_eq, sub_zero])
  set ρ₂ := ρ₁ / 2 with hρ₂
  have hρ₂p : 0 < ρ₂ := by positivity
  have hIcc : ∀ x ∈ Icc (-ρ₂) ρ₂, |x| < ρ₁ := fun x hx => by
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hσd : ∀ x, |x| < ρ₁ → HasDerivAt (mσ G a) (mH G a x / Real.sqrt (mW G a x)) x :=
    fun x hx => mσ_hasDerivAt hρ hG hG0 hGd (hgood x hx).1 (hgood x hx).2.1
  have hσ'pos : ∀ x, |x| < ρ₁ → 0 < mH G a x / Real.sqrt (mW G a x) := fun x hx =>
    div_pos (hgood x hx).2.2 (Real.sqrt_pos.2 (hgood x hx).2.1)
  have hσcont : ContinuousOn (mσ G a) (Icc (-ρ₂) ρ₂) :=
    HasDerivAt.continuousOn (f' := fun x => mH G a x / Real.sqrt (mW G a x))
      (fun x hx => hσd x (hIcc x hx))
  have hσmono : StrictMonoOn (mσ G a) (Icc (-ρ₂) ρ₂) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hσcont
    intro x hx
    rw [interior_Icc] at hx
    rw [(hσd x (hIcc x (Ioo_subset_Icc_self hx))).deriv]
    exact hσ'pos _ (hIcc x (Ioo_subset_Icc_self hx))
  -- extend `σ` to a strictly increasing surjection of `ℝ`
  set c : ℝ → ℝ := fun x => max (-ρ₂) (min x ρ₂) with hc
  have hcmem : ∀ x, c x ∈ Icc (-ρ₂) ρ₂ := fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcid : ∀ x ∈ Icc (-ρ₂) ρ₂, c x = x := fun x hx => by
    simp only [hc]; rw [min_eq_left hx.2, max_eq_right hx.1]
  set σt : ℝ → ℝ := fun x => mσ G a (c x) + max (x - ρ₂) 0 + min (x + ρ₂) 0 with hσt
  have hσt_eq : ∀ x ∈ Icc (-ρ₂) ρ₂, σt x = mσ G a x := fun x hx => by
    simp only [hσt, hcid x hx]
    rw [max_eq_right (by linarith [hx.2]), min_eq_right (by linarith [hx.1])]
    ring
  have hcc : Continuous c := by fun_prop
  have hσtc : Continuous σt := by
    have h1 : Continuous fun x => mσ G a (c x) := hσcont.comp_continuous hcc hcmem
    have h2 : Continuous fun x : ℝ => max (x - ρ₂) 0 := by fun_prop
    have h3 : Continuous fun x : ℝ => min (x + ρ₂) 0 := by fun_prop
    exact (h1.add h2).add h3
  have hσtmono : StrictMono σt := by
    intro x y hxy
    have hcxy : c x ≤ c y := max_le_max le_rfl (min_le_min_right _ hxy.le)
    have h1 : max (x - ρ₂) 0 ≤ max (y - ρ₂) 0 := max_le_max (by linarith) le_rfl
    have h2 : min (x + ρ₂) 0 ≤ min (y + ρ₂) 0 := min_le_min_right _ (by linarith)
    rcases hcxy.lt_or_eq with hlt | heq
    · have := hσmono (hcmem x) (hcmem y) hlt
      simp only [hσt]; linarith
    · have key : max (x - ρ₂) 0 + min (x + ρ₂) 0 < max (y - ρ₂) 0 + min (y + ρ₂) 0 := by
        have heq' := heq
        simp only [hc] at heq'
        simp only [max_def, min_def] at heq' ⊢
        split_ifs at heq' ⊢ <;> linarith
      simp only [hσt]; rw [heq]; linarith
  have hσtsurj : Function.Surjective σt := by
    intro y
    set M := ρ₂ + |y| + |mσ G a ρ₂| + |mσ G a (-ρ₂)| with hM
    have hMρ : ρ₂ ≤ M := by
      have := abs_nonneg y; have := abs_nonneg (mσ G a ρ₂); have := abs_nonneg (mσ G a (-ρ₂))
      linarith
    have hcM : c M = ρ₂ := by simp only [hc]; rw [min_eq_right hMρ, max_eq_right (by linarith)]
    have hcM' : c (-M) = -ρ₂ := by
      simp only [hc]; rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    have hup : y ≤ σt M := by
      simp only [hσt, hcM]
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      have := le_abs_self y; have := neg_abs_le (mσ G a ρ₂); have := abs_nonneg (mσ G a (-ρ₂))
      linarith
    have hlo : σt (-M) ≤ y := by
      simp only [hσt, hcM']
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      have := neg_abs_le y; have := le_abs_self (mσ G a (-ρ₂)); have := abs_nonneg (mσ G a ρ₂)
      linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hσtc.continuousOn
      (show y ∈ Icc (σt (-M)) (σt M) from ⟨hlo, hup⟩)
    exact ⟨x, hx⟩
  obtain ⟨X, hXc, hXmono, hσX, hXσ⟩ := exists_inverse hσtmono hσtsurj
  have hmem0 : (0 : ℝ) ∈ Icc (-ρ₂) ρ₂ := ⟨by linarith, by linarith⟩
  have hmemp : ρ₂ ∈ Icc (-ρ₂) ρ₂ := ⟨by linarith, le_rfl⟩
  have hmemn : -ρ₂ ∈ Icc (-ρ₂) ρ₂ := ⟨le_rfl, by linarith⟩
  have hσ0 : mσ G a 0 = 0 := by simp [mσ]
  have hX0 : X 0 = 0 := by
    have := hXσ 0
    rwa [hσt_eq 0 hmem0, hσ0] at this
  have hσp : 0 < mσ G a ρ₂ := by
    have := hσmono hmem0 hmemp hρ₂p
    rwa [hσ0] at this
  have hσn : mσ G a (-ρ₂) < 0 := by
    have := hσmono hmemn hmem0 (by linarith)
    rwa [hσ0] at this
  set δ₀ := min (mσ G a ρ₂) (-mσ G a (-ρ₂)) with hδ₀
  have hδ₀p : 0 < δ₀ := lt_min hσp (neg_pos.2 hσn)
  have hXin : ∀ s, |s| < δ₀ → X s ∈ Ioo (-ρ₂) ρ₂ := by
    intro s hs
    have hs' := abs_lt.1 hs
    have h1 : mσ G a (-ρ₂) < s := by
      have := min_le_right (mσ G a ρ₂) (-mσ G a (-ρ₂)); linarith
    have h2 : s < mσ G a ρ₂ := by
      have := min_le_left (mσ G a ρ₂) (-mσ G a (-ρ₂)); linarith
    constructor
    · have := hXmono (show σt (-ρ₂) < s by rw [hσt_eq _ hmemn]; exact h1)
      rwa [hXσ] at this
    · have := hXmono (show s < σt ρ₂ by rw [hσt_eq _ hmemp]; exact h2)
      rwa [hXσ] at this
  have hXd : ∀ s, |s| < δ₀ → HasDerivAt X (mP G a (X s)) s := by
    intro s hs
    have hxs := hXin s hs
    have hxa : |X s| < ρ₁ := hIcc _ (Ioo_subset_Icc_self hxs)
    have hev : σt =ᶠ[𝓝 (X s)] mσ G a := by
      filter_upwards [isOpen_Ioo.mem_nhds hxs] with y hy
      exact hσt_eq y (Ioo_subset_Icc_self hy)
    have hσtd := (hσd (X s) hxa).congr_of_eventuallyEq hev
    have := hσtd.of_local_left_inverse hXc.continuousAt (hσ'pos _ hxa).ne'
      (Eventually.of_forall hσX)
    rwa [inv_div] at this
  set δ₁ := δ₀ / 2 with hδ₁
  have hδ₁p : 0 < δ₁ := by positivity
  set ψ : ℝ → ℝ := fun s => mP G a (X (max (-δ₁) (min s δ₁))) with hψ
  have hcl : ∀ s, |max (-δ₁) (min s δ₁)| < δ₀ := fun s => by
    rw [abs_lt]; constructor
    · have := le_max_left (-δ₁) (min s δ₁); linarith
    · have := max_le (by linarith : -δ₁ ≤ δ₁) (min_le_right s δ₁); linarith
  have hclid : ∀ s, |s| < δ₁ → max (-δ₁) (min s δ₁) = s := fun s hs => by
    have := abs_lt.1 hs
    rw [min_eq_left this.2.le, max_eq_right this.1.le]
  have hPc : ContinuousOn (mP G a) (Ioo (-ρ₂) ρ₂) := fun x hx =>
    (mP_continuousAt hρ hG hG0 hGd (hgood x (hIcc x (Ioo_subset_Icc_self hx))).1
      (hgood x (hIcc x (Ioo_subset_Icc_self hx))).2.2).continuousWithinAt
  have hψc : Continuous ψ := by
    have : Continuous fun s => X (max (-δ₁) (min s δ₁)) := hXc.comp (by fun_prop)
    exact hPc.comp_continuous this (fun s => hXin _ (hcl s))
  have hψp : ∀ s, 0 < ψ s := by
    intro s
    have hx := hIcc _ (Ioo_subset_Icc_self (hXin _ (hcl s)))
    exact div_pos (Real.sqrt_pos.2 (hgood _ hx).2.1) (hgood _ hx).2.2
  refine ⟨δ₁, hδ₁p, X, ψ, hXc, hψc, hψp, hX0, fun s hs => ?_⟩
  have hs0 : |s| < δ₀ := by linarith
  have hψs : ψ s = mP G a (X s) := by simp only [hψ, hclid s hs]
  have hxs := hXin s hs0
  have hxa : |X s| < ρ₁ := hIcc _ (Ioo_subset_Icc_self hxs)
  have hσXs : mσ G a (X s) = s := by rw [← hσt_eq _ (Ioo_subset_Icc_self hxs), hσX]
  refine ⟨by rw [hψs]; exact hXd s hs0, (hgood _ hxa).1, ?_, hσXs, hψs⟩
  rw [hψs, G_mul_mP hG0 (hgood _ hxa).2.2, hσXs]

end Physics.Bertrand
