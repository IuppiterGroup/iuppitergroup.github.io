-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import Physics.Bertrand.Morse

/-!
# Bertrand's theorem, part 3: closed orbits near a circle force isochrony

luppiter Group LLC, prepared with Claude.

For `u'' = g u` with a stable equilibrium `u₀` (`g u₀ = 0`, `g' u₀ = -a < 0`), the Morse chart
gives, for each small amplitude `ε`, a bounded orbit with period
`Θ ε = ∫₀^{2π} ψ (ε sin t) dt`, which is continuous in `ε` with `Θ 0 = 2π / √a`. If every bounded
orbit closes after a whole number of turns, each `Θ ε` is a rational multiple of `2π`, so `Θ` is
constant (`isochrony`) and `1 / √a` is rational.
-/

open Set Filter Topology

namespace Physics.Bertrand

theorem isochrony {g : ℝ → ℝ} {u₀ ρ a : ℝ} (hρ : 0 < ρ) (hρu : ρ ≤ u₀)
    (hg : ContinuousOn g (Ioo (u₀ - ρ) (u₀ + ρ))) (hg0 : g u₀ = 0)
    (hgd : HasDerivAt g (-a) u₀) (ha : 0 < a)
    (hcl : ∀ u u' : ℝ → ℝ, (∀ θ, 0 < u θ) →
      (∀ θ, HasDerivAt u (u' θ) θ ∧ HasDerivAt u' (g (u θ)) θ) →
      (∃ c > 0, ∀ θ, c ≤ u θ ∧ u θ ≤ 1 / c) →
      ∃ m : ℕ, 0 < m ∧ ∀ θ, u (θ + 2 * Real.pi * m) = u θ) :
    ∃ δ > 0, ∃ X ψ : ℝ → ℝ, Continuous X ∧ Continuous ψ ∧ X 0 = 0 ∧
      (∀ s, |s| < δ → mσ (fun x => g (u₀ + x)) a (X s) = s ∧
        ψ s = mP (fun x => g (u₀ + x)) a (X s)) ∧
      (∀ ε, 0 ≤ ε → ε < δ →
        ∫ t in (0 : ℝ)..2 * Real.pi, ψ (ε * Real.sin t) = 2 * Real.pi * (Real.sqrt a / a)) ∧
      ∃ q : ℚ, Real.sqrt a / a = q := by
  set G : ℝ → ℝ := fun x => g (u₀ + x) with hGdef
  have hG : ContinuousOn G (Ioo (-ρ) ρ) := by
    refine hg.comp (continuous_const.add continuous_id).continuousOn ?_
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hG0 : G 0 = 0 := by simp [hGdef, hg0]
  have hGd : HasDerivAt G (-a) 0 := by
    have := HasDerivAt.comp_const_add u₀ 0 (by rw [add_zero]; exact hgd)
    exact this
  obtain ⟨δ, hδ, X, ψ, hXc, hψc, hψp, hX0, hX⟩ := morse_chart hρ hG hG0 hGd ha
  have hψ0 : ψ 0 = Real.sqrt a / a := by
    rw [(hX 0 (by simpa using hδ)).2.2.2.2, hX0, mP_zero]
  set Θ : ℝ → ℝ := fun ε => ∫ t in (0 : ℝ)..2 * Real.pi, ψ (ε * Real.sin t) with hΘ
  have hΘc : Continuous Θ := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hψc.comp (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
  have hΘ0 : Θ 0 = 2 * Real.pi * (Real.sqrt a / a) := by
    simp only [hΘ, zero_mul, hψ0, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  -- each small amplitude gives a rational period
  have hrat : ∀ ε, 0 < ε → ε < δ → ∃ q : ℚ, Θ ε = q * (2 * Real.pi) := by
    intro ε hε0 hεδ
    have hY : ∀ s, |s| < δ → HasDerivAt (fun s => u₀ + X s) (ψ s) s := fun s hs =>
      (hX s hs).1.const_add u₀
    have hYpos : ∀ s, |s| < δ → 0 < u₀ + X s := fun s hs => by
      have := (hX s hs).2.1.1; linarith
    have hgY : ∀ s, |s| < δ → g (u₀ + X s) * ψ s = -s := fun s hs => (hX s hs).2.2.1
    obtain ⟨u, u', hupos, hud, hub, huc⟩ := orbit_of_morse hψc hψp hY hYpos hgY hε0 hεδ
    obtain ⟨m, hm, hper⟩ := hcl u u' hupos hud hub
    obtain ⟨n, hn⟩ := huc m hper
    have hn0 : (n : ℝ) ≠ 0 := by
      intro h; rw [h, zero_mul] at hn
      have : (0 : ℝ) < 2 * Real.pi * m := by positivity
      linarith
    refine ⟨(m : ℚ) / n, ?_⟩
    push_cast
    simp only [hΘ]
    field_simp
    linarith
  have hiso : ∀ ε, 0 ≤ ε → ε < δ → Θ ε = Θ 0 := by
    intro ε hε0 hεδ
    rcases hε0.eq_or_lt with h | h
    · rw [← h]
    · exact eq_of_rat_values hε0 hπ hΘc.continuousOn
        (fun x hx => hrat x hx.1 (lt_of_le_of_lt hx.2 hεδ))
  refine ⟨δ, hδ, X, ψ, hXc, hψc, hX0, fun s hs => ⟨(hX s hs).2.2.2.1, (hX s hs).2.2.2.2⟩,
    fun ε h0 h1 => by rw [← hΘ0]; exact hiso ε h0 h1, ?_⟩
  obtain ⟨q, hq⟩ := hrat (δ / 2) (by positivity) (by linarith)
  refine ⟨q, ?_⟩
  have := hiso (δ / 2) (by positivity) (by linarith)
  rw [hq, hΘ0] at this
  have := mul_left_cancel₀ hπ.ne' (this.symm.trans (mul_comm _ _))
  linarith

end Physics.Bertrand
