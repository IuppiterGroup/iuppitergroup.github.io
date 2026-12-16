-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.PSeries
import PrimeNumberTheoremAnd.StrongPNT
import PrimeNumberTheoremAnd.PerronFormula

/-!
# The Cesàro-weighted explicit bound for primitive Dirichlet characters under GRH (milestone 3)

Main result: `cesaro_bound_GRH`.  For a primitive `χ` mod `q` satisfying `GRHFor χ` and `x ≥ 3`,
`‖∑_{n ≤ x} Λ(n) χ(n) (1 - n/x) - [χ = 1] x/2‖ ≤ C √x log x log (q + 2)`, with `C` absolute.

Route (no sums over zeros).
1. Perron (`Explicit.perron`): the sum equals `(1/2πi) ∫_{(2)} x^s/(s(s+1)) · (-L'/L)(s, χ) ds`;
   the Dirichlet series of `-L'/L` is integrated termwise (`integral_tsum_of_summable_integral_norm`)
   against PNT+'s `formulaGtOne` / `formulaLtOne`; the boundary case `n = x` is
   `Explicit.vi_f_one` (dominated convergence plus `contourPull`).
2. Shift (`Explicit.shift`, via PNT+'s `tendsto_truncated_vertical_shift_with_simple_pole`) to
   `Re s = σ₁ = 1/2 + 1/log x` through the pole at `s = 1` (`Explicit.pole`: residue `x/2` iff
   `χ = 1`, written with `E χ` from milestone 2).
3. On `1/2 + δ ≤ Re s ≤ 2`, `|s - 1| ≥ 1/4` (`Explicit.F_bound`):
   `|L'/L(s)| ≤ C δ⁻¹ log (q(|t|+2))`, from `logDeriv_approx`, `zero_count_window`, and GRH (every
   zero `u ≠ 1` of `E χ` has `Re u ≤ 1/2`, so `|s - u| ≥ δ`).  Hence the integrand is
   `≤ C δ⁻¹ x^{Re s} log(q+2) (1+t²)^{-3/4}` (`Explicit.Φ_bound`), which gives integrability, the
   vanishing of the horizontal segments, and the final bound with `x^{σ₁} = e√x`, `δ⁻¹ = log x`.
4. `x < e⁴` is handled by the trivial bound (`Explicit.small_x`).

Statement changes relative to the brief: `GRHFor` takes `[NeZero q]` (needed by
`DirichletCharacter.LFunction`), and `cesaro_bound_GRH` is stated under `open Classical` (the
`if χ = 1` needs a `Decidable` instance, and `DirichletCharacter` has none).

Build note: compile from the PNT+ repo root (Lean v4.36.0) with
`lake env lean <this dir>/Explicit.lean`.  Milestones 1 and 2 (`LGrowth.lean`, `ZeroCount.lean`)
are not modules of that package, so their content is copied verbatim below (namespaces `LGrowth`,
`ZeroCount`).
-/

/-! ## Verbatim copy of `ZeroCount.lean` (milestones 1 and 2) -/

open Complex DirichletCharacter

noncomputable section

namespace LGrowth

open MeasureTheory Filter Set HurwitzZeta
open scoped Real ComplexConjugate

/-! ### Mellin transforms are bounded on vertical strips of absolute convergence -/

theorem mellin_bdd {f : ℝ → ℂ} {a b : ℝ} (ha : MellinConvergent f (a : ℂ))
    (hb : MellinConvergent f (b : ℂ)) :
    ∃ M : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖mellin f s‖ ≤ M := by
  have ha' : Integrable (fun t : ℝ => (t : ℂ) ^ ((a : ℂ) - 1) • f t) (volume.restrict (Ioi 0)) :=
    ha
  have hb' : Integrable (fun t : ℝ => (t : ℂ) ^ ((b : ℂ) - 1) • f t) (volume.restrict (Ioi 0)) :=
    hb
  refine ⟨∫ t in Ioi (0 : ℝ), (‖(t : ℂ) ^ ((a : ℂ) - 1) • f t‖ + ‖(t : ℂ) ^ ((b : ℂ) - 1) • f t‖),
    fun s h1 h2 => ?_⟩
  unfold mellin
  refine norm_integral_le_of_norm_le (ha'.norm.add hb'.norm) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) => ?_)
  simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
    Complex.ofReal_re, Complex.one_re]
  have h0 : 0 ≤ ‖f t‖ := norm_nonneg _
  have ha0 : 0 ≤ t ^ (a - 1) := Real.rpow_nonneg ht.le _
  have hb0 : 0 ≤ t ^ (b - 1) := Real.rpow_nonneg ht.le _
  rcases le_total t 1 with h | h
  · have : t ^ (s.re - 1) ≤ t ^ (a - 1) := Real.rpow_le_rpow_of_exponent_ge ht h (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right this h0, mul_nonneg hb0 h0]
  · have : t ^ (s.re - 1) ≤ t ^ (b - 1) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right this h0, mul_nonneg ha0 h0]

/-- The entire part `Λ₀` of any FE-pair is bounded on every closed vertical strip. -/
theorem weakFEPair_Λ₀_bdd (P : WeakFEPair ℂ) (a b : ℝ) :
    ∃ M : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ₀ s‖ ≤ M := by
  have hP := P.isStrongFEPair_toStrongFEPair
  have hconv : ∀ r : ℝ, MellinConvergent P.f_modif (r : ℂ) := fun r =>
    mellinConvergent_of_isBigO_rpow (a := r + 1) (b := r - 1) P.hf_modif_int
      (hP.hf_top (-(r + 1))) (by simp) (hP.hf_zero (-(r - 1))) (by simp)
  exact mellin_bdd (hconv a) (hconv b)

theorem hurwitzEven₀_bdd (a : UnitAddCircle) :
    ∃ M : ℝ, ∀ s : ℂ, -3/2 ≤ s.re → s.re ≤ 2 → ‖completedHurwitzZetaEven₀ a s‖ ≤ M := by
  obtain ⟨M, hM⟩ := weakFEPair_Λ₀_bdd (hurwitzEvenFEPair a) (-3/4) 1
  refine ⟨M / 2, fun s h1 h2 => ?_⟩
  have h := hM (s / 2) (by simp; linarith) (by simp; linarith)
  rw [completedHurwitzZetaEven₀, norm_div]
  have h2' : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2']
  linarith

theorem hurwitzOdd_bdd (a : UnitAddCircle) :
    ∃ M : ℝ, ∀ s : ℂ, -3/2 ≤ s.re → s.re ≤ 2 → ‖completedHurwitzZetaOdd a s‖ ≤ M := by
  obtain ⟨M, hM⟩ := weakFEPair_Λ₀_bdd (hurwitzOddFEPair a) (-1/4) (3/2)
  refine ⟨M / 2, fun s h1 h2 => ?_⟩
  have h := hM ((s + 1) / 2) (by simp; linarith) (by simp; linarith)
  have hΛ : (hurwitzOddFEPair a).Λ ((s + 1) / 2) = (hurwitzOddFEPair a).Λ₀ ((s + 1) / 2) := by
    simp only [WeakFEPair.Λ, hurwitzOddFEPair_f₀, hurwitzOddFEPair_g₀, smul_zero, sub_zero]
  rw [completedHurwitzZetaOdd, hΛ, norm_div]
  have h2' : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2']
  linarith

theorem one_le_natCast (N : ℕ) [NeZero N] : (1 : ℝ) ≤ N := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)

theorem norm_natCast_cpow_neg_le (N : ℕ) [NeZero N] {s : ℂ} (hs : -2 ≤ s.re) :
    ‖(N : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ 2 := by
  rw [Complex.norm_natCast_cpow_of_pos (NeZero.pos N), ← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_natCast N) (by simp; linarith)

theorem completedLFunction₀_bdd {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) :
    ∃ M : ℝ, ∀ s : ℂ, -3/2 ≤ s.re → s.re ≤ 2 → ‖ZMod.completedLFunction₀ Φ s‖ ≤ M := by
  choose Me hMe using hurwitzEven₀_bdd
  choose Mo hMo using hurwitzOdd_bdd
  refine ⟨(N : ℝ) ^ 2 * ∑ j : ZMod N, ‖Φ j‖ * Me (ZMod.toAddCircle j) +
    (N : ℝ) ^ 2 * ∑ j : ZMod N, ‖Φ j‖ * Mo (ZMod.toAddCircle j), fun s h1 h2 => ?_⟩
  have hpow := norm_natCast_cpow_neg_le N (s := s) (by linarith)
  rw [ZMod.completedLFunction₀]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine mul_le_mul hpow ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      (norm_nonneg _) (by positivity)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hMe _ s h1 h2) (norm_nonneg _)
  · rw [norm_mul]
    refine mul_le_mul hpow ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      (norm_nonneg _) (by positivity)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hMo _ s h1 h2) (norm_nonneg _)

/-- A priori bound for the completed L-function, away from its possible poles at `0, 1`. -/
theorem completedLFunction_bdd {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∃ M : ℝ, ∀ s : ℂ, -3/2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖completedLFunction χ s‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := completedLFunction₀_bdd (⇑χ)
  refine ⟨M₀ + (N : ℝ) ^ 2 * ‖χ 0‖ + (N : ℝ) ^ 2 * ‖∑ j, χ j‖, fun s h1 h2 h3 => ?_⟩
  have hs0 : 1 ≤ ‖s‖ := h3.trans (Complex.abs_im_le_norm s)
  have hs1 : 1 ≤ ‖1 - s‖ := by
    have := Complex.abs_im_le_norm (1 - s)
    simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at this
    linarith
  have hpow := norm_natCast_cpow_neg_le N (s := s) (by linarith)
  rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_eq]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hM₀ s h1 h2)
    ?_)) ?_)
  · rw [norm_div, norm_mul]
    calc ‖(N : ℂ) ^ (-s)‖ * ‖χ 0‖ / ‖s‖ ≤ ‖(N : ℂ) ^ (-s)‖ * ‖χ 0‖ :=
          div_le_self (by positivity) hs0
      _ ≤ (N : ℝ) ^ 2 * ‖χ 0‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  · rw [norm_div, norm_mul]
    calc ‖(N : ℂ) ^ (-s)‖ * ‖∑ j, χ j‖ / ‖1 - s‖ ≤ ‖(N : ℂ) ^ (-s)‖ * ‖∑ j, χ j‖ :=
          div_le_self (by positivity) hs1
      _ ≤ (N : ℝ) ^ 2 * ‖∑ j, χ j‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

/-! ### Gamma function estimates -/

/-- `‖Γ(z)‖ ≤ Γ(Re z)` on the right half-plane (Euler integral). -/
theorem norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  unfold Complex.GammaIntegral
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [Set.mem_Ioi] at hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [Complex.sub_re, Complex.one_re]

/-- `Γ(x) ≤ Γ(a) + Γ(b)` for `0 < a ≤ x ≤ b`. -/
theorem Real_Gamma_le {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    Real.Gamma x ≤ Real.Gamma a + Real.Gamma b := by
  have hx0 : 0 < x := lt_of_lt_of_le ha hax
  have hb0 : 0 < b := lt_of_lt_of_le hx0 hxb
  rw [Real.Gamma_eq_integral hx0, Real.Gamma_eq_integral ha, Real.Gamma_eq_integral hb0,
    ← integral_add (Real.GammaIntegral_convergent ha) (Real.GammaIntegral_convergent hb0)]
  refine setIntegral_mono_on (Real.GammaIntegral_convergent hx0)
    ((Real.GammaIntegral_convergent ha).add (Real.GammaIntegral_convergent hb0))
    measurableSet_Ioi fun t ht => ?_
  rw [Set.mem_Ioi] at ht
  have he : (0 : ℝ) ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hpa : 0 ≤ t ^ (a - 1) := Real.rpow_nonneg ht.le _
  have hpb : 0 ≤ t ^ (b - 1) := Real.rpow_nonneg ht.le _
  rcases le_total t 1 with htle | htge
  · have hpow : t ^ (x - 1) ≤ t ^ (a - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht htle (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hpow he, mul_nonneg he hpb]
  · have hpow : t ^ (x - 1) ≤ t ^ (b - 1) :=
      Real.rpow_le_rpow_of_exponent_le htge (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hpow he, mul_nonneg he hpa]

theorem norm_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-z * Complex.I).re = z.im := by simp [Complex.mul_re]
    rw [hre]; exact le_abs_self _
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (z * Complex.I).re = -z.im := by simp [Complex.mul_re]
    rw [hre]; exact neg_le_abs _
  have h3 : ‖Complex.sin z‖ = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
    simp
  rw [h3]
  have := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  linarith

/-- `1/Γ` grows at most like `exp (π |Im u|)` on a vertical strip, away from the real axis. -/
theorem inv_Gamma_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℂ, -3/4 ≤ u.re → u.re ≤ 3/2 → 1/2 ≤ |u.im| →
    ‖(Complex.Gamma u)⁻¹‖ ≤ K * Real.exp (π * |u.im|) := by
  set G₀ := Real.Gamma (1/2) + Real.Gamma 3 with hG₀
  have hG₀nn : 0 ≤ G₀ := add_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le
    (Real.Gamma_pos_of_pos (by norm_num)).le
  refine ⟨2 * G₀ / π, by positivity, fun u h1 h2 h3 => ?_⟩
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hS : Complex.sin (π * u) ≠ 0 := by
    rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.intCast_re, Complex.intCast_im, mul_zero] at this
    have hu : u.im = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h Real.pi_ne_zero
      · exact h
    rw [hu, abs_zero] at h3
    norm_num at h3
  have h := Complex.Gamma_mul_Gamma_one_sub u
  have hπS : (π : ℂ) / Complex.sin (π * u) ≠ 0 := div_ne_zero hπ hS
  have hΓu : Complex.Gamma u ≠ 0 := left_ne_zero_of_mul (h ▸ hπS)
  rw [eq_div_iff hS] at h
  have hinv : (Complex.Gamma u)⁻¹ = Complex.Gamma (1 - u) * Complex.sin (π * u) / π := by
    rw [eq_div_iff hπ, inv_mul_eq_iff_eq_mul₀ hΓu, ← mul_assoc, h]
  have h1u : (1 : ℂ) - u ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
    rw [this, abs_zero] at h3
    norm_num at h3
  have hrec := Complex.Gamma_add_one (1 - u) h1u
  rw [show (1 : ℂ) - u + 1 = 2 - u by ring] at hrec
  have hnorm1u : 1/2 ≤ ‖(1 : ℂ) - u‖ := by
    have := Complex.abs_im_le_norm (1 - u)
    simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at this
    linarith
  have hΓ2 : ‖Complex.Gamma (2 - u)‖ ≤ G₀ := by
    have hre : (2 - u).re = 2 - u.re := by simp
    refine (norm_Gamma_le_Gamma_re (by rw [hre]; linarith)).trans ?_
    rw [hre]
    exact Real_Gamma_le (by norm_num) (by linarith) (by linarith)
  have hΓ1 : ‖Complex.Gamma (1 - u)‖ ≤ 2 * G₀ := by
    have e : ‖Complex.Gamma (2 - u)‖ = ‖(1 : ℂ) - u‖ * ‖Complex.Gamma (1 - u)‖ := by
      rw [hrec, norm_mul]
    have hn : 0 ≤ ‖Complex.Gamma (1 - u)‖ := norm_nonneg _
    nlinarith
  have hsin : ‖Complex.sin (π * u)‖ ≤ Real.exp (π * |u.im|) := by
    refine (norm_sin_le _).trans (le_of_eq ?_)
    congr 1
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [abs_mul, abs_of_pos Real.pi_pos]
  rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hpi := Real.pi_pos
  rw [div_le_iff₀ hpi]
  have hexp := Real.exp_pos (π * |u.im|)
  calc ‖Complex.Gamma (1 - u)‖ * ‖Complex.sin (π * u)‖ ≤ (2 * G₀) * Real.exp (π * |u.im|) :=
        mul_le_mul hΓ1 hsin (norm_nonneg _) (by positivity)
    _ = 2 * G₀ / π * Real.exp (π * |u.im|) * π := by field_simp

/-- `1/Γℝ` grows at most exponentially on a vertical strip, away from the real axis. -/
theorem inv_Gammaℝ_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, -3/2 ≤ w.re → w.re ≤ 3 → 1 ≤ |w.im| →
    ‖(Gammaℝ w)⁻¹‖ ≤ K * Real.exp (2 * |w.im|) := by
  obtain ⟨K₀, hK₀, hK⟩ := inv_Gamma_bound
  refine ⟨π ^ 2 * K₀, by positivity, fun w h1 h2 h3 => ?_⟩
  have hu := hK (w / 2) (by simp; linarith) (by simp; linarith)
    (by simp [abs_div]; linarith)
  rw [Gammaℝ_def, mul_inv, norm_mul, norm_inv,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hre : (-w / 2).re = -(w.re / 2) := by simp; ring
  rw [hre, Real.rpow_neg Real.pi_pos.le, inv_inv]
  have hpow : π ^ (w.re / 2) ≤ π ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
  have him : |(w / 2).im| = |w.im| / 2 := by simp [abs_div]
  rw [him] at hu
  have hexp : Real.exp (π * (|w.im| / 2)) ≤ Real.exp (2 * |w.im|) := by
    refine Real.exp_le_exp.mpr ?_
    have := abs_nonneg w.im
    nlinarith [Real.pi_lt_four]
  calc π ^ (w.re / 2) * ‖(Complex.Gamma (w / 2))⁻¹‖
      ≤ π ^ 2 * (K₀ * Real.exp (π * (|w.im| / 2))) :=
        mul_le_mul hpow hu (norm_nonneg _) (by positivity)
    _ ≤ π ^ 2 * (K₀ * Real.exp (2 * |w.im|)) := by gcongr
    _ = π ^ 2 * K₀ * Real.exp (2 * |w.im|) := by ring

/-- Two steps of `Γℝ(z + 2) = Γℝ(z) z / (2π)`. -/
theorem Gammaℝ_add_four {v : ℂ} (h0 : v ≠ 0) (h2 : v + 2 ≠ 0) :
    Gammaℝ (v + 4) = Gammaℝ v * (v * (v + 2) / (4 * (π : ℂ) ^ 2)) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show v + 4 = (v + 2) + 2 by ring, Gammaℝ_add_two h2, Gammaℝ_add_two h0]
  field_simp
  ring

/-! ### Dirichlet series bound on `Re s ≥ 2` -/

/-- The constant `∑ 1/n²`. -/
def Zc : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2

theorem Zc_nonneg : 0 ≤ Zc := tsum_nonneg fun _ => by positivity

theorem norm_LFunction_le_Zc {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) {w : ℂ}
    (hw : 2 ≤ w.re) : ‖ψ.LFunction w‖ ≤ Zc := by
  rw [LFunction_eq_LSeries ψ (by linarith), LSeries]
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  have hle : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => ψ n) w n‖ ≤ 1 / (n : ℝ) ^ 2 := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · simp [hn]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hpos : 0 < (n : ℝ) ^ (2 : ℝ) := by positivity
      calc ‖ψ n‖ / (n : ℝ) ^ w.re ≤ 1 / (n : ℝ) ^ w.re :=
            div_le_div_of_nonneg_right (ψ.norm_le_one _) (by positivity)
        _ ≤ 1 / (n : ℝ) ^ (2 : ℝ) :=
            one_div_le_one_div_of_le hpos (Real.rpow_le_rpow_of_exponent_le hn1 hw)
        _ = 1 / (n : ℝ) ^ 2 := by rw [Real.rpow_two]
  have hs' : Summable (fun n => ‖LSeries.term (fun n : ℕ => ψ n) w n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs
  exact (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum hle hs' hs)

/-! ### Parity and the Gamma factor on the line `Re s = -3/2` -/

theorem gammaFactor_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    gammaFactor χ⁻¹ = gammaFactor χ := by
  have h : χ (-1) * χ⁻¹ (-1) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (isUnit_one.neg)]
  have hiff : χ⁻¹.Even ↔ χ.Even := by
    simp only [DirichletCharacter.Even]
    constructor
    · intro h1; rw [h1, mul_one] at h; exact h
    · intro h1; rw [h1, one_mul] at h; exact h
  funext s
  unfold gammaFactor
  by_cases he : χ.Even
  · simp only [he, hiff.mpr he, ↓reduceIte]
  · have hne : ¬ χ⁻¹.Even := fun h' => he (hiff.mp h')
    simp only [he, hne, ↓reduceIte]

theorem norm_le_norm_add_add (z w : ℂ) : ‖z‖ ≤ ‖z + w‖ + ‖w‖ := by
  calc ‖z‖ = ‖(z + w) - w‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖z + w‖ + ‖w‖ := norm_sub_le _ _

/-- On `Re s = -3/2` we have `1 - s + a = conj (s + a + 4)` (`a` the parity), whence the exact
ratio of Gamma factors. -/
theorem gammaFactor_left {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s.re = -3/2) :
    ∃ v : ℂ, (v = s ∨ v = s + 1) ∧
      ‖gammaFactor χ (1 - s)‖ = ‖gammaFactor χ s‖ * (‖v‖ * ‖v + 2‖ / (4 * π ^ 2)) := by
  have h4 : ‖(4 : ℂ) * (π : ℂ) ^ 2‖ = 4 * π ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  have key : ∀ v : ℂ, (v.re = -3/2 ∨ v.re = -1/2) →
      ‖Gammaℝ (conj (v + 4))‖ = ‖Gammaℝ v‖ * (‖v‖ * ‖v + 2‖ / (4 * π ^ 2)) := by
    intro v hv
    have h0 : v ≠ 0 := by
      intro h; rw [h] at hv; norm_num at hv
    have h2 : v + 2 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at this
      rcases hv with hv | hv <;> linarith
    rw [Gammaℝ_conj, Complex.norm_conj, Gammaℝ_add_four h0 h2, norm_mul, norm_div, norm_mul, h4]
  rcases χ.even_or_odd with he | ho
  · refine ⟨s, Or.inl rfl, ?_⟩
    rw [he.gammaFactor_def, he.gammaFactor_def]
    have : 1 - s = conj (s + 4) := Complex.ext (by simp; linarith) (by simp)
    rw [this]
    exact key s (Or.inl hs)
  · refine ⟨s + 1, Or.inr rfl, ?_⟩
    rw [ho.gammaFactor_def, ho.gammaFactor_def]
    have : 1 - s + 1 = conj (s + 1 + 4) := Complex.ext (by simp; linarith) (by simp)
    rw [this]
    exact key (s + 1) (Or.inr (by simp; linarith))

/-! ### The two edges -/

/-- Left edge, via the functional equation. -/
theorem left_edge {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (hs : s.re = -3/2) :
    ‖χ.LFunction s‖ * (4 * π ^ 2) ≤ (N : ℝ) ^ 2 * Zc * ((‖s + 3‖ + 3) * (‖s + 3‖ + 1)) := by
  have hFE := hχ.completedLFunction_one_sub (1 - s)
  rw [show (1 : ℂ) - (1 - s) = s by ring] at hFE
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  have hwre : (1 - s).re = 5/2 := by simp; linarith
  have hw0 : (1 : ℂ) - s ≠ 0 := by
    intro h; rw [h] at hwre; norm_num at hwre
  have hL := LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)
  have hLi := LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl hw0)
  rw [gammaFactor_inv] at hLi
  have hgw : gammaFactor χ (1 - s) ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by rw [hwre]; norm_num)
    · rw [ho.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [eq_div_iff hgw] at hLi
  rw [hL, hFE, ← hLi]
  obtain ⟨v, hv, hratio⟩ := gammaFactor_left χ hs
  have hnpow : ‖(N : ℂ) ^ ((1 - s) - 1 / 2)‖ = (N : ℝ) ^ 2 := by
    rw [Complex.norm_natCast_cpow_of_pos (NeZero.pos N), ← Real.rpow_two]
    congr 1
    simp; linarith
  have hZ := norm_LFunction_le_Zc χ⁻¹ (w := 1 - s) (by rw [hwre]; norm_num)
  rw [norm_div, norm_mul, norm_mul, norm_mul, hnpow, norm_rootNumber hχ, hratio]
  have h3 : ‖(3 : ℂ)‖ = 3 := by simp
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  have hv1 : ‖v‖ ≤ ‖s + 3‖ + 3 := by
    rcases hv with h | h <;> rw [h]
    · have := norm_le_norm_add_add s 3; rw [h3] at this; exact this
    · have := norm_le_norm_add_add (s + 1) 2
      rw [h2, show s + 1 + 2 = s + 3 by ring] at this; linarith
  have hv2 : ‖v + 2‖ ≤ ‖s + 3‖ + 1 := by
    rcases hv with h | h <;> rw [h]
    · have := norm_le_norm_add_add (s + 2) 1
      rw [norm_one, show s + 2 + 1 = s + 3 by ring] at this; exact this
    · rw [show s + 1 + 2 = s + 3 by ring]; linarith [norm_nonneg (s + 3)]
  set X := ‖gammaFactor χ s‖ with hX
  set Y := ‖χ⁻¹.LFunction (1 - s)‖ with hY
  have hX0 : 0 ≤ X := norm_nonneg _
  have hY0 : 0 ≤ Y := norm_nonneg _
  have hπ2 : 0 < 4 * π ^ 2 := by positivity
  set c := ‖v‖ * ‖v + 2‖ / (4 * π ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcancel : Y * (X * c) / X ≤ Y * c := by
    calc Y * (X * c) / X = (Y * c) * (X / X) := by ring
      _ ≤ (Y * c) * 1 := mul_le_mul_of_nonneg_left (div_self_le_one X) (by positivity)
      _ = Y * c := mul_one _
  have hvv : ‖v‖ * ‖v + 2‖ ≤ (‖s + 3‖ + 3) * (‖s + 3‖ + 1) :=
    mul_le_mul hv1 hv2 (norm_nonneg _) (by positivity)
  have hN2 : 0 ≤ (N : ℝ) ^ 2 := by positivity
  calc (N : ℝ) ^ 2 * 1 * (Y * (X * c)) / X * (4 * π ^ 2)
      = (N : ℝ) ^ 2 * (Y * (X * c) / X) * (4 * π ^ 2) := by ring
    _ ≤ (N : ℝ) ^ 2 * (Y * c) * (4 * π ^ 2) := by gcongr
    _ = (N : ℝ) ^ 2 * Y * (‖v‖ * ‖v + 2‖) := by rw [hc]; field_simp
    _ ≤ (N : ℝ) ^ 2 * Zc * ((‖s + 3‖ + 3) * (‖s + 3‖ + 1)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hZ hN2) hvv (by positivity)
      exact mul_nonneg hN2 Zc_nonneg

theorem left_E {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (E : ℂ → ℂ) (hEq : ∀ s, s ≠ 1 → E s = (s - 1) * χ.LFunction s) :
    ∀ s : ℂ, s.re = -3/2 → ‖E s‖ ≤ (N : ℝ) ^ 2 * Zc * ‖s + 3‖ ^ 3 := by
  intro s hs
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at hs; norm_num at hs
  rw [hEq s hs1, norm_mul]
  have hL := left_edge hχ hs
  have hR : 3/2 ≤ ‖s + 3‖ := le_trans (by simp [hs]; norm_num) (Complex.re_le_norm _)
  have h1 : ‖s - 1‖ ≤ ‖s + 3‖ + 4 := by
    have := norm_le_norm_add_add (s - 1) 4
    rw [show s - 1 + 4 = s + 3 by ring, show ‖(4 : ℂ)‖ = 4 by simp] at this
    exact this
  have hπ : 36 ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hNZ : 0 ≤ (N : ℝ) ^ 2 * Zc := mul_nonneg (by positivity) Zc_nonneg
  have hLn := norm_nonneg (χ.LFunction s)
  have hL' : ‖χ.LFunction s‖ * 36 ≤ (N : ℝ) ^ 2 * Zc * ((‖s + 3‖ + 3) * (‖s + 3‖ + 1)) :=
    le_trans (mul_le_mul_of_nonneg_left hπ hLn) hL
  have hx : 0 ≤ ‖s + 3‖ - 3/2 := by linarith
  have hpoly : (‖s + 3‖ + 4) * ((‖s + 3‖ + 3) * (‖s + 3‖ + 1)) ≤ 36 * ‖s + 3‖ ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hx hx) hx, mul_nonneg hx hx]
  nlinarith [mul_le_mul_of_nonneg_right h1 hLn, mul_le_mul_of_nonneg_left hpoly hNZ,
    mul_le_mul_of_nonneg_left hL' (by linarith : (0 : ℝ) ≤ ‖s + 3‖ + 4)]

theorem right_E {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (E : ℂ → ℂ) (hEq : ∀ s, s ≠ 1 → E s = (s - 1) * χ.LFunction s) :
    ∀ s : ℂ, s.re = 2 → ‖E s‖ ≤ (N : ℝ) ^ 2 * Zc * ‖s + 3‖ ^ 3 := by
  intro s hs
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at hs; norm_num at hs
  rw [hEq s hs1, norm_mul]
  have hL := norm_LFunction_le_Zc χ (w := s) (by rw [hs])
  have hR : 5 ≤ ‖s + 3‖ := le_trans (by simp [hs]; norm_num) (Complex.re_le_norm _)
  have h1 : ‖s - 1‖ ≤ 2 * ‖s + 3‖ := by
    have := norm_le_norm_add_add (s - 1) 4
    rw [show s - 1 + 4 = s + 3 by ring, show ‖(4 : ℂ)‖ = 4 by simp] at this
    linarith
  have hN2 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ (one_le_natCast N)
  have hZ := Zc_nonneg
  calc ‖s - 1‖ * ‖χ.LFunction s‖ ≤ (2 * ‖s + 3‖) * Zc :=
        mul_le_mul h1 hL (norm_nonneg _) (by positivity)
    _ ≤ ‖s + 3‖ ^ 3 * Zc := by
        refine mul_le_mul_of_nonneg_right ?_ hZ
        have h2 : (2 : ℝ) ≤ ‖s + 3‖ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ ‖s + 3‖)]
    _ = 1 * Zc * ‖s + 3‖ ^ 3 := by ring
    _ ≤ (N : ℝ) ^ 2 * Zc * ‖s + 3‖ ^ 3 := by gcongr

/-! ### A priori growth in the strip (for each fixed character) -/

theorem apriori {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (E : ℂ → ℂ)
    (hEq : ∀ s, s ≠ 1 → E s = (s - 1) * χ.LFunction s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, -3/2 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖E z / (z + 3) ^ 3‖ ≤ K * Real.exp (3 * |z.im|) := by
  obtain ⟨M, hM⟩ := completedLFunction_bdd χ
  obtain ⟨K₁, hK₁, hK⟩ := inv_Gammaℝ_bound
  refine ⟨3 * max M 0 * K₁, by positivity, fun z h1 h2 h3 => ?_⟩
  have hz1 : z ≠ 1 := by
    intro h; rw [h] at h3; norm_num at h3
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at h3; norm_num at h3
  rw [hEq z hz1, LFunction_eq_completed_div_gammaFactor χ z (Or.inl hz0)]
  have hΛ : ‖completedLFunction χ z‖ ≤ max M 0 := (hM z h1 h2 h3).trans (le_max_left _ _)
  have hg : ‖(gammaFactor χ z)⁻¹‖ ≤ K₁ * Real.exp (2 * |z.im|) := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact hK z (by linarith) (by linarith) h3
    · rw [ho.gammaFactor_def]
      have him : (z + 1).im = z.im := by simp
      have := hK (z + 1) (by simp; linarith) (by simp; linarith) (by rw [him]; exact h3)
      rw [him] at this
      exact this
  have hden : 1 ≤ ‖(z + 3) ^ 3‖ := by
    rw [norm_pow]
    have : 1 ≤ ‖z + 3‖ := le_trans (by simp; linarith) (Complex.re_le_norm (z + 3))
    exact one_le_pow₀ this
  have hz1n : ‖z - 1‖ ≤ 3 * Real.exp |z.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (z - 1)
    have hre : |(z - 1).re| ≤ 5/2 := by
      simp only [Complex.sub_re, Complex.one_re]
      rw [abs_le]; constructor <;> linarith
    have him : (z - 1).im = z.im := by simp
    have he := Real.add_one_le_exp |z.im|
    rw [him] at h
    nlinarith [abs_nonneg z.im]
  have hexp : Real.exp (3 * |z.im|) = Real.exp |z.im| * Real.exp (2 * |z.im|) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖(z - 1) * (completedLFunction χ z / gammaFactor χ z) / (z + 3) ^ 3‖
      ≤ ‖(z - 1) * (completedLFunction χ z / gammaFactor χ z)‖ := by
        rw [norm_div]; exact div_le_self (norm_nonneg _) hden
    _ = ‖z - 1‖ * (‖completedLFunction χ z‖ * ‖(gammaFactor χ z)⁻¹‖) := by
        rw [norm_mul, div_eq_mul_inv, norm_mul]
    _ ≤ (3 * Real.exp |z.im|) * (max M 0 * (K₁ * Real.exp (2 * |z.im|))) := by gcongr
    _ = 3 * max M 0 * K₁ * Real.exp (3 * |z.im|) := by rw [hexp]; ring

/-! ### Phragmén–Lindelöf on the strip `-3/2 ≤ Re s ≤ 2` -/

theorem PL_bound (E : ℂ → ℂ) (hE : Differentiable ℂ E) (M : ℝ)
    (hleft : ∀ s : ℂ, s.re = -3/2 → ‖E s‖ ≤ M * ‖s + 3‖ ^ 3)
    (hright : ∀ s : ℂ, s.re = 2 → ‖E s‖ ≤ M * ‖s + 3‖ ^ 3)
    (K α : ℝ) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hap : ∀ z : ℂ, -3/2 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖E z / (z + 3) ^ 3‖ ≤ K * Real.exp (α * |z.im|)) :
    ∀ s : ℂ, -3/2 ≤ s.re → s.re ≤ 2 → ‖E s‖ ≤ M * ‖s + 3‖ ^ 3 := by
  intro s h1 h2
  have hne : ∀ z : ℂ, -3/2 ≤ z.re → (z + 3) ^ 3 ≠ 0 := by
    intro z hz
    apply pow_ne_zero
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at this
    linarith
  have hpos : ∀ z : ℂ, -3/2 ≤ z.re → 0 < ‖z + 3‖ ^ 3 := by
    intro z hz
    rw [← norm_pow]
    exact norm_pos_iff.mpr (hne z hz)
  have hnorm : ∀ z : ℂ, -3/2 ≤ z.re → ‖E z / (z + 3) ^ 3‖ ≤ M → ‖E z‖ ≤ M * ‖z + 3‖ ^ 3 := by
    intro z hz hGz
    rw [norm_div, norm_pow, div_le_iff₀ (hpos z hz)] at hGz
    exact hGz
  have hGb : ∀ z : ℂ, -3/2 ≤ z.re → ‖E z‖ ≤ M * ‖z + 3‖ ^ 3 → ‖E z / (z + 3) ^ 3‖ ≤ M := by
    intro z hz hEz
    rw [norm_div, norm_pow, div_le_iff₀ (hpos z hz)]
    exact hEz
  apply hnorm s h1
  refine PhragmenLindelof.vertical_strip (a := -3/2) (b := 2)
    (f := fun z => E z / (z + 3) ^ 3) ?_ ?_
    (fun z hz => hGb z (le_of_eq hz.symm) (hleft z hz))
    (fun z hz => hGb z (by rw [hz]; norm_num) (hright z hz)) h1 h2
  · refine DifferentiableOn.diffContOnCl ?_
    have hsub : closure (re ⁻¹' Ioo (-3/2 : ℝ) 2) ⊆ {z : ℂ | -3/2 ≤ z.re} :=
      closure_minimal (fun z hz => le_of_lt hz.1)
        (isClosed_le continuous_const Complex.continuous_re)
    intro z hz
    exact ((hE z).div (by fun_prop) (hne z (hsub hz))).differentiableWithinAt
  · have hπ : (7 : ℝ) / 4 < π := by linarith [Real.pi_gt_three]
    refine ⟨1/2, by rw [lt_div_iff₀ (by norm_num)]; linarith, 2 * α, ?_⟩
    refine Asymptotics.IsBigO.of_bound K ?_
    have hev : ∀ᶠ z in comap (_root_.abs ∘ Complex.im) atTop, 1 ≤ (_root_.abs ∘ Complex.im) z :=
      tendsto_comap.eventually (eventually_ge_atTop 1)
    rw [eventually_inf_principal]
    filter_upwards [hev] with z hz hzS
    have := hap z (le_of_lt hzS.1) (le_of_lt hzS.2) hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK)
    have h1' : 1/2 * |z.im| + 1 ≤ Real.exp (1/2 * |z.im|) := Real.add_one_le_exp _
    nlinarith [mul_le_mul_of_nonneg_left h1' hα]

/-! ### Assembly -/

theorem exists_entire {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s, s ≠ 1 → E s = (s - 1) * χ.LFunction s := by
  by_cases h : χ = 1
  · subst h
    refine ⟨LFunctionTrivChar₁ N, differentiable_LFunctionTrivChar₁ N, fun s hs => ?_⟩
    simp only [LFunctionTrivChar₁, Function.update_of_ne hs]
  · have hd := differentiable_LFunction h
    exact ⟨fun s => (s - 1) * χ.LFunction s, by fun_prop, fun s _ => rfl⟩

theorem bound_E {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (E : ℂ → ℂ) (hE : Differentiable ℂ E) (hEq : ∀ s, s ≠ 1 → E s = (s - 1) * χ.LFunction s) :
    ∀ s : ℂ, -3/2 ≤ s.re → s.re ≤ 2 → ‖E s‖ ≤ (N : ℝ) ^ 2 * Zc * ‖s + 3‖ ^ 3 := by
  obtain ⟨K, hK, hap⟩ := apriori χ E hEq
  exact PL_bound E hE _ (left_E hχ E hEq) (right_E χ E hEq) K 3 hK (by norm_num) hap

end LGrowth

/-! ## Milestone 2: zero counting and the Landau approximation of `E'/E` -/

namespace ZeroCount

open LGrowth Metric Filter Set MeromorphicOn

/-! ### The entire function `E χ` -/

open Classical in
/-- The entire continuation of `(s - 1) * L(s, χ)`: Mathlib's `LFunctionTrivChar₁` for the trivial
character, and `(s - 1) * L(s, χ)` (already entire) for every other character. -/
def E {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ q else fun s => (s - 1) * χ.LFunction s

theorem differentiable_E {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (E χ) := by
  unfold E
  split_ifs with h
  · exact differentiable_LFunctionTrivChar₁ q
  · have hd := differentiable_LFunction h
    fun_prop

theorem E_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∀ s, s ≠ 1 → E χ s = (s - 1) * χ.LFunction s := by
  intro s hs
  unfold E
  split_ifs with h
  · subst h
    simp only [LFunctionTrivChar₁, Function.update_of_ne hs]
  · rfl

/-! ### Numerical facts: `ζ(2) ≤ 7/4`, and `|L(s, χ)| ≥ 2 - ζ(2)` on `Re s ≥ 2` -/

theorem Zc_le : Zc ≤ 7/4 := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have heq : ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / ((i + 3 : ℕ) : ℝ) ^ 2 =
      ∑ i ∈ Finset.Ioc 2 (N + 2), ((i : ℝ) ^ 2)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, show N + 1 + 2 = (N + 2) + 1 by ring,
        Finset.sum_Ioc_succ_top (by omega : 2 ≤ N + 2), ih]
      congr 1
      rw [one_div]
  have htail : ∑' i : ℕ, 1 / ((i + 3 : ℕ) : ℝ) ^ 2 ≤ 1/2 := by
    refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun N => ?_
    rw [heq N]
    have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 2) (n := N + 2) (by norm_num) (by omega)
    have h0 : (0 : ℝ) ≤ ((N + 2 : ℕ) : ℝ)⁻¹ := by positivity
    have h2 : ((2 : ℕ) : ℝ)⁻¹ = 1/2 := by norm_num
    rw [h2] at h
    linarith
  unfold Zc
  rw [← hs.sum_add_tsum_nat_add 3]
  have h3 : ∑ i ∈ Finset.range 3, 1 / (i : ℝ) ^ 2 = 5/4 := by
    simp [Finset.sum_range_succ]; norm_num
  rw [h3]
  linarith

theorem norm_LFunction_ge {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) {w : ℂ}
    (hw : 2 ≤ w.re) : 2 - Zc ≤ ‖ψ.LFunction w‖ := by
  rw [LFunction_eq_LSeries ψ (by linarith), LSeries]
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hle : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => ψ n) w n‖ ≤ 1 / (n : ℝ) ^ 2 := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · simp [hn]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hpos : 0 < (n : ℝ) ^ (2 : ℝ) := by positivity
      calc ‖ψ n‖ / (n : ℝ) ^ w.re ≤ 1 / (n : ℝ) ^ w.re :=
            div_le_div_of_nonneg_right (ψ.norm_le_one _) (by positivity)
        _ ≤ 1 / (n : ℝ) ^ (2 : ℝ) :=
            one_div_le_one_div_of_le hpos (Real.rpow_le_rpow_of_exponent_le hn1 hw)
        _ = 1 / (n : ℝ) ^ 2 := by rw [Real.rpow_two]
  have hs' : Summable (fun n => ‖LSeries.term (fun n : ℕ => ψ n) w n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs
  have hsc : Summable (fun n => LSeries.term (fun n : ℕ => ψ n) w n) := hs'.of_norm
  rw [← hsc.sum_add_tsum_nat_add 2]
  have h01 : ∑ i ∈ Finset.range 2, LSeries.term (fun n : ℕ => ψ n) w i = 1 := by
    simp [Finset.sum_range_succ, LSeries.term]
  have hZ : Zc = 1 + ∑' i : ℕ, 1 / ((i + 2 : ℕ) : ℝ) ^ 2 := by
    unfold Zc
    rw [← hs.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  have htail : ‖∑' i : ℕ, LSeries.term (fun n : ℕ => ψ n) w (i + 2)‖ ≤ Zc - 1 := by
    rw [hZ, add_sub_cancel_left]
    have hs2' : Summable (fun i : ℕ => ‖LSeries.term (fun n : ℕ => ψ n) w (i + 2)‖) :=
      (summable_nat_add_iff 2).mpr hs'
    have hs2 : Summable (fun i : ℕ => 1 / ((i + 2 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 2).mpr hs
    exact (norm_tsum_le_tsum_norm hs2').trans
      (Summable.tsum_le_tsum (fun i => hle (i + 2)) hs2' hs2)
  rw [h01]
  have h := norm_le_norm_add_add (1 : ℂ) (∑' i : ℕ, LSeries.term (fun n : ℕ => ψ n) w (i + 2))
  rw [norm_one] at h
  linarith

theorem E_center_ge {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    1/4 ≤ ‖E χ (2 + T * I)‖ := by
  have hre : (2 + T * I : ℂ).re = 2 := by simp
  have h1 : (2 + T * I : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hre] at this
    norm_num at this
  rw [E_eq χ _ h1, norm_mul]
  have hc1 : 1 ≤ ‖(2 + T * I : ℂ) - 1‖ := le_trans (by simp; norm_num) (Complex.re_le_norm _)
  have hL := norm_LFunction_ge χ (w := 2 + T * I) (by rw [hre])
  have := Zc_le
  have hLn := norm_nonneg (χ.LFunction (2 + T * I))
  nlinarith

/-! ### Growth of `E` on the disc of radius `7/2` about `2 + iT` -/

theorem E_bound_ball {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (T : ℝ) {w : ℂ} (hw : ‖w - (2 + T * I)‖ ≤ 7/2) :
    ‖E χ w‖ ≤ 125 * Zc * ((q : ℝ) * (|T| + 2)) ^ 3 := by
  have hcre : (2 + T * I : ℂ).re = 2 := by simp
  have hcim : (2 + T * I : ℂ).im = T := by simp
  have hre : |w.re - 2| ≤ 7/2 := by
    have := Complex.abs_re_le_norm (w - (2 + T * I))
    rw [Complex.sub_re, hcre] at this
    linarith
  have hc3 : ‖(2 + T * I : ℂ) + 3‖ ≤ 5 + |T| := by
    have h := Complex.norm_le_abs_re_add_abs_im ((2 + T * I : ℂ) + 3)
    have h1 : ((2 + T * I : ℂ) + 3).re = 5 := by
      rw [Complex.add_re, hcre]; norm_num
    have h2 : ((2 + T * I : ℂ) + 3).im = T := by
      rw [Complex.add_im, hcim]; simp
    rw [h1, h2] at h
    norm_num at h
    linarith
  have hc1 : ‖(2 + T * I : ℂ) - 1‖ ≤ 1 + |T| := by
    have h := Complex.norm_le_abs_re_add_abs_im ((2 + T * I : ℂ) - 1)
    have h1 : ((2 + T * I : ℂ) - 1).re = 1 := by
      rw [Complex.sub_re, hcre]; norm_num
    have h2 : ((2 + T * I : ℂ) - 1).im = T := by
      rw [Complex.sub_im, hcim]; simp
    rw [h1, h2] at h
    norm_num at h
    linarith
  have hT := abs_nonneg T
  have hw3 : ‖w + 3‖ ≤ 5 * (|T| + 2) := by
    have := norm_add_le (w - (2 + T * I)) ((2 + T * I : ℂ) + 3)
    rw [show w - (2 + T * I) + ((2 + T * I : ℂ) + 3) = w + 3 by ring] at this
    linarith
  have hw1 : ‖w - 1‖ ≤ 5 * (|T| + 2) := by
    have := norm_add_le (w - (2 + T * I)) ((2 + T * I : ℂ) - 1)
    rw [show w - (2 + T * I) + ((2 + T * I : ℂ) - 1) = w - 1 by ring] at this
    linarith
  have hq : (1 : ℝ) ≤ q := one_le_natCast q
  have hZ : 0 ≤ Zc := Zc_nonneg
  have hY1 : (1 : ℝ) ≤ 5 * (|T| + 2) := by linarith
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ hq
  have key : ‖E χ w‖ ≤ (q : ℝ) ^ 2 * Zc * (5 * (|T| + 2)) ^ 3 := by
    rcases le_total w.re 2 with h2 | h2
    · refine (bound_E hχ (E χ) (differentiable_E χ) (E_eq χ) w
        (by linarith [(abs_le.mp hre).1]) h2).trans ?_
      have h3 : ‖w + 3‖ ^ 3 ≤ (5 * (|T| + 2)) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hw3 3
      exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity) hZ)
    · have hw1' : w ≠ 1 := by
        intro h; rw [h] at h2; norm_num at h2
      rw [E_eq χ w hw1', norm_mul]
      have hL := norm_LFunction_le_Zc χ h2
      have hY3 : 5 * (|T| + 2) ≤ (5 * (|T| + 2)) ^ 3 := le_self_pow₀ hY1 (by norm_num)
      calc ‖w - 1‖ * ‖χ.LFunction w‖ ≤ (5 * (|T| + 2)) * Zc :=
            mul_le_mul hw1 hL (norm_nonneg _) (by positivity)
        _ ≤ (5 * (|T| + 2)) ^ 3 * Zc := mul_le_mul_of_nonneg_right hY3 hZ
        _ = 1 * Zc * (5 * (|T| + 2)) ^ 3 := by ring
        _ ≤ (q : ℝ) ^ 2 * Zc * (5 * (|T| + 2)) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq2 hZ) (by positivity)
  refine key.trans (le_of_le_of_eq ?_ (by ring : 125 * Zc * ((q : ℝ) ^ 3 * (|T| + 2) ^ 3) =
    125 * Zc * ((q : ℝ) * (|T| + 2)) ^ 3))
  have hq23 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := pow_le_pow_right₀ hq (by norm_num)
  calc (q : ℝ) ^ 2 * Zc * (5 * (|T| + 2)) ^ 3 = 125 * Zc * ((q : ℝ) ^ 2 * (|T| + 2) ^ 3) := by
        ring
    _ ≤ 125 * Zc * ((q : ℝ) ^ 3 * (|T| + 2) ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq23 (by positivity))
          (by positivity)

/-- The logarithmic bookkeeping shared by (a) and (b). -/
theorem log_B_le {X : ℝ} (hX : 2 ≤ X) :
    Real.log (4 * (125 * Zc * X ^ 3 + 1)) ≤
      (Real.log (4 * (125 * Zc + 1)) / Real.log 2 + 3) * Real.log X := by
  have hZ := Zc_nonneg
  have hX1 : 1 ≤ X := by linarith
  have hX3 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have hK : 1 ≤ 4 * (125 * Zc + 1) := by nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlK : 0 ≤ Real.log (4 * (125 * Zc + 1)) := Real.log_nonneg hK
  have h1 : 4 * (125 * Zc * X ^ 3 + 1) ≤ 4 * (125 * Zc + 1) * X ^ 3 := by nlinarith
  have e : Real.log (4 * (125 * Zc + 1) * X ^ 3) =
      Real.log (4 * (125 * Zc + 1)) + 3 * Real.log X := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    push_cast
    ring
  have h2 : Real.log (4 * (125 * Zc * X ^ 3 + 1)) ≤
      Real.log (4 * (125 * Zc + 1)) + 3 * Real.log X := by
    rw [← e]
    exact Real.log_le_log (by nlinarith) h1
  have h3 : Real.log (4 * (125 * Zc + 1)) ≤
      Real.log (4 * (125 * Zc + 1)) / Real.log 2 * Real.log X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlX hlK
  nlinarith

theorem two_le_X (q : ℕ) [NeZero q] (T : ℝ) : 2 ≤ (q : ℝ) * (|T| + 2) := by
  have hq := one_le_natCast q
  have hT := abs_nonneg T
  nlinarith

/-! ### (a) Zero counting in a window, via Jensen's inequality -/

theorem zero_count_window :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ T : ℝ,
      (∑ᶠ u, divisor (E χ) (Metric.closedBall ((2 : ℂ) + T * Complex.I) 3) u : ℝ)
        ≤ C * Real.log ((q : ℝ) * (|T| + 2)) := by
  have hZ := Zc_nonneg
  have hA0 : 0 < Real.log (4 * (125 * Zc + 1)) / Real.log 2 + 3 := by
    have : 0 ≤ Real.log (4 * (125 * Zc + 1)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by nlinarith)) (Real.log_pos (by norm_num)).le
    linarith
  have hl76 : 0 < Real.log (7/2 / 3) := Real.log_pos (by norm_num)
  refine ⟨(Real.log (4 * (125 * Zc + 1)) / Real.log 2 + 3) / Real.log (7/2 / 3),
    div_pos hA0 hl76, fun q _ χ hχ T => ?_⟩
  have hEc := E_center_ge χ T
  have hEc0 : E χ (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hEc; norm_num at hEc
  have hX2 := two_le_X q T
  have hX3 : 0 ≤ ((q : ℝ) * (|T| + 2)) ^ 3 := by positivity
  have hM1 : 1 ≤ 125 * Zc * ((q : ℝ) * (|T| + 2)) ^ 3 + 1 := by nlinarith
  have hsph : ∀ z ∈ Metric.sphere ((2 : ℂ) + T * I) |(7/2 : ℝ)|,
      ‖E χ z‖ ≤ 125 * Zc * ((q : ℝ) * (|T| + 2)) ^ 3 + 1 := by
    intro z hz
    rw [mem_sphere_iff_norm, abs_of_pos (by norm_num : (0 : ℝ) < 7/2)] at hz
    have := E_bound_ball hχ T (w := z) hz.le
    linarith
  have hJ := AnalyticOnNhd.sum_divisor_le (c := (2 : ℂ) + T * I) (r := 3) (R := 7/2)
    (f := E χ) (by norm_num) (by norm_num [abs_of_pos]) hM1
    (fun z _ => (differentiable_E χ).analyticAt z) hEc0 hsph
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hJ
  have hfin := (divisor (E χ) (closedBall ((2 : ℂ) + T * I) 3)).finiteSupport
    (isCompact_closedBall _ 3)
  have hcast : (∑ᶠ u, (divisor (E χ) (closedBall ((2 : ℂ) + T * I) 3) u : ℝ)) =
      ((∑ᶠ u, divisor (E χ) (closedBall ((2 : ℂ) + T * I) 3) u : ℤ) : ℝ) :=
    (map_finsum (Int.castRingHom ℝ) hfin).symm
  rw [hcast]
  refine hJ.trans ?_
  have hratio : (125 * Zc * ((q : ℝ) * (|T| + 2)) ^ 3 + 1) / ‖E χ (2 + T * I)‖ ≤
      4 * (125 * Zc * ((q : ℝ) * (|T| + 2)) ^ 3 + 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlog : Real.log ((125 * Zc * ((q : ℝ) * (|T| + 2)) ^ 3 + 1) / ‖E χ (2 + T * I)‖) ≤
      (Real.log (4 * (125 * Zc + 1)) / Real.log 2 + 3) * Real.log ((q : ℝ) * (|T| + 2)) :=
    (Real.log_le_log (div_pos (by linarith) (by linarith)) hratio).trans (log_B_le hX2)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hlog hl76.le

/-! ### (b) The Landau approximation of `E'/E` -/

/-- Zeros of an entire function not vanishing at `0` are finite in every closed disc. -/
theorem finite_setOfZeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (ρ : ℝ) :
    (SetOfZeros ρ f).Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  have hsub : SetOfZeros ρ f ⊆ closedBall (0 : ℂ) ρ := fun _ hx => by
    simpa only [mem_closedBall, dist_zero_right] using hx.1
  obtain ⟨x, -, hacc⟩ := hinf.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 ρ) hsub
  have hfa : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hfeq : Set.EqOn f 0 univ := by
    refine hfa.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (z₀ := x)
      (mem_univ _) ?_
    simp only [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]
    exact hacc.mono (principal_mono.mpr fun _ h => h.2)
  exact h0 (hfeq (mem_univ 0))

theorem analyticOrderNatAt_comp_affine (f : ℂ → ℂ) (c : ℂ) {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun w => f (c + a * w)) z = analyticOrderNatAt f (c + a * z) := by
  have hd : HasDerivAt (fun w : ℂ => c + a * w) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).const_add c
  have h : analyticOrderAt (f ∘ fun w : ℂ => c + a * w) z = analyticOrderAt f (c + a * z) := by
    apply analyticOrderAt_comp_of_deriv_ne_zero (g := fun w : ℂ => c + a * w)
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
    rw [hd.deriv]
    exact ha
  simp only [analyticOrderNatAt, ← h, Function.comp_def]

/-- Landau's lemma on the unit disc, with the radii `27/40 < 3/4 < 13/16 < 7/8` fixed
(a specialization of PNT+'s `FinalBound`). -/
theorem landau_disc : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {B : ℝ} {f : ℂ → ℂ} {z : ℂ}, 1 < B →
    AnalyticOnNhd ℂ f (closedBall 0 1) → f 0 = 1 → ∀ hfin : (SetOfZeros 1 f).Finite,
    (∀ w : ℂ, ‖w‖ ≤ 7/8 → ‖f w‖ ≤ B) → ‖z‖ ≤ 27/40 → f z ≠ 0 →
    ‖deriv f z / f z - ∑ ρ ∈ (finiteSetOfZeros_mono (by norm_num : (3/4 : ℝ) < 1) hfin).toFinset,
        (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤ K₀ * Real.log B := by
  refine ⟨16 * (3/4 : ℝ) ^ 2 / (3/4 - 27/40) ^ 3 +
    1 / (((7/8 : ℝ) ^ 2 / (13/16) - 13/16) * Real.log (7/8 / (13/16))), ?_, ?_⟩
  · have h1 : 0 < Real.log (7/8 / (13/16) : ℝ) := Real.log_pos (by norm_num)
    have h2 : (0 : ℝ) < (7/8 : ℝ) ^ 2 / (13/16) - 13/16 := by norm_num
    have h3 : 0 < 1 / (((7/8 : ℝ) ^ 2 / (13/16) - 13/16) * Real.log (7/8 / (13/16))) :=
      one_div_pos.mpr (mul_pos h2 h1)
    have h4 : (0 : ℝ) < 16 * (3/4 : ℝ) ^ 2 / (3/4 - 27/40) ^ 3 := by norm_num
    linarith
  · intro B f z hB hf hf0 hfin hbd hz hfz
    exact FinalBound (r' := 27/40) (r := 3/4) (R' := 13/16) (R := 7/8) hB (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf hf0 hfin hbd
      ⟨by simpa [mem_closedBall, dist_zero_right] using hz, fun h => hfz h.2⟩

theorem logDeriv_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (T : ℝ) (s : ℂ), -1/2 ≤ s.re → s.re ≤ 2 → |s.im - T| ≤ 1 → E χ s ≠ 0 →
        ‖deriv (E χ) s / E χ s - ∑ᶠ u,
            (divisor (E χ) (Metric.closedBall ((2 : ℂ) + T * Complex.I) 3) u : ℂ) / (s - u)‖
          ≤ C * Real.log ((q : ℝ) * (|T| + 2)) := by
  obtain ⟨K₀, hK₀, hL⟩ := landau_disc
  have hZ := Zc_nonneg
  have hA0 : 0 < Real.log (4 * (125 * Zc + 1)) / Real.log 2 + 3 := by
    have : 0 ≤ Real.log (4 * (125 * Zc + 1)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by nlinarith)) (Real.log_pos (by norm_num)).le
    linarith
  refine ⟨K₀ / 4 * (Real.log (4 * (125 * Zc + 1)) / Real.log 2 + 3), by positivity,
    fun q _ χ hχ T s hs1 hs2 hsT hEs => ?_⟩
  have hEd := differentiable_E χ
  have hEc := E_center_ge χ T
  have hEc0 : E χ (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hEc; norm_num at hEc
  have hX2 := two_le_X q T
  have hEbd : ∀ w : ℂ, ‖w - (2 + T * I)‖ ≤ 7/2 →
      ‖E χ w‖ ≤ 125 * Zc * ((q : ℝ) * (|T| + 2)) ^ 3 := fun w hw => E_bound_ball hχ T hw
  have hlog := log_B_le hX2
  have hsc : ‖s - (2 + T * I)‖ ≤ 27/10 := by
    have hre : (s - (2 + T * I)).re = s.re - 2 := by simp
    have him : (s - (2 + T * I)).im = s.im - T := by simp
    have hsq : ‖s - (2 + T * I)‖ ^ 2 =
        (s - (2 + T * I)).re ^ 2 + (s - (2 + T * I)).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hre, him] at hsq
    have h1 : (s.re - 2) ^ 2 ≤ (5/2) ^ 2 := by nlinarith
    have h2 : (s.im - T) ^ 2 ≤ 1 := by
      have := abs_le.mp hsT; nlinarith
    nlinarith [norm_nonneg (s - (2 + T * I))]
  -- abbreviations
  set c : ℂ := 2 + T * I with hc
  set X : ℝ := (q : ℝ) * (|T| + 2) with hX
  set M : ℝ := 125 * Zc * X ^ 3 + 1 with hM
  set g : ℂ → ℂ := fun w => E χ (c + 4 * w) / E χ c with hg
  have hgd : Differentiable ℂ g := by fun_prop
  have hgan : AnalyticOnNhd ℂ g (closedBall 0 1) := fun w _ => hgd.analyticAt w
  have hg0 : g 0 = 1 := by simp [hg, hEc0]
  have hfin : (SetOfZeros 1 g).Finite := finite_setOfZeros hgd (by rw [hg0]; exact one_ne_zero) 1
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  have hgB : ∀ w : ℂ, ‖w‖ ≤ 7/8 → ‖g w‖ ≤ 4 * M := by
    intro w hw
    have h1 : ‖(c + 4 * w) - c‖ ≤ 7/2 := by
      rw [add_sub_cancel_left, norm_mul, h4]; linarith
    have h2 := hEbd _ h1
    have hM1 : 1 ≤ M := by
      rw [hM]
      have : 0 ≤ 125 * Zc * X ^ 3 :=
        mul_nonneg (mul_nonneg (by norm_num) hZ) (pow_nonneg (by linarith) 3)
      linarith
    have hMc := mul_le_mul_of_nonneg_left hEc (by linarith : (0 : ℝ) ≤ M)
    simp only [hg]
    rw [norm_div, div_le_iff₀ (by linarith)]
    linarith
  have hB1 : 1 < 4 * M := by
    have : 0 ≤ X ^ 3 := by positivity
    have : 0 ≤ 125 * Zc * X ^ 3 := by positivity
    linarith
  set z : ℂ := (s - c) / 4 with hz
  have hcz : c + 4 * z = s := by rw [hz]; ring
  have hzle : ‖z‖ ≤ 27/40 := by
    rw [hz, norm_div, h4]; linarith
  have hgz : g z = E χ s / E χ c := by simp only [hg, hcz]
  have hgz0 : g z ≠ 0 := by rw [hgz]; exact div_ne_zero hEs hEc0
  have hderiv : deriv g z = deriv (E χ) s * 4 / E χ c := by
    have h1 : HasDerivAt (fun w : ℂ => c + 4 * w) 4 z := by
      simpa using ((hasDerivAt_id z).const_mul (4 : ℂ)).const_add c
    have h2 : HasDerivAt (E χ) (deriv (E χ) (c + 4 * z)) (c + 4 * z) := (hEd _).hasDerivAt
    have h3 := (h2.comp z h1).div_const (E χ c)
    rw [hcz] at h3
    exact h3.deriv
  have hquot : deriv g z / g z = 4 * (deriv (E χ) s / E χ s) := by
    rw [hderiv, hgz]
    field_simp
  -- the zeros of `g` in the disc of radius `3/4` correspond to the zeros of `E` in the window
  have hEan : AnalyticOnNhd ℂ (E χ) univ := fun w _ => hEd.analyticAt w
  have hsum : ∀ hF : (SetOfZeros (3/4) g).Finite,
      ∑ ρ ∈ hF.toFinset, (analyticOrderNatAt g ρ : ℂ) / (z - ρ) =
        4 * ∑ᶠ u, (divisor (E χ) (closedBall c 3) u : ℂ) / (s - u) := by
    intro hF
    have hsupp : (Function.support fun u => (divisor (E χ) (closedBall c 3) u : ℂ) / (s - u)) ⊆
        ↑(hF.toFinset.image (fun ρ => c + 4 * ρ)) := by
      intro u hu
      rw [Function.mem_support] at hu
      have hD : divisor (E χ) (closedBall c 3) u ≠ 0 := by
        intro h; apply hu; rw [h]; simp
      have hu3 : u ∈ closedBall c 3 := (divisor (E χ) (closedBall c 3)).supportWithinDomain hD
      have hEu : E χ u = 0 := by
        by_contra hne
        apply hD
        rw [AnalyticOnNhd.divisor_apply (fun w _ => hEd.analyticAt w) hu3,
          (hEd.analyticAt u).analyticOrderAt_eq_zero.mpr hne]
        simp
      rw [Finset.coe_image]
      refine ⟨(u - c) / 4, ?_, by ring⟩
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm] at hu3
        rw [norm_div, h4]; linarith
      · simp only [hg]
        rw [show c + 4 * ((u - c) / 4) = u by ring, hEu, zero_div]
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image (fun x _ y _ hxy => by
      have : (4 : ℂ) * x = 4 * y := add_left_cancel hxy
      exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) this), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [Set.Finite.mem_toFinset] at hρ
    have hρ3 : c + 4 * ρ ∈ closedBall c 3 := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, h4]
      linarith [hρ.1]
    have hgcomp : Differentiable ℂ (fun w => E χ (c + 4 * w)) := by fun_prop
    have hord : analyticOrderNatAt g ρ = analyticOrderNatAt (E χ) (c + 4 * ρ) := by
      rw [hg, analyticOrderNatAt_fun_div_const (f := fun w => E χ (c + 4 * w)) hEc0
        (hgcomp.analyticAt ρ)]
      exact analyticOrderNatAt_comp_affine (E χ) c (by norm_num : (4 : ℂ) ≠ 0) ρ
    have hntop : analyticOrderAt (E χ) (c + 4 * ρ) ≠ ⊤ :=
      hEan.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c)
        (mem_univ _) (by rw [(hEd.analyticAt c).analyticOrderAt_eq_zero.mpr hEc0]; simp)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop
    have hD : divisor (E χ) (closedBall c 3) (c + 4 * ρ) = k := by
      rw [AnalyticOnNhd.divisor_apply (fun w _ => hEd.analyticAt w) hρ3, ← hk]
      simp
    have hN : analyticOrderNatAt (E χ) (c + 4 * ρ) = k := by
      rw [analyticOrderNatAt, ← hk]
      simp
    rw [hord, hN, hD, hz, show (s - c) / 4 - ρ = (s - (c + 4 * ρ)) / 4 by ring,
      div_div_eq_mul_div]
    push_cast
    ring
  have hmain := hL hB1 hgan hg0 hfin hgB hzle hgz0
  rw [hsum, hquot, ← mul_sub, norm_mul, h4] at hmain
  have hlog' : Real.log (4 * M) ≤
      (Real.log (4 * (125 * Zc + 1)) / Real.log 2 + 3) * Real.log X := hlog
  have := mul_le_mul_of_nonneg_left hlog' hK₀.le
  nlinarith

end ZeroCount

/-! ## Milestone 3: the explicit Cesàro bound -/

open ArithmeticFunction in
/-- GRH for one Dirichlet character, in the form implied by OpenAI's
`generalized_riemann_hypothesis`. -/
def GRHFor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2

namespace Explicit

open ZeroCount LGrowth Metric Filter Set MeromorphicOn Topology MeasureTheory

/-- The negative logarithmic derivative of `L(s, χ)`. -/
def F {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv χ.LFunction s / χ.LFunction s

theorem LFunction_ne_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hG : GRHFor χ)
    {s : ℂ} (hs : 1/2 < s.re) (hs1 : s ≠ 1) : χ.LFunction s ≠ 0 := by
  intro h0
  rcases le_or_gt 1 s.re with h1 | h1
  · exact LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) h1 h0
  · have := hG s h0 (by linarith) h1
    linarith

theorem re_le_half {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hG : GRHFor χ)
    {u : ℂ} (hu : E χ u = 0) (hu1 : u ≠ 1) : u.re ≤ 1/2 := by
  by_contra h
  replace h := not_le.mp h
  rw [E_eq χ u hu1] at hu
  rcases mul_eq_zero.mp hu with h' | h'
  · exact hu1 (sub_eq_zero.mp h')
  · exact LFunction_ne_zero hG h hu1 h'

theorem E_ne_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ} (hs1 : s ≠ 1)
    (hL : χ.LFunction s ≠ 0) : E χ s ≠ 0 := by
  rw [E_eq χ s hs1]
  exact mul_ne_zero (sub_ne_zero.mpr hs1) hL

theorem logDeriv_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs1 : s ≠ 1)
    (hL : χ.LFunction s ≠ 0) :
    deriv χ.LFunction s / χ.LFunction s = deriv (E χ) s / E χ s - 1 / (s - 1) := by
  have hev : E χ =ᶠ[𝓝 s] fun w => (w - 1) * χ.LFunction w := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
    exact E_eq χ w hw
  have hd : DifferentiableAt ℂ χ.LFunction s := differentiableAt_LFunction χ s (Or.inl hs1)
  have hder : deriv (E χ) s = χ.LFunction s + (s - 1) * deriv χ.LFunction s := by
    rw [hev.deriv_eq, deriv_fun_mul (by fun_prop) hd, deriv_sub_const, deriv_id'', one_mul]
  rw [hder, E_eq χ s hs1]
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp
  ring

theorem norm_finsum_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hG : GRHFor χ)
    (T δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1/4) {s : ℂ} (hs : 1/2 + δ ≤ s.re)
    (hs1 : 1/4 ≤ ‖s - 1‖) :
    ‖∑ᶠ u, (divisor (E χ) (closedBall ((2 : ℂ) + T * I) 3) u : ℂ) / (s - u)‖ ≤
      (∑ᶠ u, (divisor (E χ) (closedBall ((2 : ℂ) + T * I) 3) u : ℝ)) / δ := by
  set D := divisor (E χ) (closedBall ((2 : ℂ) + T * I) 3) with hD
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ 3)
  have hEan : AnalyticOnNhd ℂ (E χ) (closedBall ((2 : ℂ) + T * I) 3) :=
    fun w _ => (differentiable_E χ).analyticAt w
  have hnn : ∀ u, 0 ≤ D u := fun u => hEan.divisor_nonneg u
  have hsupp1 : Function.support (fun u => (D u : ℂ) / (s - u)) ⊆ hfin.toFinset := by
    intro u hu
    rw [Function.mem_support] at hu
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h; apply hu; rw [h]; simp
  have hsupp2 : Function.support (fun u => (D u : ℝ)) ⊆ hfin.toFinset := by
    intro u hu
    rw [Function.mem_support] at hu
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h; apply hu; rw [h]; simp
  rw [finsum_eq_sum_of_support_subset _ hsupp1, finsum_eq_sum_of_support_subset _ hsupp2,
    Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  rw [Set.Finite.mem_toFinset, Function.mem_support] at hu
  have hu3 : u ∈ closedBall ((2 : ℂ) + T * I) 3 := D.supportWithinDomain hu
  have hEu : E χ u = 0 := by
    by_contra hne
    apply hu
    rw [hD, AnalyticOnNhd.divisor_apply hEan hu3,
      ((differentiable_E χ).analyticAt u).analyticOrderAt_eq_zero.mpr hne]
    simp
  have hdist : δ ≤ ‖s - u‖ := by
    by_cases hu1 : u = 1
    · rw [hu1]; linarith
    · have := re_le_half hG hEu hu1
      have h2 : (s - u).re ≤ ‖s - u‖ := Complex.re_le_norm _
      rw [Complex.sub_re] at h2
      linarith
  rw [norm_div, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hnn u)]
  exact div_le_div_of_nonneg_left (by exact_mod_cast hnn u) hδ hdist

/-- The logarithmic derivative bound in the strip `1/2 + δ ≤ Re s ≤ 2`, away from `s = 1`. -/
theorem F_bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → GRHFor χ → ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → ∀ s : ℂ, 1/2 + δ ≤ s.re →
      s.re ≤ 2 → 1/4 ≤ ‖s - 1‖ → ‖F χ s‖ ≤ C / δ * Real.log ((q : ℝ) * (|s.im| + 2)) := by
  obtain ⟨C₁, hC₁, hLD⟩ := logDeriv_approx
  obtain ⟨C₀, hC₀, hZC⟩ := zero_count_window
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₁ / 4 + C₀ + 1 / Real.log 2, by positivity,
    fun q _ χ hχ hG δ hδ hδ4 s hs hs2 hs1 => ?_⟩
  have hs1' : s ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hs1; norm_num at hs1
  have hL := LFunction_ne_zero hG (by linarith) hs1'
  have hE := E_ne_zero hs1' hL
  have hX2 : 2 ≤ (q : ℝ) * (|s.im| + 2) := two_le_X q s.im
  have hlX : Real.log 2 ≤ Real.log ((q : ℝ) * (|s.im| + 2)) := Real.log_le_log (by norm_num) hX2
  have h1 := hLD q χ hχ s.im s (by linarith) hs2 (by simp) hE
  have h2 := hZC q χ hχ s.im
  have h3 := norm_finsum_le hG s.im δ hδ hδ4 hs hs1
  set S := ∑ᶠ u, (divisor (E χ) (closedBall ((2 : ℂ) + s.im * I) 3) u : ℂ) / (s - u)
  set N := ∑ᶠ u, (divisor (E χ) (closedBall ((2 : ℂ) + s.im * I) 3) u : ℝ)
  set Lx := Real.log ((q : ℝ) * (|s.im| + 2))
  have hFeq : F χ s = -(deriv (E χ) s / E χ s - S) - S + 1 / (s - 1) := by
    rw [F, neg_div, logDeriv_eq χ hs1' hL]; ring
  have h4 : ‖1 / (s - 1)‖ ≤ 4 := by
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
  have h5 : ‖F χ s‖ ≤ C₁ * Lx + N / δ + 4 := by
    rw [hFeq]
    calc ‖-(deriv (E χ) s / E χ s - S) - S + 1 / (s - 1)‖
        ≤ ‖-(deriv (E χ) s / E χ s - S) - S‖ + ‖1 / (s - 1)‖ := norm_add_le _ _
      _ ≤ (‖deriv (E χ) s / E χ s - S‖ + ‖S‖) + ‖1 / (s - 1)‖ := by
          gcongr
          exact (norm_sub_le _ _).trans (by rw [norm_neg])
      _ ≤ C₁ * Lx + N / δ + 4 := by linarith
  have hk : 4 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hLpos : 0 < Lx := lt_of_lt_of_le hl2 hlX
  have e1 : C₁ * Lx ≤ C₁ / 4 / δ * Lx := by
    have : C₁ / 4 / δ = C₁ / 4 * (1 / δ) := by ring
    rw [this]
    have : C₁ ≤ C₁ / 4 * (1 / δ) := by nlinarith
    nlinarith
  have e2 : N / δ ≤ C₀ / δ * Lx := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h2 hδ.le
  have e3 : 4 ≤ 1 / Real.log 2 / δ * Lx := by
    have : 1 / Real.log 2 / δ * Lx = (1 / δ) * (Lx / Real.log 2) := by ring
    rw [this]
    have : 1 ≤ Lx / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    nlinarith
  have : (C₁ / 4 + C₀ + 1 / Real.log 2) / δ * Lx =
      C₁ / 4 / δ * Lx + C₀ / δ * Lx + 1 / Real.log 2 / δ * Lx := by ring
  rw [this]
  linarith

end Explicit
namespace Explicit

open ZeroCount LGrowth Metric Filter Set MeromorphicOn Topology MeasureTheory Asymptotics

/-- The Perron integrand `x^s / (s (s+1)) · (-L'/L)(s, χ)`. -/
def Φ {q : ℕ} [NeZero q] (x : ℝ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  Perron.f x s * F χ s

theorem analyticAt_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s ≠ 1 ∨ χ ≠ 1) : AnalyticAt ℂ χ.LFunction s := by
  rcases hs with hs | hχ
  · have hd : DifferentiableOn ℂ χ.LFunction {1}ᶜ := fun w hw =>
      (differentiableAt_LFunction χ w (Or.inl hw)).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hs)
  · exact (differentiable_LFunction hχ).analyticAt s

theorem differentiableAt_F {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s ≠ 1 ∨ χ ≠ 1) (hL : χ.LFunction s ≠ 0) : DifferentiableAt ℂ (F χ) s := by
  have ha := analyticAt_LFunction χ hs
  have hd' : DifferentiableAt ℂ (deriv χ.LFunction) s := ha.deriv.differentiableAt
  exact hd'.neg.div ha.differentiableAt hL

theorem differentiableAt_f {x : ℝ} (hx : 0 < x) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ -1) :
    DifferentiableAt ℂ (Perron.f x) s := by
  have hopen : IsOpen ({0, -1} : Set ℂ)ᶜ := (Set.toFinite _).isClosed.isOpen_compl
  exact (Perron.isHolomorphicOn hx).differentiableAt (hopen.mem_nhds (by simp [h0, h1]))

theorem differentiableAt_Φ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hG : GRHFor χ)
    {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1/2 < s.re) (hs1 : s ≠ 1 ∨ χ ≠ 1) :
    DifferentiableAt ℂ (Φ x χ) s := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hm1 : s ≠ -1 := by intro h; rw [h] at hs; simp at hs; linarith
  have hL : χ.LFunction s ≠ 0 := by
    rcases hs1 with h | h
    · exact LFunction_ne_zero hG hs h
    · by_cases hs' : s = 1
      · rw [hs']; exact LFunction_ne_zero_of_one_le_re χ (Or.inl h) (by simp)
      · exact LFunction_ne_zero hG hs hs'
  exact (differentiableAt_f hx h0 hm1).mul (differentiableAt_F χ hs1 hL)

theorem f_one (x : ℝ) : Perron.f x 1 = (x / 2 : ℂ) := by
  simp only [Perron.f, cpow_one]; norm_num

open Classical in
/-- The principal part of the integrand at `s = 1`: residue `x/2` for the trivial character,
none otherwise. -/
theorem pole {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hG : GRHFor χ) {x : ℝ}
    (hx : 0 < x) :
    (Φ x χ - fun s => (if χ = 1 then (x / 2 : ℂ) else 0) / (s - 1)) =O[𝓝[≠] 1]
      (1 : ℂ → ℂ) := by
  by_cases hχ : χ = 1
  · have hE1 : E χ 1 ≠ 0 := by
      subst hχ; simp only [ZeroCount.E, ite_true]; exact LFunctionTrivChar₁_apply_one_ne_zero q
    have hEc : ContinuousAt (E χ) 1 := (differentiable_E χ).continuous.continuousAt
    have hEne : ∀ᶠ s in 𝓝 (1 : ℂ), E χ s ≠ 0 := hEc.eventually_ne hE1
    have heq : (Φ x χ - fun s => (if χ = 1 then (x / 2 : ℂ) else 0) / (s - 1)) =ᶠ[𝓝[≠] 1]
        fun s => Perron.f x s * (-(deriv (E χ) s / E χ s)) + slope (Perron.f x) 1 s := by
      filter_upwards [nhdsWithin_le_nhds hEne, self_mem_nhdsWithin] with s hs hs1
      have hs1' : s ≠ 1 := hs1
      have hL : χ.LFunction s ≠ 0 := by
        intro h; apply hs; rw [E_eq χ s hs1', h, mul_zero]
      simp only [Pi.sub_apply, Φ, F, slope_def_field, f_one]
      rw [ite_eq_left hχ, neg_div, logDeriv_eq χ hs1' hL]
      have : s - 1 ≠ 0 := sub_ne_zero.mpr hs1'
      field_simp
      ring
    refine IsBigO.congr' ?_ heq.symm EventuallyEq.rfl
    refine IsBigO.add ?_ ?_
    · have hc : ContinuousAt (fun s => Perron.f x s * (-(deriv (E χ) s / E χ s))) 1 := by
        have h1 := (differentiableAt_f hx one_ne_zero (by norm_num)).continuousAt
        have h2 : ContinuousAt (deriv (E χ)) 1 :=
          ((differentiable_E χ).analyticAt 1).deriv.continuousAt
        exact h1.mul (h2.div hEc hE1).neg
      exact (hc.tendsto.isBigO_one ℂ).mono nhdsWithin_le_nhds
    · have hd := (differentiableAt_f hx one_ne_zero (by norm_num)).hasDerivAt
      exact hd.tendsto_slope.isBigO_one ℂ
  · have heq : (Φ x χ - fun s => (if χ = 1 then (x / 2 : ℂ) else 0) / (s - 1)) = Φ x χ := by
      funext s; simp [hχ]
    rw [heq]
    have hc : ContinuousAt (Φ x χ) 1 :=
      (differentiableAt_Φ hG hx (by norm_num) (Or.inr hχ)).continuousAt
    exact (hc.tendsto.isBigO_one ℂ).mono nhdsWithin_le_nhds

theorem norm_f_le {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖Perron.f x s‖ ≤ 2 * x ^ s.re / (1 + s.im ^ 2) := by
  have hn1 : (1 + s.im ^ 2) / 4 ≤ ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  have hn2 : 1 + s.im ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hp : (1 + s.im ^ 2) / 2 ≤ ‖s‖ * ‖s + 1‖ := by
    have hsq : ((1 + s.im ^ 2) / 2) ^ 2 ≤ (‖s‖ * ‖s + 1‖) ^ 2 := by
      rw [mul_pow]
      have := mul_le_mul hn1 hn2 (by positivity) (by positivity)
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  show ‖(x : ℂ) ^ s / (s * (s + 1))‖ ≤ _
  rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  have hxs : 0 ≤ x ^ s.re := Real.rpow_nonneg hx.le _
  calc x ^ s.re / (‖s‖ * ‖s + 1‖) ≤ x ^ s.re / ((1 + s.im ^ 2) / 2) :=
        div_le_div_of_nonneg_left hxs (by positivity) hp
    _ = 2 * x ^ s.re / (1 + s.im ^ 2) := by field_simp

theorem log_three_ge : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

theorem log_X_le (q : ℕ) [NeZero q] (t : ℝ) :
    Real.log ((q : ℝ) * (|t| + 2)) ≤ 7 * Real.log ((q : ℝ) + 2) * (1 + t ^ 2) ^ (1/4 : ℝ) := by
  have hq : (1 : ℝ) ≤ q := one_le_natCast q
  have ht := abs_nonneg t
  set P := (1 + t ^ 2) ^ (1/4 : ℝ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow (by nlinarith) (by norm_num)
  have hLq : 1 ≤ Real.log ((q : ℝ) + 2) :=
    log_three_ge.trans (Real.log_le_log (by norm_num) (by linarith))
  have e1 : Real.log ((q : ℝ) * (|t| + 2)) = Real.log q + Real.log (|t| + 2) :=
    Real.log_mul (by positivity) (by positivity)
  have e2 : Real.log q ≤ Real.log ((q : ℝ) + 2) := Real.log_le_log (by positivity) (by linarith)
  have e3 : Real.log (|t| + 2) ≤ Real.log 3 + Real.log (1 + t ^ 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have e4 : Real.log (1 + t ^ 2) ≤ 4 * P := by
    have := Real.log_le_rpow_div (x := 1 + t ^ 2) (by positivity) (by norm_num : (0 : ℝ) < 1/4)
    have h' : (1 + t ^ 2) ^ (1/4 : ℝ) / (1/4) = 4 * P := by rw [hP]; ring
    linarith
  have e5 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp 2; linarith
  have hLP1 : 1 ≤ Real.log ((q : ℝ) + 2) * P := one_le_mul_of_one_le_of_one_le hLq hP1
  have hLP2 : P ≤ Real.log ((q : ℝ) + 2) * P := le_mul_of_one_le_left (by linarith) hLq
  have hLP3 : Real.log ((q : ℝ) + 2) ≤ Real.log ((q : ℝ) + 2) * P :=
    le_mul_of_one_le_right (by linarith) hP1
  rw [e1]
  nlinarith

/-- Pointwise bound for the integrand in the strip, away from `s = 1`. -/
theorem Φ_bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → GRHFor χ → ∀ x : ℝ, 0 < x → ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → ∀ s : ℂ,
      1/2 + δ ≤ s.re → s.re ≤ 2 → 1/4 ≤ ‖s - 1‖ →
      ‖Φ x χ s‖ ≤ C / δ * x ^ s.re * Real.log ((q : ℝ) + 2) *
        (1 + s.im ^ 2) ^ (-(3/4 : ℝ)) := by
  obtain ⟨C, hC, hF⟩ := F_bound
  refine ⟨14 * C, by positivity, fun q _ χ hχ hG x hx δ hδ hδ4 s hs hs2 hs1 => ?_⟩
  have h1 := norm_f_le hx (s := s) (by linarith)
  have h2 := hF q χ hχ hG δ hδ hδ4 s hs hs2 hs1
  have h3 := log_X_le q s.im
  have hpos : 0 < 1 + s.im ^ 2 := by positivity
  have hrp : (1 + s.im ^ 2) ^ (-(3/4 : ℝ)) =
      (1 + s.im ^ 2) ^ (1/4 : ℝ) / (1 + s.im ^ 2) := by
    rw [show (-(3/4 : ℝ)) = 1/4 - 1 by norm_num, Real.rpow_sub hpos, Real.rpow_one]
  rw [Φ, norm_mul, hrp]
  have hCd : 0 ≤ C / δ := by positivity
  have hxs : 0 ≤ x ^ s.re := Real.rpow_nonneg hx.le _
  calc ‖Perron.f x s‖ * ‖F χ s‖ ≤ (2 * x ^ s.re / (1 + s.im ^ 2)) *
        (C / δ * (7 * Real.log ((q : ℝ) + 2) * (1 + s.im ^ 2) ^ (1/4 : ℝ))) :=
        mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left h3 hCd)) (norm_nonneg _)
          (by positivity)
    _ = 14 * C / δ * x ^ s.re * Real.log ((q : ℝ) + 2) *
        ((1 + s.im ^ 2) ^ (1/4 : ℝ) / (1 + s.im ^ 2)) := by ring

end Explicit
namespace Explicit

open ZeroCount LGrowth Metric Filter Set MeromorphicOn Topology MeasureTheory Asymptotics

theorem integrable_decay : Integrable (fun t : ℝ => (1 + t ^ 2) ^ (-(3/4 : ℝ))) := by
  have := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3/2) (by simp; norm_num)
  refine this.congr (ae_of_all _ fun t => ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  norm_num

theorem integrable_of_decay {g : ℝ → ℂ} (hg : Continuous g) {M : ℝ}
    (hb : ∀ t : ℝ, ‖g t‖ ≤ M * (1 + t ^ 2) ^ (-(3/4 : ℝ))) : Integrable g :=
  (integrable_decay.const_mul M).mono' hg.aestronglyMeasurable (ae_of_all _ hb)

theorem tendsto_decay_atTop :
    Tendsto (fun y : ℝ => (1 + y ^ 2) ^ (-(3/4 : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => 1 + y ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/4)).comp h1

theorem tendsto_decay_atBot :
    Tendsto (fun y : ℝ => (1 + y ^ 2) ^ (-(3/4 : ℝ))) atBot (𝓝 0) := by
  have := tendsto_decay_atTop.comp tendsto_neg_atBot_atTop
  refine this.congr fun y => ?_
  simp

/-- Horizontal segments vanish under a uniform `(1+y²)^{-3/4}` bound. -/
theorem tendsto_horizontal {g : ℂ → ℂ} {a b M : ℝ}
    (hb : ∀ y : ℝ, 1 ≤ |y| → ∀ σ ∈ uIcc a b, ‖g (σ + y * I)‖ ≤ M * (1 + y ^ 2) ^ (-(3/4 : ℝ))) :
    Tendsto (fun y : ℝ => ∫ σ in a..b, g (σ + y * I)) atBot (𝓝 0) ∧
      Tendsto (fun y : ℝ => ∫ σ in a..b, g (σ + y * I)) atTop (𝓝 0) := by
  have key : ∀ y : ℝ, 1 ≤ |y| →
      ‖∫ σ in a..b, g (σ + y * I)‖ ≤ M * (1 + y ^ 2) ^ (-(3/4 : ℝ)) * |b - a| := fun y hy =>
    intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ =>
      hb y hy σ (uIoc_subset_uIcc hσ)
  constructor
  · refine squeeze_zero_norm' (a := fun y => M * (1 + y ^ 2) ^ (-(3/4 : ℝ)) * |b - a|) ?_ ?_
    · filter_upwards [eventually_le_atBot (-1)] with y hy
      exact key y (by rw [abs_of_neg (by linarith)]; linarith)
    · simpa using (tendsto_decay_atBot.const_mul M).mul_const |b - a|
  · refine squeeze_zero_norm' (a := fun y => M * (1 + y ^ 2) ^ (-(3/4 : ℝ)) * |b - a|) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with y hy
      exact key y (by rw [abs_of_pos (by linarith)]; linarith)
    · simpa using (tendsto_decay_atTop.const_mul M).mul_const |b - a|

/-- Contour shift from `Re s = 2` to `Re s = σ` through the simple pole at `s = 1`. -/
theorem shift {g : ℂ → ℂ} {σ : ℝ} {A : ℂ} (hσ : σ < 1)
    (hf : HolomorphicOn g (Icc σ 2 ×ℂ univ \ {1}))
    (hpole : (g - fun s => A / (s - 1)) =O[𝓝[≠] 1] (1 : ℂ → ℂ))
    (hbot : Tendsto (fun y : ℝ => ∫ x in σ..2, g (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun y : ℝ => ∫ x in σ..2, g (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun y : ℝ => g (σ + y * I)))
    (hright : Integrable (fun y : ℝ => g ((2 : ℝ) + y * I))) :
    VerticalIntegral' g 2 = VerticalIntegral' g σ + A := by
  have h1 := tendsto_truncated_vertical_shift_with_simple_pole (σ := σ) (σ' := 2) (p := 1)
    (A := A) ⟨by simpa using hσ, by norm_num⟩ hf hpole hbot htop hright
  have h2 : Tendsto (fun T : ℝ => (1 / (2 * Real.pi * I) : ℂ) • VIntegral g σ (-T) T) atTop
      (𝓝 (VerticalIntegral' g σ)) := by
    simpa [VIntegral, VerticalIntegral', VerticalIntegral] using
      ((intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id).const_smul
        I).const_smul (1 / (2 * Real.pi * I) : ℂ)
  have := tendsto_nhds_unique h2 h1
  rw [this]
  ring

theorem norm_VI'_le {g : ℂ → ℂ} {σ M : ℝ}
    (hb : ∀ t : ℝ, ‖g (σ + t * I)‖ ≤ M * (1 + t ^ 2) ^ (-(3/4 : ℝ))) :
    ‖VerticalIntegral' g σ‖ ≤ M * ∫ t : ℝ, (1 + t ^ 2) ^ (-(3/4 : ℝ)) := by
  have h1 : ‖∫ t : ℝ, g (σ + t * I)‖ ≤ ∫ t : ℝ, M * (1 + t ^ 2) ^ (-(3/4 : ℝ)) :=
    norm_integral_le_of_norm_le (integrable_decay.const_mul M) (ae_of_all _ hb)
  rw [integral_const_mul] at h1
  have h2 : ‖(1 / (2 * Real.pi * I) : ℂ)‖ ≤ 1 := by
    have hpi := Real.pi_gt_three
    simp only [one_div, norm_inv, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one, Complex.norm_ofNat]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
  calc ‖(1 / (2 * Real.pi * I) : ℂ)‖ * ‖∫ t : ℝ, g (σ + t * I)‖ ≤ 1 * ‖∫ t : ℝ, g (σ + t * I)‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h1

end Explicit
namespace Explicit

open ZeroCount LGrowth Metric Filter Set MeromorphicOn Topology MeasureTheory Asymptotics

/-- The Perron kernel at `x = 1` integrates to `0` (the boundary case of `formulaGtOne`). -/
theorem vi_f_one {σ : ℝ} (hσ : 0 < σ) : VerticalIntegral (Perron.f 1) σ = 0 := by
  have hpull : ∀ (σ' σ'' : ℝ), 0 < σ' → 0 < σ'' →
      VerticalIntegral (Perron.f 1) σ' = VerticalIntegral (Perron.f 1) σ'' :=
    fun σ' σ'' h1 h2 => Perron.contourPull one_pos (Set.notMem_uIcc_of_lt h1 h2)
      (Set.notMem_uIcc_of_lt (by linarith) (by linarith))
  have hdct : Tendsto (fun σ' : ℝ => ∫ t : ℝ, Perron.f 1 (σ' + t * I)) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => 2 * (1 + t ^ 2)⁻¹)
      ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with σ' h
      exact (Perron.isIntegrable one_pos h.ne' (by linarith)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with σ' h
      refine ae_of_all _ fun t => ?_
      have := norm_f_le one_pos (s := σ' + t * I) (by simp; linarith)
      simpa [div_eq_mul_inv] using this
    · exact integrable_inv_one_add_sq.const_mul 2
    · refine ae_of_all _ fun t => ?_
      refine squeeze_zero_norm' (a := fun σ' : ℝ => σ'⁻¹) ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_ge_atTop 1] with σ' h
      have h1 : σ' ≤ ‖(σ' : ℂ) + t * I‖ := by
        simpa using Complex.re_le_norm ((σ' : ℂ) + t * I)
      have h2 : 1 ≤ ‖(σ' : ℂ) + t * I + 1‖ :=
        le_trans (by simp; linarith) (Complex.re_le_norm _)
      show ‖((1 : ℝ) : ℂ) ^ ((σ' : ℂ) + t * I) / (((σ' : ℂ) + t * I) * ((σ' : ℂ) + t * I + 1))‖
        ≤ σ'⁻¹
      rw [ofReal_one, one_cpow, norm_div, norm_one, norm_mul, ← one_div]
      apply one_div_le_one_div_of_le (by linarith)
      nlinarith
  rw [integral_zero] at hdct
  have hlim : Tendsto (VerticalIntegral (Perron.f 1)) atTop (𝓝 0) := by
    show Tendsto (fun σ' : ℝ => I • ∫ t : ℝ, Perron.f 1 (σ' + t * I)) atTop (𝓝 0)
    have := hdct.const_smul I
    rwa [smul_zero] at this
  exact limitOfConstant hσ hpull hlim

/-- The Perron formula for the Cesàro kernel on the line `Re s = 2`, all `y > 0`. -/
theorem vi'_f {y : ℝ} (hy : 0 < y) :
    VerticalIntegral' (Perron.f y) 2 = if 1 ≤ y then 1 - 1 / (y : ℂ) else 0 := by
  rcases lt_trichotomy y 1 with h | h | h
  · rw [ite_eq_right (not_le.mpr h), VerticalIntegral', Perron.formulaLtOne hy h two_pos, smul_zero]
  · subst h
    rw [VerticalIntegral', vi_f_one two_pos]
    simp
  · rw [ite_eq_left h.le]
    exact Perron.formulaGtOne h two_pos

/-- Step 1 (Perron): the Cesàro-weighted sum is the vertical integral on `Re s = 2`. -/
theorem perron {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 < x) :
    VerticalIntegral' (Φ x χ) 2 =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n *
        (1 - (n : ℂ) / x) := by
  set a : ℕ → ℂ := (fun n : ℕ => χ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
    with ha
  have hre : ∀ t : ℝ, ((2 : ℝ) + t * I : ℂ).re = 2 := fun t => by simp
  have hsum2 : LSeriesSummable a ((2 : ℝ) : ℂ) :=
    LSeriesSummable_twist_vonMangoldt χ (by simp)
  set G : ℕ → ℝ → ℂ := fun n t => Perron.f x ((2 : ℝ) + t * I) * LSeries.term a ((2 : ℝ) + t * I) n
    with hG
  have hΦ : ∀ t : ℝ, Φ x χ ((2 : ℝ) + t * I) = ∑' n, G n t := by
    intro t
    have h1 : 1 < ((2 : ℝ) + t * I : ℂ).re := by rw [hre]; norm_num
    rw [Φ, F, deriv_LFunction_eq_deriv_LSeries χ h1, LFunction_eq_LSeries χ h1,
      ← LSeries_twist_vonMangoldt_eq χ h1, LSeries, ← tsum_mul_left]
  have hterm : ∀ (n : ℕ) (t : ℝ), G n t =
      if n = 0 then 0 else a n * Perron.f (x / n) ((2 : ℝ) + t * I) := by
    intro n t
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hG]
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [ite_eq_right hn, hG]
      simp only
      rw [LSeries.term_of_ne_zero hn, ← Perron.f_mul_eq_f hx hn', Complex.cpow_neg,
        ofReal_natCast]
      ring
  have hint : ∀ n, Integrable (G n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : G 0 = 0 := by funext t; rw [hterm]; simp
      rw [this]; exact integrable_zero _ _ _
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have : G n = fun t : ℝ => a n * Perron.f (x / n) ((2 : ℝ) + t * I) := by
        funext t; rw [hterm, ite_eq_right hn]
      rw [this]
      exact (Perron.isIntegrable (div_pos hx hn') (by norm_num) (by norm_num)).const_mul (a n)
  have hnorm : ∀ n t, ‖G n t‖ = ‖LSeries.term a ((2 : ℝ) : ℂ) n‖ *
      ‖Perron.f x ((2 : ℝ) + t * I)‖ := by
    intro n t
    rw [hG]
    simp only
    rw [norm_mul, mul_comm, LSeries.norm_term_eq, LSeries.norm_term_eq, hre]
    simp
  have hsumm : Summable fun n => ∫ t, ‖G n t‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact (summable_norm_iff.mpr hsum2).mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hint hsumm
  have hstep : VerticalIntegral' (Φ x χ) 2 =
      ∑' n, (if n = 0 then 0 else a n * VerticalIntegral' (Perron.f (x / n)) 2) := by
    have e1 : VerticalIntegral' (Φ x χ) 2 =
        (1 / (2 * Real.pi * I)) * (I * ∫ t : ℝ, Φ x χ ((2 : ℝ) + t * I)) := by
      simp [VerticalIntegral', VerticalIntegral]
    rw [e1]
    simp_rw [hΦ]
    rw [← hswap, ← tsum_mul_left, ← tsum_mul_left]
    congr 1
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · have : G 0 = 0 := by funext t; rw [hterm]; simp
      simp [this]
    · rw [ite_eq_right hn]
      have : G n = fun t : ℝ => a n * Perron.f (x / n) ((2 : ℝ) + t * I) := by
        funext t; rw [hterm, ite_eq_right hn]
      rw [this, integral_const_mul]
      simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul]
      push_cast
      ring
  rw [hstep]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hn.2
    rw [ite_eq_right hn0, vi'_f (div_pos hx hn'), ite_eq_left ((one_le_div hn').mpr hnx), ha,
      Pi.mul_apply]
    push_cast
    field_simp
  · intro n hn
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hlt : ⌊x⌋₊ < n := by omega
      have hxn : x < n := (Nat.floor_lt hx.le).mp hlt
      rw [ite_eq_right hn0, vi'_f (div_pos hx hn'), ite_eq_right (by rw [one_le_div hn']; linarith), mul_zero]

end Explicit
namespace Explicit

open ZeroCount LGrowth Metric Filter Set MeromorphicOn Topology MeasureTheory Asymptotics

theorem continuous_line {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hG : GRHFor χ)
    {x : ℝ} (hx : 0 < x) {σ : ℝ} (hσ : 1/2 < σ) (hσ1 : σ ≠ 1) :
    Continuous (fun t : ℝ => Φ x χ (σ + t * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hne : (σ : ℂ) + t * I ≠ 1 := by
    intro h; apply hσ1; have := congrArg Complex.re h; simpa using this
  have hre : 1/2 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have h1 : ContinuousAt (Φ x χ) ((σ : ℂ) + t * I) :=
    (differentiableAt_Φ hG hx hre (Or.inl hne)).continuousAt
  have h2 : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
  exact h1.comp_of_eq h2 rfl

open Classical in
/-- The bound for `x ≥ e⁴`, via the shift to `Re s = 1/2 + 1/log x`. -/
theorem large_x : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → GRHFor χ → ∀ x : ℝ, Real.exp 4 ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n *
          (1 - (n : ℂ) / x)) - (if χ = 1 then (x / 2 : ℂ) else 0)‖
        ≤ C * Real.sqrt x * Real.log x * Real.log ((q : ℝ) + 2) := by
  obtain ⟨C, hC, hb⟩ := Φ_bound
  set J := ∫ t : ℝ, (1 + t ^ 2) ^ (-(3/4 : ℝ)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun t => by positivity
  refine ⟨3 * C * J + 1, by positivity, fun q _ χ hχ hG x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx
  have hlx : 4 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  set δ := 1 / Real.log x with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos one_pos (by linarith)
  have hδ4 : δ ≤ 1/4 := by rw [hδ, div_le_iff₀ (by linarith)]; linarith
  set σ₁ := 1/2 + δ with hσ₁
  have hσ₁1 : σ₁ ≤ 3/4 := by linarith
  set Lq := Real.log ((q : ℝ) + 2) with hLq'
  have hLq : 0 ≤ Lq := Real.log_nonneg (by have := one_le_natCast q; linarith)
  have hline : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ 2 → ∀ t : ℝ, 1/4 ≤ ‖(σ : ℂ) + t * I - 1‖ →
      ‖Φ x χ (σ + t * I)‖ ≤ C / δ * x ^ σ * Lq * (1 + t ^ 2) ^ (-(3/4 : ℝ)) := by
    intro σ h1 h2 t h3
    have := hb q χ hχ hG x hx0 δ hδ0 hδ4 (σ + t * I) (by simp; linarith) (by simp; linarith) h3
    simpa using this
  have hcont : ∀ σ : ℝ, 1/2 < σ → σ ≠ 1 → Continuous (fun t : ℝ => Φ x χ (σ + t * I)) :=
    fun σ hσ hσ1 => continuous_line hG hx0 hσ hσ1
  have hre_le : ∀ z : ℂ, |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm
  have hleft : Integrable (fun t : ℝ => Φ x χ (σ₁ + t * I)) := by
    refine integrable_of_decay (hcont σ₁ (by linarith) (by linarith))
      (M := C / δ * x ^ σ₁ * Lq) fun t => hline σ₁ le_rfl (by linarith) t ?_
    refine le_trans ?_ (hre_le _)
    simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, one_re]
    rw [abs_of_neg (by linarith)]; linarith
  have hright : Integrable (fun t : ℝ => Φ x χ ((2 : ℝ) + t * I)) := by
    refine integrable_of_decay (hcont 2 (by norm_num) (by norm_num))
      (M := C / δ * x ^ (2 : ℝ) * Lq) fun t => hline 2 (by linarith) le_rfl t ?_
    refine le_trans ?_ (hre_le _)
    simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, one_re]
    norm_num
  have hhor := tendsto_horizontal (g := Φ x χ) (a := σ₁) (b := 2)
    (M := C / δ * x ^ (2 : ℝ) * Lq) fun y hy σ hσ => by
      rw [uIcc_of_le (by linarith)] at hσ
      have h3 : 1/4 ≤ ‖(σ : ℂ) + y * I - 1‖ := by
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        have : ((σ : ℂ) + y * I - 1).im = y := by simp
        rw [this]
        linarith
      refine (hline σ hσ.1 hσ.2 y h3).trans ?_
      have hxσ : x ^ σ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hσ.2
      have hd : 0 ≤ (1 + y ^ 2) ^ (-(3/4 : ℝ)) := by positivity
      have hCd : 0 ≤ C / δ := by positivity
      have := mul_le_mul_of_nonneg_left hxσ hCd
      have := mul_le_mul_of_nonneg_right this hLq
      exact mul_le_mul_of_nonneg_right this hd
  have hhol : HolomorphicOn (Φ x χ) (Icc σ₁ 2 ×ℂ univ \ {1}) := by
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hzre : z.re ∈ Icc σ₁ 2 := hz.1.1
    exact (differentiableAt_Φ hG hx0 (by linarith [hzre.1]) (Or.inl hz1)).differentiableWithinAt
  have hsh := shift (by linarith : σ₁ < 1) hhol (pole hG hx0) hhor.1 hhor.2 hleft hright
  rw [← perron χ hx0, hsh, add_sub_cancel_right]
  have hvi := norm_VI'_le (g := Φ x χ) (σ := σ₁) (M := C / δ * x ^ σ₁ * Lq) fun t =>
    hline σ₁ le_rfl (by linarith) t (by
      refine le_trans ?_ (hre_le _)
      simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, one_re]
      rw [abs_of_neg (by linarith)]; linarith)
  have hxσ : x ^ σ₁ ≤ 3 * Real.sqrt x := by
    have e1 : x ^ (1 / Real.log x) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hx0]; congr 1; field_simp
    rw [hσ₁, Real.rpow_add hx0, Real.sqrt_eq_rpow, hδ, e1]
    have := Real.exp_one_lt_d9
    have := Real.rpow_nonneg hx0.le (1 / 2)
    nlinarith
  have hCδ : C / δ = C * Real.log x := by rw [hδ]; field_simp
  have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hl0 : 0 ≤ Real.log x := by linarith
  calc _ ≤ C / δ * x ^ σ₁ * Lq * J := hvi
    _ ≤ C * Real.log x * (3 * Real.sqrt x) * Lq * J := by
        rw [hCδ]; gcongr
    _ = 3 * C * J * (Real.sqrt x * Real.log x * Lq) := by ring
    _ ≤ (3 * C * J + 1) * (Real.sqrt x * Real.log x * Lq) := by
        have : 0 ≤ Real.sqrt x * Real.log x * Lq := by positivity
        nlinarith
    _ = _ := by ring

open Classical in
/-- The trivial bound, used for `3 ≤ x ≤ 64`. -/
theorem small_x {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 3 ≤ x)
    (hx64 : x ≤ 64) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n *
        (1 - (n : ℂ) / x)) - (if χ = 1 then (x / 2 : ℂ) else 0)‖
      ≤ 12 * Real.sqrt x * Real.log x * Real.log ((q : ℝ) + 2) := by
  have hx0 : 0 < x := by linarith
  have hsq8 : Real.sqrt x ≤ 8 := by
    rw [show (8 : ℝ) = Real.sqrt 64 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx64
  have hsq0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hxs : x ≤ 8 * Real.sqrt x := by
    have := Real.mul_self_sqrt hx0.le
    nlinarith
  have hlx : 1 ≤ Real.log x := log_three_ge.trans (Real.log_le_log (by norm_num) hx)
  have hLq : 1 ≤ Real.log ((q : ℝ) + 2) :=
    log_three_ge.trans (Real.log_le_log (by norm_num) (by have := one_le_natCast q; linarith))
  have hS : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n *
      (1 - (n : ℂ) / x)‖ ≤ x * Real.log x := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ n * (1 - (n : ℂ) / x)‖ ≤ Real.log x := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
      have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp hn.2
      rw [norm_mul, norm_mul]
      have h1 : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ Real.log x := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by linarith) hnx)
      have h2 : ‖χ n‖ ≤ 1 := χ.norm_le_one _
      have h3 : ‖(1 : ℂ) - n / x‖ ≤ 1 := by
        have : (1 : ℂ) - n / x = ((1 - n / x : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have h4 : (n : ℝ) / x ≤ 1 := (div_le_one hx0).mpr hnx
        have h5 : 0 ≤ (n : ℝ) / x := by positivity
        constructor <;> linarith
      calc _ ≤ Real.log x * 1 * 1 := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : ((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ x := by
      rw [Nat.add_sub_cancel]; exact Nat.floor_le hx0.le
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have hA : ‖(if χ = 1 then (x / 2 : ℂ) else 0)‖ ≤ x / 2 := by
    split_ifs
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; simp
    · simp; linarith
  have hp1 : Real.sqrt x * Real.log x ≤ Real.sqrt x * Real.log x * Real.log ((q : ℝ) + 2) :=
    le_mul_of_one_le_right (by positivity) hLq
  have hp2 : Real.sqrt x ≤ Real.sqrt x * Real.log x := le_mul_of_one_le_right hsq0 hlx
  calc _ ≤ ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n *
        (1 - (n : ℂ) / x)‖ + ‖(if χ = 1 then (x / 2 : ℂ) else 0)‖ := norm_sub_le _ _
    _ ≤ x * Real.log x + x / 2 := add_le_add hS hA
    _ ≤ 8 * Real.sqrt x * Real.log x + 4 * Real.sqrt x := by nlinarith
    _ ≤ 12 * Real.sqrt x * Real.log x * Real.log ((q : ℝ) + 2) := by nlinarith

theorem exp_four_le : Real.exp 4 ≤ 64 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [Real.exp_one_pow]; norm_num
  rw [e]
  have : Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ h0.le h.le 4
  linarith [show (2.7182818286 : ℝ) ^ 4 ≤ 64 by norm_num]

end Explicit

open ArithmeticFunction Classical in
theorem cesaro_bound_GRH :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → GRHFor χ →
      ∀ x : ℝ, 3 ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n * (1 - (n : ℂ) / x))
            - (if χ = 1 then (x / 2 : ℂ) else 0)‖
          ≤ C * Real.sqrt x * Real.log x * Real.log ((q : ℝ) + 2) := by
  obtain ⟨C, hC, hL⟩ := Explicit.large_x
  refine ⟨C + 12, by positivity, fun q _ χ hχ hG x hx => ?_⟩
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hLq : 0 ≤ Real.log ((q : ℝ) + 2) :=
    Real.log_nonneg (by have := LGrowth.one_le_natCast q; linarith)
  have hpos : 0 ≤ Real.sqrt x * Real.log x * Real.log ((q : ℝ) + 2) := by positivity
  rcases le_or_gt (Real.exp 4) x with h | h
  · calc _ ≤ C * Real.sqrt x * Real.log x * Real.log ((q : ℝ) + 2) := hL q χ hχ hG x h
      _ ≤ (C + 12) * Real.sqrt x * Real.log x * Real.log ((q : ℝ) + 2) := by nlinarith
  · calc _ ≤ 12 * Real.sqrt x * Real.log x * Real.log ((q : ℝ) + 2) :=
          Explicit.small_x χ hx (h.le.trans Explicit.exp_four_le)
      _ ≤ (C + 12) * Real.sqrt x * Real.log x * Real.log ((q : ℝ) + 2) := by nlinarith

#print axioms cesaro_bound_GRH


/-! # Milestone 4: Ankeny–Bach and Miller under GRH

Main results: `prime_outside_subgroup_GRH`, `miller_GRH`, `prime_strongProbablePrime`.

Route for `prime_outside_subgroup_GRH` (namespace `Ankeny`).  Let `H < (ℤ/q)ˣ` be proper and
suppose every prime `p ≤ X`, `p ∤ q`, lies in `H`.  Pick a Dirichlet character `ψ` mod `q`,
trivial on `H` but `ψ ≠ 1` (`Ankeny.exists_char`, via
`CommGroup.forall_monoidHom_apply_eq_one_iff`), and let `χ*` be its primitive character
(`χ* ≠ 1`, conductor `≤ q`).  On every `n ≤ X` coprime to `q` with `Λ(n) ≠ 0`,
`χ*(n) = ψ(n) = 1 = 𝟙(n)`, where `𝟙` is the (primitive) character mod `1`.  Hence the Cesàro sums
of `χ*` and `𝟙` differ by at most `2 ∑_{n ≤ X, (n,q) > 1} Λ(n) ≤ 2 log q · log₂ X`
(`Ankeny.sum_compare`, `Ankeny.bad_sum_le`).  `cesaro_bound_GRH` for both gives
`X/2 ≤ (2C+4) √X log X log (q+2)` (`Ankeny.real_step`), i.e. `√X ≤ K log X log (q+2)`
(`Ankeny.core`), which fails at `X = (20K+1)^4 (log q · log (log q + 2) + 1)^2`
(`Ankeny.final_ineq`).

Route for `miller_GRH` (namespace `Miller`).  For odd composite `n`, `n - 1 = 2^s d`, let `j < s`
be maximal with some unit `b`, `b^(2^j d) = -1` (`j = 0` works with `b = -1`).  Every strong
probable prime base lies in `H = {u : u^(2^j d) = ±1}` (`Miller.exists_subgroup`), and `H` is
proper: if `p² ∣ n`, `1 + n/p` has `(1 + n/p)^(n-1) ≠ 1` (`Miller.exists_unit_of_sq_dvd`);
otherwise `n = p · c` with `(p, c) = 1`, `p, c > 2`, and the CRT unit `(b mod p, 1 mod c)` has
`u^(2^j d) ≠ ±1` (`Miller.exists_unit_crt`).  Then `prime_outside_subgroup_GRH` gives a small
prime base outside `H`.
-/

def GRHAll : Prop := ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ.IsPrimitive → GRHFor χ

namespace Ankeny

open ArithmeticFunction

theorem norm_one_sub_div_le {n : ℕ} {x : ℝ} (hx : 0 < x) (hnx : (n : ℝ) ≤ x) :
    ‖(1 : ℂ) - n / x‖ ≤ 1 := by
  have : (1 : ℂ) - n / x = ((1 - n / x : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h4 : (n : ℝ) / x ≤ 1 := (div_le_one hx).mpr hnx
  have h5 : 0 ≤ (n : ℝ) / x := by positivity
  constructor <;> linarith

open Classical in
theorem sum_compare (q N : ℕ) {x : ℝ} (hx : 0 < x) (hNx : (N : ℝ) ≤ x) (c₁ c₂ : ℕ → ℂ)
    (h₁ : ∀ n, ‖c₁ n‖ ≤ 1) (h₂ : ∀ n, ‖c₂ n‖ ≤ 1)
    (heq : ∀ n ∈ Finset.Icc 1 N, vonMangoldt n ≠ 0 → n.Coprime q → c₁ n = c₂ n) :
    ‖(∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * c₁ n * (1 - (n : ℂ) / x)) -
      ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * c₂ n * (1 - (n : ℂ) / x)‖ ≤
      2 * ∑ n ∈ Finset.Icc 1 N with ¬ n.Coprime q, vonMangoldt n := by
  rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans hNx
  have hΛ : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have key : (vonMangoldt n : ℂ) * c₁ n * (1 - (n : ℂ) / x) -
      (vonMangoldt n : ℂ) * c₂ n * (1 - (n : ℂ) / x) =
      (vonMangoldt n : ℂ) * (c₁ n - c₂ n) * (1 - (n : ℂ) / x) := by ring
  rw [key]
  split_ifs with hc
  · by_cases h0 : vonMangoldt n = 0
    · simp [h0]
    · rw [heq n hn h0 hc, sub_self]; simp
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ]
    have h3 := norm_one_sub_div_le hx hnx
    have h4 : ‖c₁ n - c₂ n‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [h₁ n, h₂ n])
    calc vonMangoldt n * ‖c₁ n - c₂ n‖ * ‖(1:ℂ) - n / x‖ ≤ vonMangoldt n * 2 * 1 := by gcongr
      _ = 2 * vonMangoldt n := by ring

theorem bad_sum_le (q N : ℕ) (hq : q ≠ 0) :
    ∑ n ∈ Finset.Icc 1 N with ¬ n.Coprime q, vonMangoldt n ≤ Real.log q * Nat.log 2 N := by
  classical
  set Bad := ((Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q)).filter IsPrimePow with hBad
  have h1 : ∑ n ∈ Finset.Icc 1 N with ¬ n.Coprime q, vonMangoldt n =
      ∑ n ∈ Bad, vonMangoldt n :=
    (Finset.sum_filter_of_ne fun n _ h => vonMangoldt_ne_zero_iff.mp h).symm
  let f : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac)
  have hinj : Set.InjOn f Bad := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    simp only [f, Prod.mk.injEq] at hab
    calc a = a.minFac ^ a.factorization a.minFac := ha'.minFac_pow_factorization_eq.symm
      _ = b.minFac ^ b.factorization b.minFac := by rw [hab.2, hab.1]
      _ = b := hb'.minFac_pow_factorization_eq
  have hsub : Bad.image f ⊆ q.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 N) := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hn1, hpp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, hcop⟩ := Finset.mem_filter.mp hn1
    have hnI' := Finset.mem_Icc.mp hnI
    have hn0 : n ≠ 0 := by omega
    have hp : n.minFac.Prime := Nat.minFac_prime hpp.ne_one
    have hk : 0 < n.factorization n.minFac := hp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)
    have hpq : n.minFac ∣ q := by
      by_contra h
      apply hcop
      rw [← hpp.minFac_pow_factorization_eq]
      exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
    simp only [f, Finset.mem_product, Nat.mem_primeFactors, Finset.mem_Icc]
    refine ⟨⟨hp, hpq, hq⟩, hk, Nat.le_log_of_pow_le (by norm_num) ?_⟩
    calc 2 ^ n.factorization n.minFac ≤ n.minFac ^ n.factorization n.minFac :=
          Nat.pow_le_pow_left hp.two_le _
      _ = n := hpp.minFac_pow_factorization_eq
      _ ≤ N := hnI'.2
  have hΛ : ∀ n ∈ Bad, vonMangoldt n = Real.log ((f n).1 : ℝ) := by
    intro n hn
    simp [vonMangoldt_apply, (Finset.mem_filter.mp hn).2, f]
  have hprod : ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log q := by
    rw [← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero),
      ← Nat.cast_prod]
    refine Real.log_le_log (Nat.cast_pos.mpr (Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).pos)) ?_
    exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q))
  calc ∑ n ∈ Finset.Icc 1 N with ¬ n.Coprime q, vonMangoldt n = ∑ n ∈ Bad, vonMangoldt n := h1
    _ = ∑ n ∈ Bad, Real.log ((f n).1 : ℝ) := Finset.sum_congr rfl hΛ
    _ = ∑ y ∈ Bad.image f, Real.log (y.1 : ℝ) := (Finset.sum_image (f := fun y : ℕ × ℕ => Real.log (y.1 : ℝ)) hinj).symm
    _ ≤ ∑ y ∈ q.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 N), Real.log (y.1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => Real.log_natCast_nonneg _)
    _ = ∑ p ∈ q.primeFactors, (Nat.log 2 N : ℝ) * Real.log p := by
        rw [Finset.sum_product]; simp [Finset.sum_const, Nat.card_Icc]
    _ = (Nat.log 2 N : ℝ) * ∑ p ∈ q.primeFactors, Real.log p := by rw [Finset.mul_sum]
    _ ≤ (Nat.log 2 N : ℝ) * Real.log q := by gcongr
    _ = _ := by ring

theorem natLog_le (N : ℕ) (hN : N ≠ 0) : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
  have h' : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.pow_log_le_self 2 hN)
  push_cast at h'
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h'

theorem exists_char (q : ℕ) [NeZero q] (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ∀ u ∈ H, ψ (u : ZMod q) = 1 := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra h; push Not at h; exact hH (eq_top_iff.mpr fun g _ => h g)
  have := (CommGroup.forall_monoidHom_apply_eq_one_iff ℂ H g).not.mpr hg
  push Not at this
  obtain ⟨φ, hφH, hφg⟩ := this
  refine ⟨MulChar.ofUnitHom φ, ?_, fun u hu => ?_⟩
  · intro h1
    apply hφg
    have := congrArg (fun χ : DirichletCharacter ℂ q => χ (g : ZMod q)) h1
    simp only [MulChar.ofUnitHom_coe, MulChar.one_apply_coe] at this
    exact Units.ext this
  · rw [MulChar.ofUnitHom_coe, hφH u hu, Units.val_one]


/-- The real inequality closing the argument: `√X ≤ K log X log (q+2)` fails at
`X = (20K+1)^4 W^2`. -/
theorem final_ineq {K L : ℝ} (hK : 0 ≤ K) (hL : 1/2 ≤ L) :
    let a := 20 * K + 1
    let W := L * Real.log (L + 2) + 1
    ¬ (a ^ 2 * W ≤ K * (4 * Real.log a + 2 * Real.log W) * (L + 1)) := by
  intro a W h
  have ha1 : 1 ≤ a := by simp only [a]; linarith
  have hl2 : 1/2 ≤ Real.log (L + 2) := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log (L + 2) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hl2' : Real.log (L + 2) ≤ L + 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < L + 2 by linarith); linarith
  have hW1 : 1 ≤ W := by simp only [W]; nlinarith
  have hW0 : 0 < W := by linarith
  have hLW : L + 1 ≤ 2 * W := by simp only [W]; nlinarith
  have hWsq : W ≤ (L + 2) ^ 2 := by simp only [W]; nlinarith
  have hlogW : Real.log W ≤ 2 * Real.log (L + 2) := by
    have e : Real.log ((L + 2) ^ 2) = 2 * Real.log (L + 2) := by rw [Real.log_pow]; norm_num
    rw [← e]; exact Real.log_le_log hW0 hWsq
  have hlogW0 : 0 ≤ Real.log W := Real.log_nonneg hW1
  have h3W : (L + 1) * Real.log (L + 2) ≤ 3 * W := by simp only [W]; nlinarith
  have h6W : (L + 1) * Real.log W ≤ 6 * W := by nlinarith
  have hloga : Real.log a ≤ a := by
    have := Real.log_le_sub_one_of_pos (show 0 < a by linarith); linarith
  have hloga0 : 0 ≤ Real.log a := Real.log_nonneg ha1
  have h1 : Real.log a * (L + 1) ≤ a * (2 * W) :=
    mul_le_mul hloga hLW (by linarith) (by linarith)
  have h2 : K * (4 * Real.log a + 2 * Real.log W) * (L + 1) ≤ K * (8 * a * W + 12 * W) := by
    have : (4 * Real.log a + 2 * Real.log W) * (L + 1) ≤ 8 * a * W + 12 * W := by nlinarith
    calc K * (4 * Real.log a + 2 * Real.log W) * (L + 1)
        = K * ((4 * Real.log a + 2 * Real.log W) * (L + 1)) := by ring
      _ ≤ K * (8 * a * W + 12 * W) := mul_le_mul_of_nonneg_left this hK
  have h3 : K * (8 * a * W + 12 * W) ≤ 20 * K * a * W := by
    have : 8 * a * W + 12 * W ≤ 20 * a * W := by nlinarith
    nlinarith
  have h4 : 20 * K * a * W < a ^ 2 * W := by
    have : 20 * K < a := by simp only [a]; linarith
    have haW : 0 < a * W := by positivity
    nlinarith
  linarith

theorem real_step {C X L Λq Λ3 Λs n1 n2 n12 B M : ℝ} (hC : 0 < C) (hX3 : 3 ≤ X)
    (hL0 : 0 ≤ L) (hL : L ≤ Λq) (hM : M * Real.log 2 ≤ Real.log X) (hM0 : 0 ≤ M)
    (hB : B ≤ L * M) (h1 : n1 ≤ C * Real.sqrt X * Real.log X * Λ3) (h3 : Λ3 ≤ Λq)
    (h2 : n2 ≤ C * Real.sqrt X * Real.log X * Λs) (hs : Λs ≤ Λq) (h12 : n12 ≤ 2 * B)
    (htri : X / 2 ≤ n12 + n2 + n1) :
    Real.sqrt X ≤ (4 * C + 8) * Real.log X * Λq := by
  have hlog2 := Real.log_two_gt_d9
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hsx1 : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have hsx0 : 0 < Real.sqrt X := by linarith
  have hΛq0 : 0 ≤ Λq := hL0.trans hL
  have hMle : M ≤ 2 * Real.log X := by nlinarith
  have hB' : B ≤ 2 * L * Real.log X := by
    calc B ≤ L * M := hB
      _ ≤ L * (2 * Real.log X) := mul_le_mul_of_nonneg_left hMle hL0
      _ = _ := by ring
  have hCsl : 0 ≤ C * Real.sqrt X * Real.log X := by positivity
  have u1 : C * Real.sqrt X * Real.log X * Λ3 ≤ C * Real.sqrt X * Real.log X * Λq :=
    mul_le_mul_of_nonneg_left h3 hCsl
  have u2 : C * Real.sqrt X * Real.log X * Λs ≤ C * Real.sqrt X * Real.log X * Λq :=
    mul_le_mul_of_nonneg_left hs hCsl
  have u3 : 2 * L * Real.log X ≤ 2 * Real.sqrt X * Real.log X * Λq := by
    have : L ≤ Real.sqrt X * Λq := hL.trans (le_mul_of_one_le_left hΛq0 hsx1)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * Real.log X by positivity)
    linarith
  have hmain : X / 2 ≤ (2 * C + 4) * Real.sqrt X * Real.log X * Λq := by linarith
  have hXsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (by linarith)
  have h1 : Real.sqrt X * (Real.sqrt X / 2) ≤
      Real.sqrt X * ((2 * C + 4) * Real.log X * Λq) := by
    have : Real.sqrt X * (Real.sqrt X / 2) = X / 2 := by linear_combination hXsq / 2
    rw [this]; linarith
  have h2 := le_of_mul_le_mul_left h1 hsx0
  linarith

theorem norm_tri (S1 S2 : ℂ) {X : ℝ} (hX : 0 < X) :
    X / 2 ≤ ‖S1 - S2‖ + ‖S2‖ + ‖S1 - (X : ℂ) / 2‖ := by
  have e : ((X : ℂ) / 2) = (S1 - S2) + S2 - (S1 - (X : ℂ) / 2) := by ring
  have hn : ‖(X : ℂ) / 2‖ = X / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]; simp
  have t1 := norm_sub_le ((S1 - S2) + S2) (S1 - (X : ℂ) / 2)
  have t2 := norm_add_le (S1 - S2) S2
  rw [← e, hn] at t1
  linarith

open Classical in
theorem core (C : ℝ) (hC : 0 < C) (hces : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → GRHFor χ → ∀ x : ℝ, 3 ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n * (1 - (n : ℂ) / x))
            - (if χ = 1 then (x / 2 : ℂ) else 0)‖
          ≤ C * Real.sqrt x * Real.log x * Real.log ((q : ℝ) + 2))
    (q : ℕ) [NeZero q] (hq : 2 ≤ q) (H : Subgroup (ZMod q)ˣ) (hG : GRHAll) (hH : H ≠ ⊤)
    (X : ℝ) (hX3 : 3 ≤ X)
    (hcon : ∀ p : ℕ, p.Prime → (hpq : p.Coprime q) → (p : ℝ) ≤ X → ZMod.unitOfCoprime p hpq ∈ H) :
    Real.sqrt X ≤ (4 * C + 8) * Real.log X * Real.log ((q : ℝ) + 2) := by
  have hX0 : 0 < X := by linarith
  have hq1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  -- the character
  obtain ⟨ψ, hψ1, hψH⟩ := exists_char q H hH
  have : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have hprim : ψ.primitiveCharacter.IsPrimitive := ψ.primitiveCharacter_isPrimitive
  have hχs1 : ψ.primitiveCharacter ≠ 1 := by
    intro h
    apply hψ1
    rw [← ψ.changeLevel_primitiveCharacter]
    exact (changeLevel_eq_one_iff _).mpr h
  have hqs : (ψ.conductor : ℝ) ≤ q :=
    Nat.cast_le.mpr (Nat.le_of_dvd (by omega) ψ.conductor_dvd_level)
  have hprime_mem : ∀ p : ℕ, p.Prime → (hpq : p.Coprime q) → (p : ℝ) ≤ X →
      ψ (p : ZMod q) = 1 := by
    intro p hp hpq hpX
    have := hψH _ (hcon p hp hpq hpX)
    rwa [ZMod.coe_unitOfCoprime] at this
  have hNX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0.le
  have hval : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, vonMangoldt n ≠ 0 → n.Coprime q →
      (1 : DirichletCharacter ℂ 1) n = ψ.primitiveCharacter n := by
    intro n hn hΛ hcop
    have hpp := vonMangoldt_ne_zero_iff.mp hΛ
    have hp := Nat.minFac_prime hpp.ne_one
    have hpq : n.minFac.Coprime q := Nat.Coprime.coprime_dvd_left (Nat.minFac_dvd n) hcop
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hpX : (n.minFac : ℝ) ≤ X := by
      have : n.minFac ≤ ⌊X⌋₊ := (Nat.minFac_le (by omega)).trans (Finset.mem_Icc.mp hn).2
      exact (Nat.cast_le.mpr this).trans hNX
    have h1 : (1 : DirichletCharacter ℂ 1) n = 1 := MulChar.one_apply (isUnit_of_subsingleton _)
    have h2 : ψ.primitiveCharacter n = ψ n := by
      have := ψ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hcop)
      simpa using this
    rw [h1, h2, ← hpp.minFac_pow_factorization_eq, Nat.cast_pow, map_pow,
      hprime_mem _ hp hpq hpX, one_pow]
  -- the two Cesàro bounds and the comparison
  have hb1 := hces 1 (1 : DirichletCharacter ℂ 1) isPrimitive_one_level_one
    (hG 1 _ isPrimitive_one_level_one) X hX3
  rw [ite_eq_left rfl] at hb1
  have hb2 := hces ψ.conductor ψ.primitiveCharacter hprim (hG _ _ hprim) X hX3
  rw [ite_eq_right hχs1, sub_zero] at hb2
  have hcmp := sum_compare q ⌊X⌋₊ hX0 hNX (fun n => (1 : DirichletCharacter ℂ 1) n)
    (fun n => ψ.primitiveCharacter n) (fun n => DirichletCharacter.norm_le_one _ _)
    (fun n => DirichletCharacter.norm_le_one _ _) hval
  beta_reduce at hcmp
  have hB := bad_sum_le q ⌊X⌋₊ (by omega)
  have hN0 : ⌊X⌋₊ ≠ 0 := by
    have : 3 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX3)
    omega
  have hM := natLog_le ⌊X⌋₊ hN0
  have hlogN : Real.log ⌊X⌋₊ ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hN0) hNX
  refine real_step hC hX3 (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) (by linarith))
    (hM.trans hlogN) (Nat.cast_nonneg _) hB hb1 ?_ hb2 ?_ hcmp (norm_tri _ _ hX0)
  · exact Real.log_le_log (by norm_num) (by push_cast; linarith)
  · exact Real.log_le_log (by positivity) (by linarith)

open Classical in
theorem main (hces : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → GRHFor χ → ∀ x : ℝ, 3 ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n * (1 - (n : ℂ) / x))
            - (if χ = 1 then (x / 2 : ℂ) else 0)‖
          ≤ C * Real.sqrt x * Real.log x * Real.log ((q : ℝ) + 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (hq : 2 ≤ q) (H : Subgroup (ZMod q)ˣ), GRHAll → H ≠ ⊤ →
      ∃ (p : ℕ) (hp : p.Prime) (hpq : p.Coprime q), ZMod.unitOfCoprime p hpq ∉ H ∧
        (p : ℝ) ≤ C * (Real.log q * Real.log (Real.log q + 2) + 1) ^ 2 := by
  obtain ⟨C, hC, hces⟩ := hces
  refine ⟨(20 * (4 * C + 8) + 1) ^ 4, by positivity, fun q hq H hG hH => ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hL : 1 / 2 ≤ Real.log q := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
    linarith
  have hfin := final_ineq (K := 4 * C + 8) (L := Real.log q) (by linarith) hL
  simp only at hfin
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * C + 8 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 20 * K + 1 := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = Real.log q := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = L * Real.log (L + 2) + 1 := ⟨_, rfl⟩
  rw [← hK, ← ha, ← hLd, ← hW] at hfin
  rw [← hK, ← ha, ← hLd, ← hW]
  rw [← hLd] at hL
  have ha1 : 161 ≤ a := by rw [ha, hK]; linarith
  have hl2 : 0 ≤ Real.log (L + 2) := Real.log_nonneg (by linarith)
  have hW1 : 1 ≤ W := by
    have : 0 ≤ L * Real.log (L + 2) := mul_nonneg (by linarith) hl2
    rw [hW]; linarith
  have hX3 : 3 ≤ a ^ 4 * W ^ 2 := by
    have h1 : 1 ≤ W ^ 2 := one_le_pow₀ hW1
    have h2 : a ≤ a ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  by_contra hcon
  push Not at hcon
  have hsx := core C hC hces q hq H hG hH _ hX3 (fun p hp hpq hpX => by
    by_contra h; exact absurd (hcon p hp hpq h) (not_lt.mpr hpX))
  have hΛqL : Real.log ((q : ℝ) + 2) ≤ L + 1 := by
    have hq1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have : Real.log ((q : ℝ) + 2) ≤ Real.log (2 * q) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith), ← hLd] at this
    have := Real.log_two_lt_d9
    linarith
  have hsxa : Real.sqrt (a ^ 4 * W ^ 2) = a ^ 2 * W := by
    rw [show a ^ 4 * W ^ 2 = (a ^ 2 * W) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hlXa : Real.log (a ^ 4 * W ^ 2) = 4 * Real.log a + 2 * Real.log W := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  rw [hsxa, hlXa, ← hK] at hsx
  apply hfin
  refine hsx.trans (mul_le_mul_of_nonneg_left hΛqL ?_)
  have : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have : 0 ≤ Real.log W := Real.log_nonneg hW1
  rw [hK]; positivity

end Ankeny

/-- Ankeny–Bach type: under GRH every proper subgroup of (ℤ/q)ˣ misses a small prime. -/
theorem prime_outside_subgroup_GRH :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (hq : 2 ≤ q) (H : Subgroup (ZMod q)ˣ), GRHAll → H ≠ ⊤ →
      ∃ (p : ℕ) (hp : p.Prime) (hpq : p.Coprime q), ZMod.unitOfCoprime p hpq ∉ H ∧
        (p : ℝ) ≤ C * (Real.log q * Real.log (Real.log q + 2) + 1) ^ 2 :=
  Ankeny.main cesaro_bound_GRH

/-- n is a strong probable prime to base a (Miller–Rabin), writing n - 1 = 2^s · d with d odd. -/
def StrongProbablePrime (n a : ℕ) : Prop :=
  let s := (n - 1).factorization 2
  let d := (n - 1) / 2 ^ s
  (a : ZMod n) ^ d = 1 ∨ ∃ r < s, (a : ZMod n) ^ (2 ^ r * d) = -1

namespace Miller

theorem units_pow_eq_one_iff {n : ℕ} (u : (ZMod n)ˣ) (k : ℕ) :
    u ^ k = 1 ↔ (u : ZMod n) ^ k = 1 := by
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]

theorem units_pow_eq_neg_one_iff {n : ℕ} (u : (ZMod n)ˣ) (k : ℕ) :
    u ^ k = -1 ↔ (u : ZMod n) ^ k = -1 := by
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

theorem prime_spp (p a : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) : StrongProbablePrime p a := by
  have := Fact.mk hp
  unfold StrongProbablePrime
  intro s d
  have hsd : 2 ^ s * d = p - 1 := Nat.ordProj_mul_ordCompl_eq_self (p - 1) 2
  have ha0 : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact ha
  have hferm : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have key : ∀ r, (a : ZMod p) ^ (2 ^ r * d) = 1 →
      (a : ZMod p) ^ d = 1 ∨ ∃ r' < r, (a : ZMod p) ^ (2 ^ r' * d) = -1 := by
    intro r
    induction r with
    | zero => intro h; left; simpa using h
    | succ r ih =>
      intro h
      have hsq : (a : ZMod p) ^ (2 ^ r * d) * (a : ZMod p) ^ (2 ^ r * d) = 1 := by
        rw [← pow_add, ← h]; congr 1; ring
      rcases mul_self_eq_one_iff.mp hsq with h1 | h1
      · rcases ih h1 with h2 | ⟨r', hr', h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨r', by omega, h2⟩
      · exact Or.inr ⟨r, by omega, h1⟩
  exact key s (by rw [hsd]; exact hferm)

/-- The subgroup `{u : u^m = ±1}`. -/
def pmSubgroup (n m : ℕ) : Subgroup (ZMod n)ˣ where
  carrier := {u | u ^ m = 1 ∨ u ^ m = -1}
  mul_mem' := by
    rintro u v (hu | hu) (hv | hv) <;> simp [mul_pow, hu, hv]
  one_mem' := by simp
  inv_mem' := by
    rintro u (hu | hu) <;> simp [inv_pow, hu]

theorem mem_pmSubgroup {n m : ℕ} {u : (ZMod n)ˣ} :
    u ∈ pmSubgroup n m ↔ u ^ m = 1 ∨ u ^ m = -1 := Iff.rfl

theorem exists_unit_of_sq_dvd {n p : ℕ} (hp : p.Prime) (hpn : p ^ 2 ∣ n) (hn : 0 < n) :
    ∃ v : (ZMod n)ˣ, v ^ (n - 1) ≠ 1 := by
  obtain ⟨c, hc⟩ := hpn
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc; omega
    · exact h
  obtain ⟨ε, hε⟩ : ∃ ε : ZMod n, ε = ((p * c : ℕ) : ZMod n) := ⟨_, rfl⟩
  have hε2 : ε * ε = 0 := by
    rw [hε, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨c, by rw [hc]; ring⟩
  have hpow : ∀ k : ℕ, (1 + ε) ^ k = 1 + (k : ZMod n) * ε := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih]; push_cast; linear_combination (k : ZMod n) * hε2
  refine ⟨Units.mkOfMulEqOne (1 + ε) (1 - ε) (by linear_combination -hε2), fun h => ?_⟩
  rw [units_pow_eq_one_iff, Units.val_mkOfMulEqOne, hpow, add_eq_left, hε, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at h
  have h' : p * (p * c) ∣ (n - 1) * (p * c) := by
    rw [show p * (p * c) = n by rw [hc]; ring]; exact h
  have h1 : p ∣ n - 1 := Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos hp.pos hc0) h'
  have h2 : p ∣ n := ⟨p * c, by rw [hc]; ring⟩
  have h3 : p ∣ n - (n - 1) := Nat.dvd_sub h2 h1
  rw [show n - (n - 1) = 1 by omega] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

theorem exists_unit_crt {n₁ n₂ : ℕ} (hco : n₁.Coprime n₂) (h1 : 2 < n₁) (h2 : 2 < n₂) (m : ℕ)
    (b : (ZMod (n₁ * n₂))ˣ) (hb : b ^ m = -1) :
    ∃ v : (ZMod (n₁ * n₂))ˣ, v ^ m ≠ 1 ∧ v ^ m ≠ -1 := by
  have : Fact (2 < n₁) := ⟨h1⟩
  have : Fact (2 < n₂) := ⟨h2⟩
  let e := ZMod.chineseRemainder hco
  have hb' : (b : ZMod (n₁ * n₂)) ^ m = -1 := (units_pow_eq_neg_one_iff b m).mp hb
  have heb : (e b).1 ^ m = -1 := by
    have := congrArg (fun z => (e z).1) hb'
    simpa [map_pow] using this
  let y : ZMod n₁ × ZMod n₂ := ((e b).1, 1)
  have hy : IsUnit y :=
    Prod.isUnit_iff.mpr ⟨(Prod.isUnit_iff.mp (b.isUnit.map e)).1, isUnit_one⟩
  have hv : IsUnit (e.symm y) := hy.map e.symm
  have hey : e ((e.symm y) ^ m) = ((e b).1 ^ m, 1) := by
    rw [map_pow, RingEquiv.apply_symm_apply]; exact Prod.ext (by simp [y]) (by simp [y])
  refine ⟨hv.unit, fun h => ?_, fun h => ?_⟩
  · rw [units_pow_eq_one_iff, IsUnit.unit_spec] at h
    rw [h, map_one, heb] at hey
    exact ZMod.neg_one_ne_one (congrArg Prod.fst hey).symm
  · rw [units_pow_eq_neg_one_iff, IsUnit.unit_spec] at h
    rw [h, map_neg, map_one] at hey
    exact ZMod.neg_one_ne_one (congrArg Prod.snd hey)

theorem exists_unit_crt' {n n₁ n₂ : ℕ} (hn : n = n₁ * n₂) (hco : n₁.Coprime n₂) (h1 : 2 < n₁)
    (h2 : 2 < n₂) (m : ℕ) (b : (ZMod n)ˣ) (hb : b ^ m = -1) :
    ∃ v : (ZMod n)ˣ, v ^ m ≠ 1 ∧ v ^ m ≠ -1 := by
  subst hn; exact exists_unit_crt hco h1 h2 m b hb

open Classical in
theorem exists_subgroup (n : ℕ) (h3 : 3 ≤ n) (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ ∧
      ∀ (a : ℕ) (hco : a.Coprime n), StrongProbablePrime n a → ZMod.unitOfCoprime a hco ∈ H := by
  obtain ⟨s, hs⟩ : ∃ s, s = (n - 1).factorization 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (n - 1) / 2 ^ s := ⟨_, rfl⟩
  have hsd : 2 ^ s * d = n - 1 := by
    rw [hd, hs]; exact Nat.ordProj_mul_ordCompl_eq_self (n - 1) 2
  have hdodd : ¬ 2 ∣ d := by rw [hd, hs]; exact Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hs1 : 1 ≤ s := by
    rw [hs]
    obtain ⟨k, hk⟩ := hodd
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) ⟨k, by omega⟩
  let P : ℕ → Prop := fun r => ∃ b : (ZMod n)ˣ, b ^ (2 ^ r * d) = -1
  have hP0 : P 0 := ⟨-1, by
    rw [pow_zero, one_mul]
    exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))⟩
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.findGreatest P (s - 1) := ⟨_, rfl⟩
  have hjP : P j := hj ▸ Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hjs : j < s := by have := Nat.findGreatest_le (P := P) (s - 1); omega
  have hjmax : ∀ r, r < s → P r → r ≤ j := fun r hr hPr => hj ▸ Nat.le_findGreatest (by omega) hPr
  obtain ⟨b, hb⟩ := hjP
  refine ⟨pmSubgroup n (2 ^ j * d), ?_, ?_⟩
  · obtain ⟨v, hv1, hv2⟩ : ∃ v : (ZMod n)ˣ, v ^ (2 ^ j * d) ≠ 1 ∧ v ^ (2 ^ j * d) ≠ -1 := by
      by_cases hsq : ∃ p, p.Prime ∧ p ^ 2 ∣ n
      · obtain ⟨p, hp, hpn⟩ := hsq
        obtain ⟨v, hv⟩ := exists_unit_of_sq_dvd hp hpn (by omega)
        have hexp : n - 1 = 2 ^ j * d * 2 ^ (s - j) := by
          have : 2 ^ s = 2 ^ j * 2 ^ (s - j) := by rw [← pow_add]; congr 1; omega
          rw [← hsd, this]; ring
        have hev : _root_.Even (2 ^ (s - j)) := Nat.even_pow.mpr ⟨even_two, by omega⟩
        refine ⟨v, fun h => hv ?_, fun h => hv ?_⟩
        · rw [hexp, pow_mul, h, one_pow]
        · rw [hexp, pow_mul, h, hev.neg_one_pow]
      · push Not at hsq
        obtain ⟨p, hpd⟩ : ∃ p, p = n.minFac := ⟨_, rfl⟩
        have hp : p.Prime := hpd ▸ Nat.minFac_prime (by omega)
        obtain ⟨c, hc⟩ : p ∣ n := hpd ▸ Nat.minFac_dvd n
        have hcop : p.Coprime c := (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hpc => by
          obtain ⟨t, ht⟩ := hpc
          exact hsq p hp ⟨t, by rw [hc, ht]; ring⟩
        have hnodd : ¬ 2 ∣ n := by
          obtain ⟨k, hk⟩ := hodd; omega
        have hp2 : 2 < p := by
          have := hp.two_le
          rcases this.lt_or_eq with h | h
          · exact h
          · exact absurd ⟨c, by rw [hc, ← h]⟩ hnodd
        have hc2 : 2 < c := by
          have hc0 : c ≠ 0 := by rintro rfl; omega
          have hc1 : c ≠ 1 := by rintro rfl; rw [mul_one] at hc; exact hnp (hc ▸ hp)
          have hc2' : c ≠ 2 := by rintro rfl; exact hnodd ⟨p, by rw [hc]; ring⟩
          omega
        exact exists_unit_crt' hc hcop hp2 hc2 _ b hb
    intro htop
    have hvmem : v ∈ pmSubgroup n (2 ^ j * d) := htop ▸ Subgroup.mem_top v
    rcases mem_pmSubgroup.mp hvmem with h | h
    · exact hv1 h
    · exact hv2 h
  · intro a hco hspp
    dsimp only [StrongProbablePrime] at hspp
    rw [← hs, ← hd] at hspp
    set u := ZMod.unitOfCoprime a hco with hu
    have hua : (u : ZMod n) = a := ZMod.coe_unitOfCoprime a hco
    rw [mem_pmSubgroup]
    rcases hspp with h | ⟨r, hr, h⟩
    · left
      rw [units_pow_eq_one_iff, hua, mul_comm, pow_mul, h, one_pow]
    · have hrP : P r := ⟨u, (units_pow_eq_neg_one_iff u _).mpr (by rw [hua]; exact h)⟩
      have hrj := hjmax r hr hrP
      obtain ⟨t, rfl⟩ : ∃ t, j = r + t := ⟨j - r, by omega⟩
      have he : 2 ^ (r + t) * d = 2 ^ r * d * 2 ^ t := by rw [pow_add]; ring
      rcases Nat.eq_zero_or_pos t with ht | ht
      · right
        rw [ht, add_zero, units_pow_eq_neg_one_iff, hua]; exact h
      · left
        rw [he, units_pow_eq_one_iff, hua, pow_mul, h]
        exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).neg_one_pow

end Miller

/-- Miller's theorem under GRH: every odd composite n has a small Miller–Rabin witness. -/
theorem miller_GRH :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, GRHAll → 3 ≤ n → Odd n → ¬ n.Prime →
      ∃ a : ℕ, 1 ≤ a ∧ (a : ℝ) ≤ C * (Real.log n * Real.log (Real.log n + 2) + 1) ^ 2 ∧
        ¬ StrongProbablePrime n a := by
  obtain ⟨C, hC, hP⟩ := prime_outside_subgroup_GRH
  refine ⟨C, hC, fun n hG h3 hodd hnp => ?_⟩
  obtain ⟨H, hH, hmem⟩ := Miller.exists_subgroup n h3 hodd hnp
  obtain ⟨p, hp, hpq, hpH, hpb⟩ := hP n (by omega) H hG hH
  exact ⟨p, hp.one_lt.le, hpb, fun hspp => hpH (hmem p hpq hspp)⟩

/-- Converse (no GRH needed): an odd prime is a strong probable prime to every base it doesn't divide. -/
theorem prime_strongProbablePrime (p a : ℕ) (hp : p.Prime) (hodd : Odd p) (ha : ¬ p ∣ a) :
    StrongProbablePrime p a :=
  Miller.prime_spp p a hp ha

#print axioms prime_outside_subgroup_GRH
#print axioms miller_GRH
#print axioms prime_strongProbablePrime
