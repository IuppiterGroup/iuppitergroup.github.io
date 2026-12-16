-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import Mathlib

/-!
# Liouville's theorem and Poincare recurrence for Hamiltonian systems

Proofs of the statements fixed in `Physics/Spec/LiouvilleSpec.lean` (definitions and statements
copied verbatim). Phase space is `(Fin n → ℝ) × (Fin n → ℝ)` with Lebesgue measure `volume`.

Proof outline.
* Flow property `φ (s + t) = φ s ∘ φ t` from uniqueness of ODE solutions; hence `φ t` is a
  bijection with inverse `φ (-t)`.
* Differentiability in the initial point (`LiouvilleAux.hasFDerivAt_flow`): the solution `D` of
  the variational equation `D' = DX(φ s z) ∘ D`, `D 0 = id` (from Picard-Lindelöf on a short
  time interval) is the derivative of `φ t` at `z`; the remainder is controlled by Gronwall's
  inequality and uniform differentiability of `X` near the compact trajectory segment.
* `DX` is infinitesimally symplectic (symmetry of second derivatives of `H`), so `D t` preserves
  the symplectic form `ω` and therefore `|det (D t)| = 1` (`LiouvilleAux.abs_det_eq_one_of_symp`).
* Change of variables gives measure preservation for `0 ≤ t ≤ tstep K`; the reversed flow
  `s ↦ φ (-s)` (flow of `-X`) handles small negative times, and `φ t = (φ (t / N))^[N]` all times.
* Global existence: uniform-time local Picard-Lindelöf solutions, glued by Mathlib's uniform time
  lemma for integral curves (`exists_isMIntegralCurve_of_isMIntegralCurveOn`).
* Poincare recurrence: energy is conserved, so `φ τ` preserves the finite measure
  `volume.restrict {H ≤ E₀}`; apply `Conservative.ae_frequently_mem_of_mem_nhds`.
-/

open MeasureTheory Filter Topology

namespace Physics

/-- Phase space for `n` degrees of freedom: (positions, momenta). -/
abbrev PhaseSpace (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- Hamilton's vector field `(∂H/∂p, -∂H/∂q)`. -/
noncomputable def hamiltonVectorField {n : ℕ} (H : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    PhaseSpace n :=
  (fun i => fderiv ℝ H z (0, Pi.single i 1), fun i => -fderiv ℝ H z (Pi.single i 1, 0))

/-- `φ` is a flow of Hamilton's equations: `φ 0 = id` and every `t ↦ φ t z` solves
`dz/dt = X_H(z)`. -/
def IsHamiltonianFlow {n : ℕ} (H : PhaseSpace n → ℝ) (φ : ℝ → PhaseSpace n → PhaseSpace n) :
    Prop :=
  (∀ z, φ 0 z = z) ∧ ∀ z t, HasDerivAt (fun s => φ s z) (hamiltonVectorField H (φ t z)) t

namespace LiouvilleAux

open Set Metric
open scoped Manifold

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Flow property, from uniqueness of solutions. -/
lemma flow_add {X : E → E} {K : NNReal} (hK : LipschitzWith K X) {φ : ℝ → E → E}
    (hφ : ∀ z t, HasDerivAt (fun s => φ s z) (X (φ t z)) t) (hφ0 : ∀ z, φ 0 z = z)
    (s t : ℝ) (z : E) : φ (s + t) z = φ s (φ t z) := by
  have := ODE_solution_unique_univ (v := fun _ => X) (s := fun _ => univ) (K := K) (t₀ := 0)
    (f := fun s => φ (s + t) z) (g := fun s => φ s (φ t z))
    (fun _ => hK.lipschitzOnWith)
    (fun s => ⟨HasDerivAt.comp_add_const s t (hφ z (s + t)), trivial⟩)
    (fun s => ⟨hφ (φ t z) s, trivial⟩)
    (by simp [hφ0])
  exact congrFun this s

lemma flow_neg_hasDerivAt {X : E → E} {φ : ℝ → E → E}
    (hφ : ∀ z t, HasDerivAt (fun s => φ s z) (X (φ t z)) t) (z : E) (t : ℝ) :
    HasDerivAt (fun s => φ (-s) z) (-X (φ (-t) z)) t := by
  have := HasDerivAt.scomp t (hφ z (-t)) (hasDerivAt_neg t)
  rw [neg_one_smul] at this
  exact this

/-- Time step used for the small-time argument. -/
noncomputable def tstep (K : NNReal) : ℝ := 1 / (2 * K + 1)

lemma tstep_pos (K : NNReal) : 0 < tstep K := by unfold tstep; positivity

/-- Local existence for the variational equation `D' = A(s) ∘ D`, `D 0 = id`, on `[0, tstep K]`. -/
lemma exists_variational [CompleteSpace E] (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (K : NNReal)
    (hAK : ∀ s, ‖A s‖ ≤ K) :
    ∃ D : ℝ → E →L[ℝ] E, D 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ s ∈ Icc 0 (tstep K), HasDerivWithinAt D ((A s).comp (D s)) (Icc 0 (tstep K)) s := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) (tstep K) := ⟨le_rfl, (tstep_pos K).le⟩
  have hPL : IsPicardLindelof (fun s (M : E →L[ℝ] E) => (A s).comp M)
      (⟨0, h0⟩ : Icc (0:ℝ) (tstep K)) (ContinuousLinearMap.id ℝ E) 1 0 (2 * K) K := by
    refine ⟨fun s _ => ?_, fun M _ => ?_, fun s _ M hM => ?_, ?_⟩
    · apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro M M'
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hAK s) (norm_nonneg _))
    · exact (hA.clm_comp continuous_const).continuousOn
    · have hM' : ‖M‖ ≤ 2 := by
        have h1 : ‖M - ContinuousLinearMap.id ℝ E‖ ≤ 1 := by
          simpa [mem_closedBall, dist_eq_norm] using hM
        have h2 := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
        calc ‖M‖ = ‖(M - ContinuousLinearMap.id ℝ E) + ContinuousLinearMap.id ℝ E‖ := by simp
          _ ≤ ‖M - ContinuousLinearMap.id ℝ E‖ + ‖ContinuousLinearMap.id ℝ E‖ := norm_add_le _ _
          _ ≤ 2 := by linarith
      calc ‖(A s).comp M‖ ≤ ‖A s‖ * ‖M‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ K * 2 := mul_le_mul (hAK s) hM' (norm_nonneg _) K.2
        _ = ((2 * K : NNReal) : ℝ) := by push_cast; ring
    · show ((2 * K : NNReal) : ℝ) * max (tstep K - 0) (0 - 0) ≤ ((1 : NNReal) : ℝ) - ((0 : NNReal) : ℝ)
      rw [sub_zero, sub_self, max_eq_left (tstep_pos K).le]
      push_cast
      unfold tstep
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
  obtain ⟨D, hD0, hD⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨D, hD0, hD⟩

/-- A `C¹` map is uniformly differentiable near a compact set. -/
lemma unif_diff [FiniteDimensional ℝ E] {X : E → E} (hX : ContDiff ℝ 1 X) {C : Set E}
    (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ C, ∀ y, ‖y - x‖ < δ →
      ‖X y - X x - fderiv ℝ X x (y - x)‖ ≤ ε * ‖y - x‖ := by
  have hC' : IsCompact (cthickening 1 C) := hC.cthickening
  have hcont : Continuous (fderiv ℝ X) := hX.continuous_fderiv one_ne_zero
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    (hC'.uniformContinuousOn_of_continuous hcont.continuousOn) ε hε
  refine ⟨min δ 1, by positivity, fun x hx y hy => ?_⟩
  have hdiff : ∀ ξ ∈ ball x (min δ 1), HasFDerivWithinAt X (fderiv ℝ X ξ) (ball x (min δ 1)) ξ :=
    fun ξ _ => ((hX.differentiable one_ne_zero) ξ).hasFDerivAt.hasFDerivWithinAt
  have hbound : ∀ ξ ∈ ball x (min δ 1), ‖fderiv ℝ X ξ - fderiv ℝ X x‖ ≤ ε := by
    intro ξ hξ
    have hξ' : dist ξ x < min δ 1 := hξ
    have h1 : ξ ∈ cthickening 1 C :=
      mem_cthickening_of_dist_le ξ x 1 C hx (by linarith [min_le_right δ 1])
    have h2 : x ∈ cthickening 1 C := self_subset_cthickening C hx
    rw [← dist_eq_norm]
    exact (hδ' ξ h1 x h2 (lt_of_lt_of_le hξ' (min_le_left _ _))).le
  exact (convex_ball x (min δ 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le' hdiff hbound
    (mem_ball_self (by positivity)) (by rwa [mem_ball, dist_eq_norm])

lemma gronwallBound_zero_left (K e x : ℝ) :
    gronwallBound 0 K e x = e * gronwallBound 0 K 1 x := by
  unfold gronwallBound; split_ifs <;> ring

/-- Differentiability of the flow in the initial point, given a solution of the variational
equation along the trajectory. -/
lemma hasFDerivAt_flow [FiniteDimensional ℝ E] {X : E → E} (hX : ContDiff ℝ 1 X) {K : NNReal}
    (hK : LipschitzWith K X) {φ : ℝ → E → E} (hφ0 : ∀ z, φ 0 z = z)
    (hφ : ∀ z t, HasDerivAt (fun s => φ s z) (X (φ t z)) t) (z : E) {t : ℝ} (ht : 0 ≤ t)
    {D : ℝ → E →L[ℝ] E} (hD0 : D 0 = ContinuousLinearMap.id ℝ E)
    (hDc : ContinuousOn D (Icc 0 t))
    (hD : ∀ s ∈ Ico 0 t, HasDerivWithinAt D ((fderiv ℝ X (φ s z)).comp (D s)) (Ici s) s) :
    HasFDerivAt (φ t) (D t) z := by
  have hcont : ∀ w, Continuous fun s => φ s w := fun w =>
    continuous_iff_continuousAt.2 fun s => (hφ w s).continuousAt
  have hAK : ∀ x, ‖fderiv ℝ X x‖ ≤ K := fun x => norm_fderiv_le_of_lipschitz ℝ hK
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set C1 := Real.exp (K * t) with hC1
  have hC1pos : 0 < C1 := Real.exp_pos _
  set G := gronwallBound 0 K 1 t
  set ε := c / (C1 * (|G| + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hcomp : IsCompact ((fun s => φ s z) '' Icc 0 t) := isCompact_Icc.image (hcont z)
  obtain ⟨δ, hδ, hud⟩ := unif_diff hX hcomp hε
  have hball : ball (0:E) (δ / C1) ∈ 𝓝 (0:E) := ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with v hv
  rw [mem_ball_zero_iff] at hv
  have htraj : ∀ s ∈ Icc 0 t, ‖φ s (z + v) - φ s z‖ ≤ ‖v‖ * C1 := by
    intro s hs
    have := dist_le_of_trajectories_ODE (v := fun _ => X) (K := K) (fun _ => hK)
      (hcont (z + v)).continuousOn (fun s _ => (hφ (z + v) s).hasDerivWithinAt)
      (hcont z).continuousOn (fun s _ => (hφ z s).hasDerivWithinAt)
      (δ := ‖v‖) (by simp [hφ0, dist_eq_norm]) s hs
    rw [dist_eq_norm] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2]) K.2)
  set r : ℝ → E := fun s => φ s (z + v) - φ s z - D s v with hr
  have hr0 : r 0 = 0 := by simp [hr, hφ0, hD0]
  have hrc : ContinuousOn r (Icc 0 t) :=
    ((hcont (z + v)).continuousOn.sub (hcont z).continuousOn).sub
      (hDc.clm_apply continuousOn_const)
  have hr' : ∀ s ∈ Ico 0 t, HasDerivWithinAt r
      (X (φ s (z + v)) - X (φ s z) - fderiv ℝ X (φ s z) (D s v)) (Ici s) s := by
    intro s hs
    have h3 := (hD s hs).clm_apply (hasDerivWithinAt_const s (Ici s) v)
    simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply] at h3
    exact ((hφ (z + v) s).hasDerivWithinAt.sub (hφ z s).hasDerivWithinAt).sub h3
  have hbound : ∀ s ∈ Ico 0 t,
      ‖X (φ s (z + v)) - X (φ s z) - fderiv ℝ X (φ s z) (D s v)‖ ≤
        K * ‖r s‖ + ε * C1 * ‖v‖ := by
    intro s hs
    have hs' : s ∈ Icc 0 t := Ico_subset_Icc_self hs
    have hy := htraj s hs'
    have hlt : ‖φ s (z + v) - φ s z‖ < δ := by
      calc _ ≤ ‖v‖ * C1 := hy
        _ < δ / C1 * C1 := by gcongr
        _ = δ := by field_simp
    have h1 := hud (φ s z) (mem_image_of_mem _ hs') (φ s (z + v)) hlt
    have heq : X (φ s (z + v)) - X (φ s z) - fderiv ℝ X (φ s z) (D s v) =
        (X (φ s (z + v)) - X (φ s z) - fderiv ℝ X (φ s z) (φ s (z + v) - φ s z)) +
          fderiv ℝ X (φ s z) (r s) := by
      simp only [hr, map_sub]; abel
    rw [heq]
    calc _ ≤ ‖X (φ s (z + v)) - X (φ s z) - fderiv ℝ X (φ s z) (φ s (z + v) - φ s z)‖ +
          ‖fderiv ℝ X (φ s z) (r s)‖ := norm_add_le _ _
      _ ≤ ε * (‖v‖ * C1) + K * ‖r s‖ := by
          gcongr
          · exact h1.trans (by gcongr)
          · exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hAK _) (norm_nonneg _))
      _ = K * ‖r s‖ + ε * C1 * ‖v‖ := by ring
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) hrc hr' (by simp [hr0]) hbound t
    ⟨ht, le_rfl⟩
  rw [sub_zero, gronwallBound_zero_left] at hgr
  calc ‖φ t (z + v) - φ t z - D t v‖ = ‖r t‖ := rfl
    _ ≤ ε * C1 * ‖v‖ * G := hgr
    _ ≤ ε * C1 * ‖v‖ * (|G| + 1) := by gcongr; linarith [le_abs_self G]
    _ = c * ‖v‖ := by rw [hε_def]; field_simp

end General


section Symplectic

/-- The symplectic form `ω((q,p),(q',p')) = Σ qᵢ p'ᵢ - pᵢ q'ᵢ` as a continuous bilinear map. -/
noncomputable def symp (n : ℕ) : PhaseSpace n →L[ℝ] PhaseSpace n →L[ℝ] ℝ :=
  ∑ i : Fin n,
    ((((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))) -
    (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)).smulRight
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))) :
      PhaseSpace n →L[ℝ] PhaseSpace n →L[ℝ] ℝ)

lemma symp_apply {n : ℕ} (a b : PhaseSpace n) :
    symp n a b = ∑ i, (a.1 i * b.2 i - a.2 i * b.1 i) := by
  simp [symp]

lemma symp_anti {n : ℕ} (a b : PhaseSpace n) : symp n a b = - symp n b a := by
  rw [symp_apply, symp_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The linear map sending a covector `f` to its Hamiltonian vector. -/
noncomputable def hamL (n : ℕ) : (PhaseSpace n →L[ℝ] ℝ) →L[ℝ] PhaseSpace n :=
  (ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.apply ℝ ℝ ((0 : Fin n → ℝ), (Pi.single i 1 : Fin n → ℝ))).prod
    (ContinuousLinearMap.pi fun i =>
      -ContinuousLinearMap.apply ℝ ℝ ((Pi.single i 1 : Fin n → ℝ), (0 : Fin n → ℝ)))

lemma hamL_apply {n : ℕ} (f : PhaseSpace n →L[ℝ] ℝ) :
    hamL n f = (fun i => f (0, Pi.single i 1), fun i => -f (Pi.single i 1, 0)) := rfl

lemma hamiltonVectorField_eq {n : ℕ} (H : PhaseSpace n → ℝ) :
    hamiltonVectorField H = fun z => hamL n (fderiv ℝ H z) := rfl

lemma symp_hamL {n : ℕ} (f : PhaseSpace n →L[ℝ] ℝ) (b : PhaseSpace n) :
    symp n (hamL n f) b = f b := by
  classical
  have hb : b = (b.1, 0) + (0, b.2) := by simp
  have hs : ∀ i : Fin n, (Pi.single i (1:ℝ) : Fin n → ℝ) = fun j => if i = j then 1 else 0 := by
    intro i; funext j; simp [Pi.single_apply, eq_comm]
  have h1 : ∀ x : Fin n → ℝ, f (x, 0) = ∑ i, x i * f (Pi.single i 1, 0) := by
    intro x
    have := LinearMap.pi_apply_eq_sum_univ ((f : PhaseSpace n →L[ℝ] ℝ).toLinearMap.comp
      (LinearMap.inl ℝ (Fin n → ℝ) (Fin n → ℝ))) x
    simpa [hs] using this
  have h2 : ∀ x : Fin n → ℝ, f (0, x) = ∑ i, x i * f (0, Pi.single i 1) := by
    intro x
    have := LinearMap.pi_apply_eq_sum_univ ((f : PhaseSpace n →L[ℝ] ℝ).toLinearMap.comp
      (LinearMap.inr ℝ (Fin n → ℝ) (Fin n → ℝ))) x
    simpa [hs] using this
  conv_rhs => rw [hb, map_add, h1, h2]
  rw [symp_apply, hamL_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only; ring

lemma hamL_self {n : ℕ} (f : PhaseSpace n →L[ℝ] ℝ) : f (hamL n f) = 0 := by
  have h := symp_anti (hamL n f) (hamL n f)
  rw [symp_hamL] at h
  linarith

end Symplectic

instance instIsAddHaarVolume (n : ℕ) : (volume : Measure (PhaseSpace n)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ))

/-- Along a solution of `D' = A ∘ D` with `A` infinitesimally symplectic, `D` preserves `ω`. -/
lemma symp_preserved {n : ℕ} {A : ℝ → PhaseSpace n →L[ℝ] PhaseSpace n}
    (hA : ∀ s a b, symp n (A s a) b + symp n a (A s b) = 0) {t : ℝ} (ht : 0 ≤ t)
    {D : ℝ → PhaseSpace n →L[ℝ] PhaseSpace n} (hD0 : D 0 = ContinuousLinearMap.id ℝ _)
    (hDc : ContinuousOn D (Icc 0 t))
    (hD : ∀ s ∈ Ico 0 t, HasDerivWithinAt D ((A s).comp (D s)) (Ici s) s) (u w : PhaseSpace n) :
    symp n (D t u) (D t w) = symp n u w := by
  have hc : ContinuousOn (fun s => symp n (D s u) (D s w)) (Icc 0 t) := by
    have h1 := hDc.clm_apply (continuousOn_const (c := u))
    have h2 := hDc.clm_apply (continuousOn_const (c := w))
    exact ((symp n).continuous.comp_continuousOn h1).clm_apply h2
  have hd : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun s => symp n (D s u) (D s w)) 0 (Ici s) s := by
    intro s hs
    have h1 := (hD s hs).clm_apply (hasDerivWithinAt_const s (Ici s) u)
    have h2 := (hD s hs).clm_apply (hasDerivWithinAt_const s (Ici s) w)
    simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply] at h1 h2
    have := (symp n).hasDerivWithinAt_of_bilinear h1 h2
    convert this using 1
    rw [add_comm]; exact (hA s _ _).symm
  have := constant_of_has_deriv_right_zero hc hd t ⟨ht, le_rfl⟩
  simpa [hD0] using this

/-- A linear map preserving the symplectic form has determinant `±1`. -/
lemma abs_det_eq_one_of_symp {n : ℕ} (D : PhaseSpace n →L[ℝ] PhaseSpace n)
    (hD : ∀ u w, symp n (D u) (D w) = symp n u w) : |D.det| = 1 := by
  classical
  let b : Module.Basis (Fin n ⊕ Fin n) ℝ (PhaseSpace n) :=
    (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))
  let B : PhaseSpace n →ₗ[ℝ] PhaseSpace n →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (symp n).toLinearMap
  have hB : ∀ u w, B u w = symp n u w := fun u w => rfl
  have hcomp : B.compl₁₂ (D : PhaseSpace n →ₗ[ℝ] PhaseSpace n) (D : PhaseSpace n →ₗ[ℝ] PhaseSpace n)
      = B := by
    refine LinearMap.ext fun u => LinearMap.ext fun w => ?_
    rw [LinearMap.compl₁₂_apply, hB, hB]
    exact hD u w
  have hsep : B.SeparatingLeft := by
    intro x hx
    have h1 : ∀ i, x.1 i = 0 := by
      intro i
      have := hx (0, Pi.single i 1)
      rw [hB, symp_apply] at this
      simpa [Pi.single_apply] using this
    have h2 : ∀ i, x.2 i = 0 := by
      intro i
      have := hx (Pi.single i 1, 0)
      rw [hB, symp_apply] at this
      simpa [Pi.single_apply] using this
    exact Prod.ext (funext fun i => by simp [h1]) (funext fun i => by simp [h2])
  have hne : (LinearMap.toMatrix₂ b b B).det ≠ 0 :=
    (LinearMap.separatingLeft_iff_det_ne_zero b).1 hsep
  have hmat := LinearMap.toMatrix₂_compl₁₂ b b b b B (D : PhaseSpace n →ₗ[ℝ] PhaseSpace n)
    (D : PhaseSpace n →ₗ[ℝ] PhaseSpace n)
  rw [hcomp] at hmat
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at hdet
  have hsq : LinearMap.det (D : PhaseSpace n →ₗ[ℝ] PhaseSpace n) ^ 2 = 1 := by
    have h' : (LinearMap.toMatrix₂ b b B).det * (LinearMap.det (D : PhaseSpace n →ₗ[ℝ] PhaseSpace n) ^ 2 - 1) = 0 := by
      linear_combination -hdet
    rcases mul_eq_zero.1 h' with h | h
    · exact absurd h hne
    · linarith
  have hD' : D.det = LinearMap.det (D : PhaseSpace n →ₗ[ℝ] PhaseSpace n) := rfl
  rw [hD']
  have h3 : (|LinearMap.det (D : PhaseSpace n →ₗ[ℝ] PhaseSpace n)| - 1) *
      (|LinearMap.det (D : PhaseSpace n →ₗ[ℝ] PhaseSpace n)| + 1) = 0 := by
    have := sq_abs (LinearMap.det (D : PhaseSpace n →ₗ[ℝ] PhaseSpace n))
    nlinarith
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · linarith [abs_nonneg (LinearMap.det (D : PhaseSpace n →ₗ[ℝ] PhaseSpace n))]

/-- Liouville for small nonnegative times, for any `C¹`, Lipschitz, infinitesimally symplectic
vector field. -/
lemma small_time {n : ℕ} {X : PhaseSpace n → PhaseSpace n} (hX : ContDiff ℝ 1 X) {K : NNReal}
    (hK : LipschitzWith K X)
    (hω : ∀ x a b, symp n (fderiv ℝ X x a) b + symp n a (fderiv ℝ X x b) = 0)
    {φ : ℝ → PhaseSpace n → PhaseSpace n} (hφ0 : ∀ z, φ 0 z = z)
    (hφ : ∀ z t, HasDerivAt (fun s => φ s z) (X (φ t z)) t) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ tstep K) :
    MeasurePreserving (φ t) volume volume := by
  have hderiv : ∀ z, ∃ D' : PhaseSpace n →L[ℝ] PhaseSpace n,
      HasFDerivAt (φ t) D' z ∧ |D'.det| = 1 := by
    intro z
    have hcz : Continuous fun s => φ s z :=
      continuous_iff_continuousAt.2 fun s => (hφ z s).continuousAt
    obtain ⟨D, hD0, hD⟩ := exists_variational (fun s => fderiv ℝ X (φ s z))
      ((hX.continuous_fderiv one_ne_zero).comp hcz) K
      (fun s => norm_fderiv_le_of_lipschitz ℝ hK)
    have hDc : ContinuousOn D (Icc 0 t) := fun s hs =>
      ((hD s ⟨hs.1, hs.2.trans ht⟩).continuousWithinAt).mono (Icc_subset_Icc le_rfl ht)
    have hD' : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt D ((fderiv ℝ X (φ s z)).comp (D s)) (Ici s) s :=
      fun s hs => (hD s ⟨hs.1, hs.2.le.trans ht⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2.trans_le ht⟩)
    exact ⟨D t, hasFDerivAt_flow hX hK hφ0 hφ z ht0 hD0 hDc hD',
      abs_det_eq_one_of_symp _ (symp_preserved (fun s => hω _) ht0 hD0 hDc hD')⟩
  choose D' hD' hdet using hderiv
  have hdiff : Differentiable ℝ (φ t) := fun z => (hD' z).differentiableAt
  have hmeas : Measurable (φ t) := hdiff.continuous.measurable
  have hinv1 : ∀ z, φ (-t) (φ t z) = z := fun z => by
    rw [← flow_add hK hφ hφ0, neg_add_cancel, hφ0]
  have hinv2 : ∀ z, φ t (φ (-t) z) = z := fun z => by
    rw [← flow_add hK hφ hφ0, add_neg_cancel, hφ0]
  have hinj : Function.Injective (φ t) := Function.LeftInverse.injective hinv1
  have hsurj : Function.Surjective (φ t) := Function.RightInverse.surjective hinv2
  refine ⟨hmeas, ?_⟩
  ext S hS
  rw [Measure.map_apply hmeas hS]
  have hS' : MeasurableSet (φ t ⁻¹' S) := hmeas hS
  have := lintegral_abs_det_fderiv_eq_addHaar_image volume hS'
    (fun x _ => (hD' x).hasFDerivWithinAt) hinj.injOn
  rw [Set.image_preimage_eq S hsurj] at this
  simp only [hdet, ENNReal.ofReal_one, setLIntegral_one] at this
  exact this

/-- Global existence of integral curves for a `C¹`, globally Lipschitz autonomous vector field. -/
lemma exists_global_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : E → E} (hX : ContDiff ℝ 1 X) {K : NNReal} (hK : LipschitzWith K X) :
    ∃ φ : ℝ → E → E, (∀ z, φ 0 z = z) ∧ ∀ z t, HasDerivAt (fun s => φ s z) (X (φ t z)) t := by
  set ε : ℝ := 1 / (2 * (K + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hloc : ∀ x : E, ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt γ (X (γ t)) (Icc (-ε) ε) t := by
    intro x
    have h0 : (0:ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
    set a : NNReal := ‖X x‖₊ + 1 with ha
    have hPL : IsPicardLindelof (fun _ => X) (⟨0, h0⟩ : Icc (-ε) ε) x a 0
        (‖X x‖₊ + K * a) K := by
      apply IsPicardLindelof.of_time_independent
      · intro y hy
        rw [mem_closedBall] at hy
        have h1 := hK.dist_le_mul y x
        rw [dist_eq_norm] at h1
        calc ‖X y‖ = ‖(X y - X x) + X x‖ := by rw [sub_add_cancel]
          _ ≤ ‖X y - X x‖ + ‖X x‖ := norm_add_le _ _
          _ ≤ K * dist y x + ‖X x‖ := by linarith
          _ ≤ K * a + ‖X x‖ := by gcongr
          _ = ((‖X x‖₊ + K * a : NNReal) : ℝ) := by push_cast; ring
      · exact hK.lipschitzOnWith
      · show ((‖X x‖₊ + K * a : NNReal) : ℝ) * max (ε - 0) (0 - -ε) ≤ (a : ℝ) - ((0 : NNReal) : ℝ)
        rw [sub_zero, sub_neg_eq_add, zero_add, max_self, ha]
        push_cast
        have hK0 : (0:ℝ) ≤ K := K.2
        have hm : (0:ℝ) ≤ ‖X x‖ := norm_nonneg _
        rw [hε_def, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith
    obtain ⟨γ, hγ0, hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨γ, hγ0, hγ⟩
  have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.2 hX
  have hloc' : ∀ x : E, ∃ γ : ℝ → E, γ 0 = x ∧
      IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ X (Ioo (-ε) ε) := by
    intro x
    obtain ⟨γ, hγ0, hγ⟩ := hloc x
    refine ⟨γ, hγ0, fun t ht => ?_⟩
    have h1 : HasDerivAt γ (X (γ t)) t :=
      (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 h1.hasDerivWithinAt.hasFDerivWithinAt
  choose γ hγ0 hγ using fun x => exists_isMIntegralCurve_of_isMIntegralCurveOn hv hε hloc' x
  refine ⟨fun t x => γ x t, hγ0, fun z t => ?_⟩
  exact hasDerivAt_iff_hasFDerivAt.2 (hasMFDerivAt_iff_hasFDerivAt.1 (hγ z t))

/-- Facts about `X_H` for a `C²` Hamiltonian: it is `C¹` and infinitesimally symplectic. -/
lemma hamiltonVectorField_facts {n : ℕ} {H : PhaseSpace n → ℝ} (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 1 (hamiltonVectorField H) ∧
      ∀ x a b, symp n (fderiv ℝ (hamiltonVectorField H) x a) b +
        symp n a (fderiv ℝ (hamiltonVectorField H) x b) = 0 := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  have hXe : hamiltonVectorField H = (hamL n) ∘ fderiv ℝ H := rfl
  refine ⟨by rw [hXe]; exact (hamL n).contDiff.comp hfd, fun x a b => ?_⟩
  have hfX : fderiv ℝ (hamiltonVectorField H) x = (hamL n).comp (fderiv ℝ (fderiv ℝ H) x) := by
    rw [hXe]
    exact ((hamL n).hasFDerivAt.comp x ((hfd.differentiable one_ne_zero) x).hasFDerivAt).fderiv
  have hsym := (hH.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp [minSmoothness_of_isRCLikeNormedField]) a b
  rw [hfX, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, symp_hamL,
    symp_anti a, symp_hamL]
  linarith

/-- Energy is conserved along a Hamiltonian flow. -/
lemma energy_conserved {n : ℕ} {H : PhaseSpace n → ℝ} (hH : ContDiff ℝ 2 H)
    {φ : ℝ → PhaseSpace n → PhaseSpace n} (hφ : IsHamiltonianFlow H φ) (s : ℝ) (z : PhaseSpace n) :
    H (φ s z) = H z := by
  have hd : ∀ u, HasDerivAt (fun s => H (φ s z)) 0 u := by
    intro u
    have h1 := ((hH.differentiable two_ne_zero) (φ u z)).hasFDerivAt.comp_hasDerivAt u (hφ.2 z u)
    have h2 : fderiv ℝ H (φ u z) (hamiltonVectorField H (φ u z)) = 0 := hamL_self _
    rw [h2] at h1
    exact h1
  have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s 0
  simpa [hφ.1] using this

end LiouvilleAux

open LiouvilleAux

/-- **Liouville's theorem.** For a `C²` Hamiltonian whose vector field is globally Lipschitz,
each time-`t` map of the Hamiltonian flow preserves phase-space volume. -/
theorem liouville {n : ℕ} (H : PhaseSpace n → ℝ) (hH : ContDiff ℝ 2 H) (K : NNReal)
    (hK : LipschitzWith K (hamiltonVectorField H)) (φ : ℝ → PhaseSpace n → PhaseSpace n)
    (hφ : IsHamiltonianFlow H φ) (t : ℝ) :
    MeasurePreserving (φ t) volume volume := by
  obtain ⟨hX, hω⟩ := hamiltonVectorField_facts hH
  set X := hamiltonVectorField H with hXdef
  -- the reversed flow `s ↦ φ (-s)` is the flow of `-X`
  have hK' : LipschitzWith K (fun y => -X y) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa [dist_neg_neg] using hK.dist_le_mul x y
  have hX' : ContDiff ℝ 1 (fun y => -X y) := hX.neg
  have hω' : ∀ x a b, symp n (fderiv ℝ (fun y => -X y) x a) b +
      symp n a (fderiv ℝ (fun y => -X y) x b) = 0 := by
    intro x a b
    rw [fderiv_fun_neg]
    simp only [neg_apply, map_neg]
    linarith [hω x a b]
  have hψ0 : ∀ z, φ (-0) z = z := fun z => by simp [hφ.1]
  have hsmall : ∀ s, |s| ≤ tstep K → MeasurePreserving (φ s) volume volume := by
    intro s hs
    rcases le_total 0 s with h | h
    · exact small_time hX hK hω hφ.1 hφ.2 h (le_of_abs_le hs)
    · have := small_time (φ := fun s z => φ (-s) z) hX' hK' hω' hψ0
        (flow_neg_hasDerivAt hφ.2) (neg_nonneg.2 h) (by rwa [abs_of_nonpos h] at hs)
      simpa using this
  obtain ⟨N, hN⟩ := exists_nat_gt (|t| / tstep K)
  have hNpos : (0:ℝ) < N := lt_of_le_of_lt (div_nonneg (abs_nonneg t) (tstep_pos K).le) hN
  have hs : |t / N| ≤ tstep K := by
    rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
    rw [div_lt_iff₀ (tstep_pos K)] at hN
    linarith
  have hit : ∀ k : ℕ, φ (k * (t / N)) = (φ (t / N))^[k] := by
    intro k
    induction k with
    | zero => funext z; simp [hφ.1]
    | succ k ih =>
      funext z
      rw [Function.iterate_succ_apply', ← ih, ← flow_add hK hφ.2 hφ.1]
      congr 1
      push_cast
      ring
  have hφt : φ t = (φ (t / N))^[N] := by rw [← hit, mul_div_cancel₀ t hNpos.ne']
  rw [hφt]
  exact (hsmall _ hs).iterate N

/-- The hypotheses are not vacuous: such a Hamiltonian has a flow. -/
theorem exists_hamiltonianFlow {n : ℕ} (H : PhaseSpace n → ℝ) (hH : ContDiff ℝ 2 H) (K : NNReal)
    (hK : LipschitzWith K (hamiltonVectorField H)) :
    ∃ φ : ℝ → PhaseSpace n → PhaseSpace n, IsHamiltonianFlow H φ :=
  exists_global_flow (hamiltonVectorField_facts hH).1 hK

/-- **Poincare recurrence for Hamiltonian systems.** If the energy region `{H ≤ E₀}` is bounded,
then for every time step `τ`, almost every state in it returns arbitrarily close to itself
infinitely often along the times `k τ`. -/
theorem poincare_recurrence {n : ℕ} (H : PhaseSpace n → ℝ) (hH : ContDiff ℝ 2 H) (K : NNReal)
    (hK : LipschitzWith K (hamiltonVectorField H)) (φ : ℝ → PhaseSpace n → PhaseSpace n)
    (hφ : IsHamiltonianFlow H φ) (E₀ : ℝ) (hbdd : Bornology.IsBounded {z | H z ≤ E₀}) (τ : ℝ) :
    ∀ᵐ z ∂volume, H z ≤ E₀ → ∀ U ∈ 𝓝 z, ∃ᶠ k : ℕ in atTop, φ (k * τ) z ∈ U := by
  set S := {z | H z ≤ E₀} with hS
  have hSm : MeasurableSet S := (isClosed_le hH.continuous continuous_const).measurableSet
  have hSfin : volume S ≠ ⊤ := hbdd.measure_lt_top.ne
  have hpre : φ τ ⁻¹' S = S := by
    ext z
    simp [hS, energy_conserved hH hφ]
  have hMP : MeasurePreserving (φ τ) (volume.restrict S) (volume.restrict S) := by
    have := (liouville H hH K hK φ hφ τ).restrict_preimage hSm
    rwa [hpre] at this
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSfin
  have hae := hMP.conservative.ae_frequently_mem_of_mem_nhds
  rw [ae_restrict_iff' hSm] at hae
  have hit : ∀ (k : ℕ) (z : PhaseSpace n), (φ τ)^[k] z = φ (k * τ) z := by
    intro k
    induction k with
    | zero => intro z; simp [hφ.1]
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', ih, ← flow_add hK hφ.2 hφ.1]
      congr 1
      push_cast
      ring
  filter_upwards [hae] with z hz hzS U hU
  simpa [hit] using hz hzS U hU

end Physics

#print axioms Physics.liouville
#print axioms Physics.exists_hamiltonianFlow
#print axioms Physics.poincare_recurrence
