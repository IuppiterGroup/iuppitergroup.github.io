-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import Mathlib

/-!
# Sundman's theorem on total collapse

Proofs of the statements fixed in `Physics/Spec/SundmanSpec.lean` (structure and statements
copied verbatim).

Proof outline for `sundman`, on the interval `(t₀, t₁)`:
* `I = Σ mᵢ ‖qᵢ‖²`, `J = Σ mᵢ ⟪qᵢ, vᵢ⟫`, `K = Σ mᵢ ‖vᵢ‖²` (twice the kinetic energy),
  `W = Σᵢ Σⱼ mᵢ mⱼ / ‖qᵢ - qⱼ‖` (twice the potential energy, diagonal terms are `0`) and
  `L = Σ mᵢ (qᵢₖ vᵢₗ - qᵢₗ vᵢₖ)`.
* `I' = 2 J`, `J' = K - W / 2` (Euler identity `Σ mᵢ ⟪qᵢ, aᵢ⟫ = -W / 2`), `(K - W)' = 0`
  (energy) and `L' = 0` (angular momentum): each identity reduces to a double sum that is
  antisymmetric in `(i, j)`.
* Sundman's inequality `L² ≤ I K` (componentwise bound and Cauchy-Schwarz).
* Under total collapse the center-of-mass condition forces the collision point to be `0`, so
  `I → 0⁺`, while `W → ∞`; hence `J' > 0` near `t₁`, and then `J < 0` near `t₁` (otherwise `I`
  would be nondecreasing near `t₁`).
* `G = -L² log I + 2 J² - (K - W) I` has `G' = 2 J (K - L² / I) ≤ 0`, so `G` is bounded above near
  `t₁`, while `G ≥ -L² log I - (K - W) I → ∞` unless `L = 0`.

`sundman_collapse_exists`: two unit masses at `± c (1 - t)^(2/3) e₁` with `c³ = 9/8`.
-/

namespace Physics

open Filter Topology

/-- Newtonian `N`-body motion on the time interval `(t₀, t₁)`: positive masses, no two bodies at
the same place, velocities, and Newton's law of gravitation. -/
structure IsNBodyMotion {ι : Type*} [Fintype ι] {d : ℕ} (m : ι → ℝ)
    (q v : ι → ℝ → EuclideanSpace ℝ (Fin d)) (t₀ t₁ : ℝ) : Prop where
  mass_pos : ∀ i, 0 < m i
  no_collision : ∀ t ∈ Set.Ioo t₀ t₁, ∀ i j, i ≠ j → q i t ≠ q j t
  velocity : ∀ i, ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt (q i) (v i t) t
  newton : ∀ i, ∀ t ∈ Set.Ioo t₀ t₁,
    HasDerivAt (v i) (∑ j, (m j / ‖q j t - q i t‖ ^ 3) • (q j t - q i t)) t

namespace SundmanAux

open Set
open scoped InnerProductSpace

/-! ### One-variable calculus on an open interval -/

lemma monotoneOn_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Ioo a b, 0 ≤ f' t) :
    MonotoneOn f (Ioo a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo a b)
  · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun t ht => (hf t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro t ht
    rw [(hf t ht).deriv]
    exact h t ht

lemma antitoneOn_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Ioo a b, f' t ≤ 0) :
    AntitoneOn f (Ioo a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo a b)
  · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun t ht => (hf t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro t ht
    rw [(hf t ht).deriv]
    exact h t ht

lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hf : ∀ t ∈ Ioo a b, HasDerivAt f 0 t)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) : f s = f t := by
  have h1 := monotoneOn_Ioo (f' := fun _ => 0) hf fun _ _ => le_rfl
  have h2 := antitoneOn_Ioo (f' := fun _ => 0) hf fun _ _ => le_rfl
  rcases le_total s t with hst | hst
  · exact le_antisymm (h1 hs ht hst) (h2 hs ht hst)
  · exact le_antisymm (h2 ht hs hst) (h1 ht hs hst)

/-! ### Finite sums and Euclidean space -/

/-- A double sum of an antisymmetric array vanishes. -/
lemma sum_sum_eq_zero {κ : Type*} [Fintype κ] (F : κ → κ → ℝ) (h : ∀ i j, F j i = -F i j) :
    ∑ i, ∑ j, F i j = 0 := by
  have h1 : ∑ i, ∑ j, F i j = ∑ i, ∑ j, F j i := Finset.sum_comm
  have h2 : ∑ i, ∑ j, F j i = ∑ i, ∑ j, -F i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
  rw [h2] at h1
  simp only [Finset.sum_neg_distrib] at h1
  linarith

variable {d : ℕ}

lemma hasDerivAt_coord {f : ℝ → EuclideanSpace ℝ (Fin d)} {f' : EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (h : HasDerivAt f f' t) (k : Fin d) : HasDerivAt (fun s => f s k) (f' k) t := by
  have := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t h
  exact this

lemma sum_smul_apply {κ : Type*} [Fintype κ] (c : κ → ℝ) (w : κ → EuclideanSpace ℝ (Fin d))
    (k : Fin d) : (∑ j, c j • w j) k = ∑ j, c j * w j k := by
  simp

/-- `|x_k y_l - x_l y_k| ≤ ‖x‖ ‖y‖`. -/
lemma abs_wedge_le (x y : EuclideanSpace ℝ (Fin d)) (k l : Fin d) :
    |x k * y l - x l * y k| ≤ ‖x‖ * ‖y‖ := by
  rcases eq_or_ne k l with rfl | hkl
  · rw [sub_self, abs_zero]
    positivity
  · have hx : x k ^ 2 + x l ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => x i ^ 2)
        (Finset.subset_univ {k, l}) fun i _ _ => sq_nonneg _
      rwa [Finset.sum_pair hkl] at this
    have hy : y k ^ 2 + y l ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => y i ^ 2)
        (Finset.subset_univ {k, l}) fun i _ _ => sq_nonneg _
      rwa [Finset.sum_pair hkl] at this
    have hsq : (x k * y l - x l * y k) ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
      calc (x k * y l - x l * y k) ^ 2 ≤ (x k ^ 2 + x l ^ 2) * (y k ^ 2 + y l ^ 2) := by
            nlinarith [sq_nonneg (x k * y k + x l * y l)]
        _ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := mul_le_mul hx hy (by positivity) (by positivity)
        _ = (‖x‖ * ‖y‖) ^ 2 := by ring
    exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity))

/-- Sundman's inequality, algebraic form: `L² ≤ I K`. -/
lemma angMom_sq_le {ι : Type*} [Fintype ι] (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (x y : ι → EuclideanSpace ℝ (Fin d)) (k l : Fin d) :
    (∑ i, m i * (x i k * y i l - x i l * y i k)) ^ 2 ≤
      (∑ i, m i * ‖x i‖ ^ 2) * ∑ i, m i * ‖y i‖ ^ 2 := by
  have h1 : |∑ i, m i * (x i k * y i l - x i l * y i k)| ≤ ∑ i, m i * (‖x i‖ * ‖y i‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hm i)]
    exact mul_le_mul_of_nonneg_left (abs_wedge_le (x i) (y i) k l) (hm i)
  have h2 : (∑ i, m i * (‖x i‖ * ‖y i‖)) ^ 2 ≤
      (∑ i, m i * ‖x i‖ ^ 2) * ∑ i, m i * ‖y i‖ ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => mul_nonneg (hm i) (sq_nonneg _))
      (fun i _ => mul_nonneg (hm i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))
  calc (∑ i, m i * (x i k * y i l - x i l * y i k)) ^ 2
      = |∑ i, m i * (x i k * y i l - x i l * y i k)| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i, m i * (‖x i‖ * ‖y i‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := h2

/-! ### Algebraic identities for the gravitational force -/

variable {ι : Type*} [Fintype ι]

/-- Euler's identity for the homogeneous potential: `Σ mᵢ ⟪xᵢ, aᵢ⟫ = -W / 2`. -/
lemma euler_identity (m : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    ∑ i, m i * ⟪x i, ∑ j, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)⟫_ℝ =
      -(∑ i, ∑ j, m i * m j / ‖x i - x j‖) / 2 := by
  have expand : ∑ i, m i * ⟪x i, ∑ j, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)⟫_ℝ =
      ∑ i, ∑ j, m i * (m j / ‖x j - x i‖ ^ 3 * ⟪x i, x j - x i⟫_ℝ) := by
    simp only [inner_sum, real_inner_smul_right, Finset.mul_sum]
  have pt : ∀ i j, 2 * (m i * (m j / ‖x j - x i‖ ^ 3 * ⟪x i, x j - x i⟫_ℝ)) +
      m i * m j / ‖x i - x j‖ = m i * m j / ‖x i - x j‖ ^ 3 * (‖x j‖ ^ 2 - ‖x i‖ ^ 2) := by
    intro i j
    rw [norm_sub_rev (x j) (x i)]
    have hr : m i * m j / ‖x i - x j‖ = m i * m j * ‖x i - x j‖ ^ 2 / ‖x i - x j‖ ^ 3 := by
      rcases eq_or_ne ‖x i - x j‖ 0 with h | h
      · rw [h]
        simp
      · rw [div_eq_div_iff h (pow_ne_zero 3 h)]
        ring
    rw [hr, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  have key : ∑ i, ∑ j, (2 * (m i * (m j / ‖x j - x i‖ ^ 3 * ⟪x i, x j - x i⟫_ℝ)) +
      m i * m j / ‖x i - x j‖) = 0 := by
    calc _ = ∑ i, ∑ j, m i * m j / ‖x i - x j‖ ^ 3 * (‖x j‖ ^ 2 - ‖x i‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => pt i j
      _ = 0 := sum_sum_eq_zero _ fun i j => by
          simp only [norm_sub_rev (x j) (x i)]
          ring
  have split : ∑ i, ∑ j, (2 * (m i * (m j / ‖x j - x i‖ ^ 3 * ⟪x i, x j - x i⟫_ℝ)) +
      m i * m j / ‖x i - x j‖) =
        2 * ∑ i, ∑ j, m i * (m j / ‖x j - x i‖ ^ 3 * ⟪x i, x j - x i⟫_ℝ) +
          ∑ i, ∑ j, m i * m j / ‖x i - x j‖ := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [expand]
  linarith

/-- Energy identity: the derivative of `K` equals the derivative of `W`. -/
lemma energy_identity (m : ι → ℝ) (x y : ι → EuclideanSpace ℝ (Fin d)) :
    ∑ i, m i * (2 * ⟪y i, ∑ j, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)⟫_ℝ) =
      ∑ i, ∑ j, -(m i * m j) * ⟪x i - x j, y i - y j⟫_ℝ / ‖x i - x j‖ ^ 3 := by
  rw [← sub_eq_zero]
  have expand : ∑ i, m i * (2 * ⟪y i, ∑ j, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)⟫_ℝ) =
      ∑ i, ∑ j, m i * (2 * (m j / ‖x j - x i‖ ^ 3 * ⟪y i, x j - x i⟫_ℝ)) := by
    simp only [inner_sum, real_inner_smul_right, Finset.mul_sum]
  rw [expand, ← Finset.sum_sub_distrib]
  calc _ = ∑ i, ∑ j, m i * m j / ‖x i - x j‖ ^ 3 *
          (⟪x j, y i⟫_ℝ - ⟪x i, y i⟫_ℝ - ⟪x i, y j⟫_ℝ + ⟪x j, y j⟫_ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_sub_rev (x j) (x i)]
        simp only [inner_sub_left, inner_sub_right]
        rw [real_inner_comm (x j) (y i), real_inner_comm (x i) (y i)]
        ring
    _ = 0 := sum_sum_eq_zero _ fun i j => by
        simp only [norm_sub_rev (x j) (x i)]
        ring

/-- The internal torques cancel: `Σ mᵢ (xᵢₖ aᵢₗ - xᵢₗ aᵢₖ) = 0`. -/
lemma angMom_identity (m : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (k l : Fin d) :
    ∑ i, m i * (x i k * (∑ j, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)) l -
      x i l * (∑ j, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)) k) = 0 := by
  simp only [sum_smul_apply, PiLp.sub_apply]
  calc _ = ∑ i, ∑ j, m i * m j / ‖x i - x j‖ ^ 3 * (x i k * x j l - x i l * x j k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_sub_rev (x j) (x i)]
        ring
    _ = 0 := sum_sum_eq_zero _ fun i j => by
        simp only [norm_sub_rev (x j) (x i)]
        ring

/-! ### The physical quantities -/

/-- Moment of inertia `Σ mᵢ ‖qᵢ‖²`. -/
noncomputable def inertia (m : ι → ℝ) (q : ι → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ i, m i * ‖q i t‖ ^ 2

/-- Half the derivative of the moment of inertia, `Σ mᵢ ⟪qᵢ, vᵢ⟫`. -/
noncomputable def virial (m : ι → ℝ) (q v : ι → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ i, m i * ⟪q i t, v i t⟫_ℝ

/-- Twice the kinetic energy, `Σ mᵢ ‖vᵢ‖²`. -/
noncomputable def kinetic (m : ι → ℝ) (v : ι → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ i, m i * ‖v i t‖ ^ 2

/-- Twice the (negative of the) potential energy, `Σᵢ Σⱼ mᵢ mⱼ / ‖qᵢ - qⱼ‖`. -/
noncomputable def potential (m : ι → ℝ) (q : ι → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, m i * m j / ‖q i t - q j t‖

/-- The `(k, l)` component of the angular momentum. -/
noncomputable def angMom (m : ι → ℝ) (q v : ι → ℝ → EuclideanSpace ℝ (Fin d)) (k l : Fin d)
    (t : ℝ) : ℝ :=
  ∑ i, m i * (q i t k * v i t l - q i t l * v i t k)

/-- The Lyapunov-type function `-L² log I + 2 J² - H I`. -/
noncomputable def lyap (m : ι → ℝ) (q v : ι → ℝ → EuclideanSpace ℝ (Fin d)) (L H u : ℝ) : ℝ :=
  -L ^ 2 * Real.log (inertia m q u) + 2 * (virial m q v u * virial m q v u) - H * inertia m q u

/-! ### Derivatives along a motion -/

lemma hasDerivAt_inv_norm {f : ℝ → EuclideanSpace ℝ (Fin d)} {f' : EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖⁻¹) (-⟪f t, f'⟫_ℝ / ‖f t‖ ^ 3) t := by
  have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr h0
  have hn : HasDerivAt (fun s => ‖f s‖) (⟪f t, f'⟫_ℝ / ‖f t‖) t := by
    have h := hf.norm_sq.sqrt (pow_pos hpos 2).ne'
    simp only [Real.sqrt_sq_eq_abs, abs_norm] at h
    refine h.congr_deriv ?_
    ring
  refine (hn.fun_inv hpos.ne').congr_deriv ?_
  ring

variable {m : ι → ℝ} {q v : ι → ℝ → EuclideanSpace ℝ (Fin d)} {t₀ t₁ : ℝ}

lemma hasDerivAt_inertia (hM : IsNBodyMotion m q v t₀ t₁) {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    HasDerivAt (inertia m q) (2 * virial m q v t) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hM.velocity i t ht).norm_sq).const_mul (m i)
  refine h.congr_deriv ?_
  rw [virial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma hasDerivAt_virial (hM : IsNBodyMotion m q v t₀ t₁) {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    HasDerivAt (virial m q v) (kinetic m v t - potential m q t / 2) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hM.velocity i t ht).inner ℝ (hM.newton i t ht)).const_mul (m i)
  refine h.congr_deriv ?_
  have e := euler_identity m fun i => q i t
  simp only [mul_add, Finset.sum_add_distrib, real_inner_self_eq_norm_sq]
  rw [e, kinetic, potential]
  ring

lemma hasDerivAt_kinetic (hM : IsNBodyMotion m q v t₀ t₁) {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    HasDerivAt (kinetic m v)
      (∑ i, m i * (2 * ⟪v i t, ∑ j, (m j / ‖q j t - q i t‖ ^ 3) • (q j t - q i t)⟫_ℝ)) t := by
  show HasDerivAt (fun s => ∑ i, m i * ‖v i s‖ ^ 2) _ t
  exact HasDerivAt.fun_sum fun i _ => ((hM.newton i t ht).norm_sq).const_mul (m i)

lemma hasDerivAt_pair (hM : IsNBodyMotion m q v t₀ t₁) {t : ℝ} (ht : t ∈ Ioo t₀ t₁) (i j : ι) :
    HasDerivAt (fun s => m i * m j / ‖q i s - q j s‖)
      (-(m i * m j) * ⟪q i t - q j t, v i t - v j t⟫_ℝ / ‖q i t - q j t‖ ^ 3) t := by
  rcases eq_or_ne i j with rfl | hij
  · simp only [sub_self, norm_zero, div_zero, inner_zero_left, mul_zero, zero_div]
    exact hasDerivAt_const t 0
  · have h0 : q i t - q j t ≠ 0 := sub_ne_zero.mpr (hM.no_collision t ht i j hij)
    have h := (hasDerivAt_inv_norm ((hM.velocity i t ht).fun_sub (hM.velocity j t ht)) h0).const_mul
      (m i * m j)
    rw [show (fun s => m i * m j / ‖q i s - q j s‖) = fun s => m i * m j * ‖q i s - q j s‖⁻¹ from
      funext fun s => div_eq_mul_inv _ _]
    refine h.congr_deriv ?_
    ring

lemma hasDerivAt_potential (hM : IsNBodyMotion m q v t₀ t₁) {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    HasDerivAt (potential m q)
      (∑ i, ∑ j, -(m i * m j) * ⟪q i t - q j t, v i t - v j t⟫_ℝ / ‖q i t - q j t‖ ^ 3) t := by
  show HasDerivAt (fun s => ∑ i, ∑ j, m i * m j / ‖q i s - q j s‖) _ t
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hasDerivAt_pair hM ht i j

/-- Conservation of energy. -/
lemma hasDerivAt_energy (hM : IsNBodyMotion m q v t₀ t₁) {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    HasDerivAt (fun s => kinetic m v s - potential m q s) 0 t := by
  refine ((hasDerivAt_kinetic hM ht).fun_sub (hasDerivAt_potential hM ht)).congr_deriv ?_
  exact sub_eq_zero.mpr (energy_identity m (fun i => q i t) fun i => v i t)

/-- Conservation of angular momentum. -/
lemma hasDerivAt_angMom (hM : IsNBodyMotion m q v t₀ t₁) {t : ℝ} (ht : t ∈ Ioo t₀ t₁)
    (k l : Fin d) : HasDerivAt (angMom m q v k l) 0 t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (((hasDerivAt_coord (hM.velocity i t ht) k).fun_mul
      (hasDerivAt_coord (hM.newton i t ht) l)).fun_sub
        ((hasDerivAt_coord (hM.velocity i t ht) l).fun_mul
          (hasDerivAt_coord (hM.newton i t ht) k))).const_mul (m i)
  refine h.congr_deriv ?_
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (angMom_identity m (fun i => q i t) k l)
  ring

/-! ### Sundman's theorem -/

theorem sundman_main (m : ι → ℝ) (q v : ι → ℝ → EuclideanSpace ℝ (Fin d)) (t₀ t₁ : ℝ)
    (ht : t₀ < t₁) (hM : IsNBodyMotion m q v t₀ t₁)
    (hcm : ∀ t ∈ Ioo t₀ t₁, ∑ i, m i • q i t = 0)
    (hcollapse : ∃ c, ∀ i, Tendsto (q i) (𝓝[<] t₁) (𝓝 c)) (t : ℝ) (htt : t ∈ Ioo t₀ t₁)
    (k l : Fin d) : angMom m q v k l t = 0 := by
  by_contra hL
  have hmpos := hM.mass_pos
  -- at most one body: the center-of-mass condition puts it at the origin
  by_cases hpair : ∃ i j : ι, i ≠ j
  swap
  · simp only [ne_eq, not_exists, not_not] at hpair
    apply hL
    have hq : ∀ i, q i t = 0 := by
      intro i
      have h := hcm t htt
      rw [Finset.sum_eq_single i (fun j _ hj => absurd (hpair j i) hj)
        (fun h => absurd (Finset.mem_univ i) h)] at h
      exact (smul_eq_zero.mp h).resolve_left (hmpos i).ne'
    simp [angMom, hq]
  obtain ⟨i₀, j₀, hij⟩ := hpair
  have hS : Ioo t₀ t₁ ∈ 𝓝[<] t₁ := Ioo_mem_nhdsLT ht
  -- the collision point is the origin
  obtain ⟨c, hc⟩ := hcollapse
  have hc0 : c = 0 := by
    have h1 : Tendsto (fun s => ∑ i, m i • q i s) (𝓝[<] t₁) (𝓝 (∑ i, m i • c)) :=
      tendsto_finsetSum _ fun i _ => (hc i).const_smul (m i)
    have h2 : Tendsto (fun s => ∑ i, m i • q i s) (𝓝[<] t₁) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_of_mem hS fun s hs => (hcm s hs).symm)
    have h3 := tendsto_nhds_unique h1 h2
    rw [← Finset.sum_smul] at h3
    have hpos : 0 < ∑ i, m i := Finset.sum_pos (fun i _ => hmpos i) ⟨i₀, Finset.mem_univ _⟩
    exact (smul_eq_zero.mp h3).resolve_left hpos.ne'
  subst hc0
  -- `I > 0` and `I → 0`
  have hIpos : ∀ s ∈ Ioo t₀ t₁, 0 < inertia m q s := by
    intro s hs
    have hne := hM.no_collision s hs i₀ j₀ hij
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ m i * ‖q i s‖ ^ 2 := fun i _ =>
      mul_nonneg (hmpos i).le (sq_nonneg _)
    by_cases h0 : q i₀ s = 0
    · have h1 : q j₀ s ≠ 0 := fun h1 => hne (h0.trans h1.symm)
      exact (mul_pos (hmpos j₀) (pow_pos (norm_pos_iff.mpr h1) 2)).trans_le
        (Finset.single_le_sum hnn (Finset.mem_univ j₀))
    · exact (mul_pos (hmpos i₀) (pow_pos (norm_pos_iff.mpr h0) 2)).trans_le
        (Finset.single_le_sum hnn (Finset.mem_univ i₀))
  have hIlim : Tendsto (inertia m q) (𝓝[<] t₁) (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
      ((hc i).norm.pow 2).const_mul (m i)
    show Tendsto (fun s => ∑ i, m i * ‖q i s‖ ^ 2) _ _
    simpa using h
  have hIlim' : Tendsto (inertia m q) (𝓝[<] t₁) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hIlim, eventually_of_mem hS hIpos⟩
  -- `W → ∞`
  have hWlim : Tendsto (potential m q) (𝓝[<] t₁) atTop := by
    have hr : Tendsto (fun s => ‖q i₀ s - q j₀ s‖) (𝓝[<] t₁) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_of_mem hS fun s hs => ?_⟩
      · simpa using ((hc i₀).sub (hc j₀)).norm
      · exact norm_pos_iff.mpr (sub_ne_zero.mpr (hM.no_collision s hs i₀ j₀ hij))
    have h1 : Tendsto (fun s => m i₀ * m j₀ * ‖q i₀ s - q j₀ s‖⁻¹) (𝓝[<] t₁) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hr).const_mul_atTop (mul_pos (hmpos i₀) (hmpos j₀))
    have hev : ∀ᶠ s in 𝓝[<] t₁, m i₀ * m j₀ * ‖q i₀ s - q j₀ s‖⁻¹ ≤ potential m q s :=
      eventually_of_mem hS fun s _ => by
        have hterm : ∀ i j, 0 ≤ m i * m j / ‖q i s - q j s‖ := fun i j =>
          div_nonneg (mul_nonneg (hmpos i).le (hmpos j).le) (norm_nonneg _)
        calc m i₀ * m j₀ * ‖q i₀ s - q j₀ s‖⁻¹ = m i₀ * m j₀ / ‖q i₀ s - q j₀ s‖ :=
              (div_eq_mul_inv _ _).symm
          _ ≤ ∑ j, m i₀ * m j / ‖q i₀ s - q j s‖ :=
              Finset.single_le_sum (f := fun j => m i₀ * m j / ‖q i₀ s - q j s‖)
                (fun j _ => hterm i₀ j) (Finset.mem_univ j₀)
          _ ≤ potential m q s :=
              Finset.single_le_sum (f := fun i => ∑ j, m i * m j / ‖q i s - q j s‖)
                (fun i _ => Finset.sum_nonneg fun j _ => hterm i j) (Finset.mem_univ i₀)
    exact tendsto_atTop_mono' _ hev h1
  -- conservation laws
  have hdI := fun s (hs : s ∈ Ioo t₀ t₁) => hasDerivAt_inertia hM hs
  have hdJ := fun s (hs : s ∈ Ioo t₀ t₁) => hasDerivAt_virial hM hs
  obtain ⟨H₀, hH⟩ : ∃ H₀, ∀ s ∈ Ioo t₀ t₁, kinetic m v s - potential m q s = H₀ :=
    ⟨_, fun s hs => eq_of_hasDerivAt_zero (f := fun s => kinetic m v s - potential m q s)
      (fun u hu => hasDerivAt_energy hM hu) hs htt⟩
  obtain ⟨L₀, hLc, hL0⟩ : ∃ L₀, (∀ s ∈ Ioo t₀ t₁, angMom m q v k l s = L₀) ∧ L₀ ≠ 0 :=
    ⟨_, fun s hs => eq_of_hasDerivAt_zero (fun u hu => hasDerivAt_angMom hM hu k l) hs htt, hL⟩
  -- `J' = K - W / 2 → ∞`
  have hJ'lim : Tendsto (fun s => kinetic m v s - potential m q s / 2) (𝓝[<] t₁) atTop := by
    have h : Tendsto (fun s => H₀ + potential m q s / 2) (𝓝[<] t₁) atTop :=
      tendsto_atTop_add_const_left _ H₀ (hWlim.atTop_div_const (by norm_num))
    refine h.congr' (eventually_of_mem hS fun s hs => ?_)
    have := hH s hs
    show H₀ + potential m q s / 2 = kinetic m v s - potential m q s / 2
    linarith
  obtain ⟨t₂, ht₂, hJ'pos⟩ : ∃ t₂ ∈ Ioo t₀ t₁, ∀ s ∈ Ioo t₂ t₁,
      0 < kinetic m v s - potential m q s / 2 := by
    obtain ⟨a, ha, hsub⟩ :=
      mem_nhdsLT_iff_exists_Ioo_subset.mp (hJ'lim.eventually (eventually_gt_atTop 0))
    refine ⟨max a ((t₀ + t₁) / 2), ⟨lt_max_of_lt_right (by linarith),
      max_lt ha (by linarith)⟩, fun s hs => hsub ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩⟩
  have hSub : Ioo t₂ t₁ ⊆ Ioo t₀ t₁ := Ioo_subset_Ioo_left ht₂.1.le
  -- `J < 0` near `t₁`
  have hJmono : MonotoneOn (virial m q v) (Ioo t₂ t₁) :=
    monotoneOn_Ioo (fun s hs => hdJ s (hSub hs)) fun s hs => (hJ'pos s hs).le
  have hJneg : ∀ s ∈ Ioo t₂ t₁, virial m q v s < 0 := by
    intro s hs
    by_contra hJs'
    have hJs := not_lt.mp hJs'
    have hsub2 : Ioo s t₁ ⊆ Ioo t₂ t₁ := Ioo_subset_Ioo_left hs.1.le
    have hImono : MonotoneOn (inertia m q) (Ioo s t₁) :=
      monotoneOn_Ioo (f' := fun u => 2 * virial m q v u) (fun u hu => hdI u (hSub (hsub2 hu)))
        fun u hu => by
          have := hJmono hs (hsub2 hu) hu.1.le
          show 0 ≤ 2 * virial m q v u
          linarith
    obtain ⟨p, hp1, hp2⟩ := exists_between hs.2
    have hev : ∀ᶠ u in 𝓝[<] t₁, inertia m q p ≤ inertia m q u :=
      eventually_of_mem (Ioo_mem_nhdsLT hp2) fun u hu =>
        hImono ⟨hp1, hp2⟩ ⟨hp1.trans hu.1, hu.2⟩ hu.1.le
    have h1 := ge_of_tendsto hIlim hev
    have h2 := hIpos p (hSub (hsub2 ⟨hp1, hp2⟩))
    linarith
  -- Sundman's inequality
  have hSund : ∀ s ∈ Ioo t₀ t₁, L₀ ^ 2 ≤ inertia m q s * kinetic m v s := by
    intro s hs
    rw [← hLc s hs]
    exact angMom_sq_le m (fun i => (hmpos i).le) (fun i => q i s) (fun i => v i s) k l
  -- the Lyapunov function is nonincreasing
  have hdG : ∀ s ∈ Ioo t₂ t₁, HasDerivAt (lyap m q v L₀ H₀)
      (2 * virial m q v s * (kinetic m v s - L₀ ^ 2 / inertia m q s)) s := by
    intro s hs
    have hs' := hSub hs
    have h := ((((hdI s hs').log (hIpos s hs').ne').const_mul (-L₀ ^ 2)).fun_add
      (((hdJ s hs').fun_mul (hdJ s hs')).const_mul 2)).fun_sub ((hdI s hs').const_mul H₀)
    refine h.congr_deriv ?_
    rw [← hH s hs']
    ring
  have hGanti : AntitoneOn (lyap m q v L₀ H₀) (Ioo t₂ t₁) :=
    antitoneOn_Ioo hdG fun s hs => by
      have hs' := hSub hs
      have h1 : L₀ ^ 2 / inertia m q s ≤ kinetic m v s := by
        rw [div_le_iff₀ (hIpos s hs')]
        have := hSund s hs'
        linarith
      have h2 := hJneg s hs
      nlinarith
  -- but it tends to `+∞` because `L₀ ≠ 0`
  obtain ⟨p, hp1, hp2⟩ := exists_between ht₂.2
  have hev1 : ∀ᶠ u in 𝓝[<] t₁,
      -L₀ ^ 2 * Real.log (inertia m q u) + -(H₀ * inertia m q u) ≤ lyap m q v L₀ H₀ p :=
    eventually_of_mem (Ioo_mem_nhdsLT hp2) fun u hu => by
      have h := hGanti ⟨hp1, hp2⟩ ⟨hp1.trans hu.1, hu.2⟩ hu.1.le
      have h' : lyap m q v L₀ H₀ u = -L₀ ^ 2 * Real.log (inertia m q u) +
          2 * (virial m q v u * virial m q v u) - H₀ * inertia m q u := rfl
      have h2 := mul_self_nonneg (virial m q v u)
      linarith
  have hL2 : 0 < L₀ ^ 2 := lt_of_le_of_ne (sq_nonneg L₀) (Ne.symm (pow_ne_zero 2 hL0))
  have hlog : Tendsto (fun u => -L₀ ^ 2 * Real.log (inertia m q u)) (𝓝[<] t₁) atTop :=
    (Real.tendsto_log_nhdsGT_zero.comp hIlim').const_mul_atBot_of_neg (by linarith)
  have hlim : Tendsto (fun u => -L₀ ^ 2 * Real.log (inertia m q u) + -(H₀ * inertia m q u))
      (𝓝[<] t₁) atTop :=
    hlog.atTop_add (hIlim.const_mul H₀).neg
  obtain ⟨u, hu1, hu2⟩ :=
    ((hlim.eventually (eventually_gt_atTop (lyap m q v L₀ H₀ p))).and hev1).exists
  linarith

/-! ### An explicit total collapse -/

/-- The unit vector along the first axis of `ℝ³`. -/
noncomputable def e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- The constant `c = (9/8)^(1/3)`. -/
noncomputable def cc : ℝ := (9 / 8 : ℝ) ^ (1 / 3 : ℝ)

/-- Sign of body `i`. -/
def sgn : Fin 2 → ℝ := ![1, -1]

/-- Distance of each body from the origin, `c (1 - t)^(2/3)`. -/
noncomputable def xpos (t : ℝ) : ℝ := cc * (1 - t) ^ (2 / 3 : ℝ)

/-- Its derivative. -/
noncomputable def xvel (t : ℝ) : ℝ := -(2 / 3) * cc * (1 - t) ^ (-1 / 3 : ℝ)

/-- Its second derivative. -/
noncomputable def xacc (t : ℝ) : ℝ := -(2 / 9) * cc * (1 - t) ^ (-4 / 3 : ℝ)

/-- Positions of the two bodies. -/
noncomputable def qq (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := (sgn i * xpos t) • e₁

/-- Velocities of the two bodies. -/
noncomputable def vv (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := (sgn i * xvel t) • e₁

lemma cc_pos : 0 < cc := Real.rpow_pos_of_pos (by norm_num) _

lemma cc_cube : cc ^ 3 = 9 / 8 := by
  rw [cc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma xpos_pos {t : ℝ} (ht : t < 1) : 0 < xpos t :=
  mul_pos cc_pos (Real.rpow_pos_of_pos (by linarith) _)

lemma hasDerivAt_xpos {t : ℝ} (ht : t < 1) : HasDerivAt xpos (xvel t) t := by
  have h1 : HasDerivAt (fun s => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h2 := (h1.rpow_const (p := 2 / 3) (Or.inl (by linarith : (0 : ℝ) < 1 - t).ne')).const_mul cc
  refine h2.congr_deriv ?_
  rw [xvel, show (2 / 3 : ℝ) - 1 = -1 / 3 by norm_num]
  ring

lemma hasDerivAt_xvel {t : ℝ} (ht : t < 1) : HasDerivAt xvel (xacc t) t := by
  have h1 : HasDerivAt (fun s => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h2 := (h1.rpow_const (p := -1 / 3) (Or.inl (by linarith : (0 : ℝ) < 1 - t).ne')).const_mul
    (-(2 / 3) * cc)
  refine h2.congr_deriv ?_
  rw [xacc, show (-1 / 3 : ℝ) - 1 = -4 / 3 by norm_num]
  ring

lemma xacc_alg {P : ℝ} (hP : 0 < P) : -(2 / 9) * cc * (P * P)⁻¹ = -(1 / (4 * (cc * P) ^ 2)) := by
  have hc := cc_pos
  have e1 : 1 / (4 * (cc * P) ^ 2) = cc / (4 * cc ^ 3 * P ^ 2) := by
    rw [div_eq_div_iff (mul_pos (by norm_num) (pow_pos (mul_pos hc hP) 2)).ne'
      (mul_pos (mul_pos (by norm_num) (pow_pos hc 3)) (pow_pos hP 2)).ne']
    ring
  rw [e1, cc_cube]
  ring

/-- Newton's law for the explicit solution: `x'' = -1 / (2x)²`. -/
lemma xacc_eq {t : ℝ} (ht : t < 1) : xacc t = -(1 / (4 * xpos t ^ 2)) := by
  have hy : 0 < 1 - t := by linarith
  have h4 : (1 - t) ^ (-4 / 3 : ℝ) = ((1 - t) ^ (2 / 3 : ℝ) * (1 - t) ^ (2 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hy, ← Real.rpow_neg hy.le]
    congr 1
    norm_num
  rw [xacc, xpos, h4]
  exact xacc_alg (Real.rpow_pos_of_pos hy _)

lemma pull (a b : ℝ) :
    (1 / ‖b • e₁ - a • e₁‖ ^ 3) • (b • e₁ - a • e₁) = ((b - a) / |b - a| ^ 3) • e₁ := by
  have he : ‖e₁‖ = 1 := by simp [e₁]
  rw [← sub_smul, norm_smul, he, mul_one, smul_smul, Real.norm_eq_abs]
  congr 1
  ring

lemma newton_eq {t : ℝ} (ht : t < 1) (i : Fin 2) :
    ∑ j, (1 / ‖qq j t - qq i t‖ ^ 3) • (qq j t - qq i t) = (sgn i * xacc t) • e₁ := by
  have hx := xpos_pos ht
  have hx0 : xpos t ≠ 0 := hx.ne'
  have hs0 : sgn 0 = 1 := by simp [sgn]
  have hs1 : sgn 1 = -1 := by simp [sgn]
  rw [Fin.sum_univ_two]
  fin_cases i
  · show (1 / ‖qq 0 t - qq 0 t‖ ^ 3) • (qq 0 t - qq 0 t) +
      (1 / ‖qq 1 t - qq 0 t‖ ^ 3) • (qq 1 t - qq 0 t) = (sgn 0 * xacc t) • e₁
    rw [sub_self, smul_zero, zero_add, qq, qq, pull, hs0, hs1]
    congr 1
    rw [show -1 * xpos t - 1 * xpos t = -(2 * xpos t) by ring, abs_neg,
      abs_of_pos (by linarith : (0 : ℝ) < 2 * xpos t), xacc_eq ht]
    field_simp
    ring
  · show (1 / ‖qq 0 t - qq 1 t‖ ^ 3) • (qq 0 t - qq 1 t) +
      (1 / ‖qq 1 t - qq 1 t‖ ^ 3) • (qq 1 t - qq 1 t) = (sgn 1 * xacc t) • e₁
    rw [sub_self, smul_zero, add_zero, qq, qq, pull, hs0, hs1]
    congr 1
    rw [show 1 * xpos t - -1 * xpos t = 2 * xpos t by ring,
      abs_of_pos (by linarith : (0 : ℝ) < 2 * xpos t), xacc_eq ht]
    field_simp
    ring

lemma qq_ne {t : ℝ} (ht : t < 1) : qq 0 t ≠ qq 1 t := by
  intro h
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
  have hx := xpos_pos ht
  simp [qq, e₁, sgn] at h0
  linarith

lemma collapse_motion : IsNBodyMotion (fun _ : Fin 2 => (1 : ℝ)) qq vv 0 1 := by
  refine ⟨fun _ => one_pos, ?_, ?_, ?_⟩
  · intro t ht i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact qq_ne ht.2
    · exact (qq_ne ht.2).symm
    · exact absurd rfl hij
  · intro i t ht
    exact ((hasDerivAt_xpos ht.2).const_mul (sgn i)).smul_const e₁
  · intro i t ht
    have h := ((hasDerivAt_xvel ht.2).const_mul (sgn i)).smul_const e₁
    rw [← newton_eq ht.2 i] at h
    exact h

lemma collapse_cm : ∀ t ∈ Ioo (0 : ℝ) 1, ∑ i, (fun _ : Fin 2 => (1 : ℝ)) i • qq i t = 0 := by
  intro t _
  simp [Fin.sum_univ_two, qq, sgn]

lemma collapse_tendsto (i : Fin 2) : Tendsto (qq i) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hcont : Continuous (qq i) := by
    have h1 : Continuous fun t : ℝ => (1 - t) ^ (2 / 3 : ℝ) :=
      (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by norm_num)
    show Continuous fun t => (sgn i * (cc * (1 - t) ^ (2 / 3 : ℝ))) • e₁
    exact (continuous_const.mul (continuous_const.mul h1)).smul continuous_const
  have h : Tendsto (qq i) (𝓝[<] (1 : ℝ)) (𝓝 (qq i 1)) :=
    (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have h1 : qq i 1 = 0 := by
    simp [qq, xpos, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  rwa [h1] at h

end SundmanAux

/-- **Sundman's theorem (1912).** In the center-of-mass frame, if all the bodies collide at one
point at time `t₁`, the total angular momentum is zero. -/
theorem sundman {ι : Type*} [Fintype ι] {d : ℕ} (m : ι → ℝ)
    (q v : ι → ℝ → EuclideanSpace ℝ (Fin d)) (t₀ t₁ : ℝ) (ht : t₀ < t₁)
    (hM : IsNBodyMotion m q v t₀ t₁)
    (hcm : ∀ t ∈ Set.Ioo t₀ t₁, ∑ i, m i • q i t = 0)
    (hcollapse : ∃ c, ∀ i, Tendsto (q i) (𝓝[<] t₁) (𝓝 c)) :
    ∀ t ∈ Set.Ioo t₀ t₁, ∀ k l : Fin d,
      ∑ i, m i * (q i t k * v i t l - q i t l * v i t k) = 0 := by
  intro t htt k l
  exact SundmanAux.sundman_main m q v t₀ t₁ ht hM hcm hcollapse t htt k l

/-- The hypotheses are not vacuous: two equal masses falling straight at each other collapse
(the explicit solution `q = ± (9/8)^(1/3) (t₁ - t)^(2/3) e₁`). -/
theorem sundman_collapse_exists :
    ∃ (m : Fin 2 → ℝ) (q v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)),
      IsNBodyMotion m q v 0 1 ∧ (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑ i, m i • q i t = 0) ∧
      ∃ c, ∀ i, Tendsto (q i) (𝓝[<] (1 : ℝ)) (𝓝 c) :=
  ⟨fun _ => 1, SundmanAux.qq, SundmanAux.vv, SundmanAux.collapse_motion, SundmanAux.collapse_cm,
    0, SundmanAux.collapse_tendsto⟩

end Physics

#print axioms Physics.sundman
#print axioms Physics.sundman_collapse_exists
