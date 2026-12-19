-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import Physics.Zeeman

/-!
# Malament's theorem on simultaneity

D. Malament, *Causal theories of time and the conventionality of simultaneity*, Noûs 11 (1977)
293-300. S. Sarkar and J. Stachel, *Did Malament prove the non-conventionality of simultaneity in
the special theory of relativity?*, Philosophy of Science 66 (1999) 208-220.

Spacetime is `ℝ × ℝⁿ` from `Physics/Zeeman.lean` (time, space; `c = 1`). An inertial observer has
the straight worldline `{a + s u}` with `u` timelike. Einstein's standard simultaneity for the
observer: `x` and `y` are simultaneous when `y - x` is Minkowski-orthogonal to `u`.

Malament's theorem: the only equivalence relation that can be defined from the causal structure
and the observer's worldline, and is neither trivial nor universal, is standard simultaneity.
"Can be defined" is made precise as invariance under the symmetries that keep the worldline. We
prove the uniqueness under invariance by a small group (similarities that keep the worldline),
which gives Malament's form (invariance under every causal automorphism that keeps the
worldline) at once, and we show that standard simultaneity has all the properties. Sarkar and
Stachel pointed out that Malament's causal relation has no time direction, so time reversal
counts as a symmetry; the last statement shows that with a time direction the uniqueness fails.
The definitions and the five statements below are copied verbatim from
`Physics/Spec/MalamentSpec.lean`.

## Route of the proof of `malament`

Write `B` for the Minkowski bilinear form, `Q` for its quadratic form and `O` for the worldline.
Every vector is `s u + w` with `B w u = 0`, and a nonzero such `w` has `Q w < 0`. Four kinds of
similarity keep `O`: translation along `u`, dilation about a point of `O`, the time reflection
`v ↦ v - (2 B v u / Q u) u` about a point of `O`, and the Householder reflection in a direction
`d` orthogonal to `u` (which swaps two orthogonal vectors of equal `Q` when `d` is their
difference).

1. If a point `p` of `O` is related to another point of `O`, then by dilation and time
   reflection it is related to all of `O`; with the off-line pair from the hypothesis, dilation,
   a Householder reflection and a translation it is related to everything, which is excluded.
2. Hence if `p ∈ O` is related to `p + s u + w` with `B w u = 0`, then `s = 0` (reflect in time
   and translate by `2 s u`).
3. So `p ∈ O` is related to every `p + w` with `B w u = 0`, and the class of `p` is exactly the
   hyperplane through `p` orthogonal to `u`.

`malament_causal` follows since every such similarity is a causal automorphism. For
`malament_needs_time_reversal`, light from every event reaches the worldline at exactly one
event (a quadratic equation, and future null plus future timelike is timelike), and Zeeman's
theorem shows that every time-oriented causal automorphism is a Lorentz similarity.
-/

namespace Physics

variable {n : ℕ}

/-- The Minkowski inner product `v₀ w₀ - v⃗ · w⃗`; its quadratic form is `minkowskiQuad`. -/
noncomputable def minkowskiInner (v w : Spacetime n) : ℝ := v.1 * w.1 - inner ℝ v.2 w.2

/-- Causal connectibility (Malament's relation `κ`): `y - x` is timelike or null, in either time
direction. -/
def CausallyConnectible (x y : Spacetime n) : Prop := 0 ≤ minkowskiQuad (y - x)

/-- The worldline of the inertial observer through `a` with velocity `u`. -/
def worldline (a u : Spacetime n) : Set (Spacetime n) := Set.range fun s : ℝ => a + s • u

/-- Standard (Einstein-Poincaré) simultaneity for an observer with velocity `u`. -/
def StdSimul (u x y : Spacetime n) : Prop := minkowskiInner (y - x) u = 0

/-- A similarity of spacetime that keeps the observer's worldline: a Minkowski isometry (possibly
reversing time or space), followed by a positive scaling and a shift, mapping the worldline onto
itself. -/
def IsObserverSimilarity (a u : Spacetime n) (f : Spacetime n → Spacetime n) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ L : Spacetime n →ₗ[ℝ] Spacetime n, (∀ w, minkowskiQuad (L w) = minkowskiQuad w) ∧
    ∃ b : Spacetime n, ∀ x, f x = b + c • L x) ∧
  f '' worldline a u = worldline a u

/-- A causal automorphism that keeps the observer's worldline (Malament's symmetries). -/
def IsObserverAut (a u : Spacetime n) (f : Spacetime n → Spacetime n) : Prop :=
  Function.Bijective f ∧ (∀ x y, CausallyConnectible x y ↔ CausallyConnectible (f x) (f y)) ∧
    f '' worldline a u = worldline a u

namespace MalamentAux

open ZeemanAux

/-! ### The worldline and the splitting along `u` -/

lemma mInner_eq (v w : Spacetime n) : minkowskiInner v w = mB v w := rfl

lemma wl_iff {a u x : Spacetime n} : x ∈ worldline a u ↔ ∃ s : ℝ, x = a + s • u := by
  constructor
  · rintro ⟨s, h⟩; exact ⟨s, h.symm⟩
  · rintro ⟨s, h⟩; exact ⟨s, h.symm⟩

lemma wl_mem (a u : Spacetime n) (s : ℝ) : a + s • u ∈ worldline a u := ⟨s, rfl⟩

lemma wl_zero (a u : Spacetime n) : a ∈ worldline a u := ⟨0, by simp⟩

lemma wl_of_add_smul {a u y : Spacetime n} {c : ℝ} (h : y + c • u ∈ worldline a u) :
    y ∈ worldline a u := by
  obtain ⟨t, ht⟩ := wl_iff.1 h
  refine wl_iff.2 ⟨t - c, ?_⟩
  have e : y = (y + c • u) - c • u := by abel
  rw [e, ht]; module

/-- A nonzero vector Minkowski-orthogonal to a timelike vector is spacelike. -/
lemma quad_neg_of_orth {u w : Spacetime n} (hu : 0 < minkowskiQuad u) (hw : mB w u = 0)
    (hw0 : w ≠ 0) : minkowskiQuad w < 0 := by
  simp only [minkowskiQuad] at hu ⊢
  simp only [mB] at hw
  have hcs : inner ℝ w.2 u.2 * inner ℝ w.2 u.2 ≤ ‖w.2‖ ^ 2 * ‖u.2‖ ^ 2 := by
    have := real_inner_mul_inner_self_le w.2 u.2
    rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  have hi : inner ℝ w.2 u.2 = w.1 * u.1 := by linarith
  rw [hi] at hcs
  by_contra hc
  have hc' := not_lt.1 hc
  have h1 : ‖w.2‖ ^ 2 * ‖u.2‖ ^ 2 ≤ w.1 ^ 2 * ‖u.2‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h2 : w.1 ^ 2 * (u.1 ^ 2 - ‖u.2‖ ^ 2) ≤ 0 := by nlinarith
  have h3 : w.1 ^ 2 ≤ 0 := by
    by_contra h
    have := mul_pos (not_le.1 h) hu
    linarith
  have h4 : w.1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _))
  have h5 : ‖w.2‖ ^ 2 ≤ 0 := by linarith
  have h6 : w.2 = 0 :=
    norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h5 (sq_nonneg _)))
  exact hw0 (Prod.ext h4 h6)

lemma orth_quad_nonpos {u w : Spacetime n} (hu : 0 < minkowskiQuad u) (hw : mB w u = 0) :
    minkowskiQuad w ≤ 0 := by
  by_cases h : w = 0
  · exact le_of_eq (by rw [h, quad_eq_mB, mB_zero_left])
  · exact (quad_neg_of_orth hu hw h).le

/-- The part of `v` Minkowski-orthogonal to `u`. -/
noncomputable def perpU (u v : Spacetime n) : Spacetime n := v - (mB v u / minkowskiQuad u) • u

lemma perpU_orth {u : Spacetime n} (hQ : minkowskiQuad u ≠ 0) (v : Spacetime n) :
    mB (perpU u v) u = 0 := by
  rw [perpU, mB_sub_left, mB_smul_left, ← quad_eq_mB, div_mul_cancel₀ _ hQ, sub_self]

lemma perpU_decomp (u v : Spacetime n) : v = (mB v u / minkowskiQuad u) • u + perpU u v := by
  unfold perpU; abel

lemma decomp_pt {u : Spacetime n} (hQ : minkowskiQuad u ≠ 0) (p z : Spacetime n) :
    ∃ (s : ℝ) (w : Spacetime n), mB w u = 0 ∧ z = p + (s • u + w) :=
  ⟨mB (z - p) u / minkowskiQuad u, perpU u (z - p), perpU_orth hQ _, by
    rw [← perpU_decomp u (z - p)]; abel⟩

lemma wl_add_iff {a u p : Spacetime n} (hQ : minkowskiQuad u ≠ 0) (hp : p ∈ worldline a u)
    {s : ℝ} {w : Spacetime n} (hw : mB w u = 0) :
    p + (s • u + w) ∈ worldline a u ↔ w = 0 := by
  obtain ⟨s₀, rfl⟩ := wl_iff.1 hp
  constructor
  · intro h
    obtain ⟨t, ht⟩ := wl_iff.1 h
    have hw' : w = (t - s₀ - s) • u := by
      have e : w = a + s₀ • u + (s • u + w) - (a + s₀ • u) - s • u := by abel
      rw [e, ht]; module
    rw [hw', mB_smul_left, ← quad_eq_mB] at hw
    rw [hw', (mul_eq_zero.1 hw).resolve_right hQ, zero_smul]
  · rintro rfl
    exact wl_iff.2 ⟨s₀ + s, by module⟩

/-! ### Reflections -/

/-- The Minkowski reflection `v ↦ v - (2 B v d / Q d) d` in the direction `d`. -/
noncomputable def mrefl (d : Spacetime n) : Spacetime n →ₗ[ℝ] Spacetime n where
  toFun v := v - (2 * mB v d / minkowskiQuad d) • d
  map_add' v w := by
    simp only [mB_add_left]
    module
  map_smul' c v := by
    simp only [RingHom.id_apply, mB_smul_left]
    module

lemma mrefl_apply (d v : Spacetime n) :
    mrefl d v = v - (2 * mB v d / minkowskiQuad d) • d := rfl

lemma quad_mrefl {d : Spacetime n} (hd : minkowskiQuad d ≠ 0) (v : Spacetime n) :
    minkowskiQuad (mrefl d v) = minkowskiQuad v := by
  have hk : 2 * mB v d / minkowskiQuad d * minkowskiQuad d = 2 * mB v d := div_mul_cancel₀ _ hd
  rw [mrefl_apply, quad_sub, quad_smul, mB_smul_right]
  linear_combination (2 * mB v d / minkowskiQuad d) * hk

lemma mrefl_self {d : Spacetime n} (hd : minkowskiQuad d ≠ 0) : mrefl d d = (-1 : ℝ) • d := by
  rw [mrefl_apply, ← quad_eq_mB, mul_div_assoc, div_self hd, mul_one]; module

lemma mrefl_of_orth {d v : Spacetime n} (h : mB v d = 0) : mrefl d v = v := by
  rw [mrefl_apply, h, mul_zero, zero_div, zero_smul, sub_zero]

lemma mrefl_swap {x y : Spacetime n} (hQ : minkowskiQuad x = minkowskiQuad y)
    (hd : minkowskiQuad (x - y) ≠ 0) : mrefl (x - y) x = y := by
  have h1 : 2 * mB x (x - y) = minkowskiQuad (x - y) := by
    rw [mB_sub_right, quad_sub, ← quad_eq_mB, ← hQ]; ring
  rw [mrefl_apply, h1, div_self hd, one_smul, sub_sub_cancel]

lemma mrefl_u_apply {u : Spacetime n} (hQ : minkowskiQuad u ≠ 0) (t : ℝ) {w : Spacetime n}
    (hw : mB w u = 0) : mrefl u (t • u + w) = (-t) • u + w := by
  rw [map_add, map_smul, mrefl_self hQ, mrefl_of_orth hw]; module

/-! ### Similarities that keep the worldline -/

lemma isSim_of {a u p q : Spacetime n} (hp : p ∈ worldline a u) (hq : q ∈ worldline a u)
    {c μ : ℝ} (hc : 0 < c) (L : Spacetime n →ₗ[ℝ] Spacetime n)
    (hL : ∀ w, minkowskiQuad (L w) = minkowskiQuad w) (hLu : L u = μ • u) (hμ : μ ≠ 0) :
    IsObserverSimilarity a u (fun x => q + c • L (x - p)) := by
  obtain ⟨s₀, rfl⟩ := wl_iff.1 hp
  obtain ⟨s₁, rfl⟩ := wl_iff.1 hq
  refine ⟨⟨c, hc, L, hL, (a + s₁ • u) - c • L (a + s₀ • u), fun x => ?_⟩, ?_⟩
  · simp only [map_sub, smul_sub]; abel
  · ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, rfl⟩ := wl_iff.1 hx
      refine wl_iff.2 ⟨s₁ + c * μ * (s - s₀), ?_⟩
      have e : a + s • u - (a + s₀ • u) = (s - s₀) • u := by module
      rw [e, map_smul, hLu]; module
    · intro hy
      obtain ⟨t, rfl⟩ := wl_iff.1 hy
      have hc0 : c ≠ 0 := hc.ne'
      obtain ⟨k, hk⟩ : ∃ k : ℝ, c * (k * μ) = t - s₁ := ⟨(t - s₁) / c / μ, by
        rw [div_mul_cancel₀ _ hμ, mul_comm, div_mul_cancel₀ _ hc0]⟩
      refine ⟨a + (s₀ + k) • u, wl_mem a u _, ?_⟩
      have e : a + (s₀ + k) • u - (a + s₀ • u) = k • u := by module
      have e2 : c • k • μ • u = (t - s₁) • u := by rw [← hk]; module
      rw [e, map_smul, hLu, e2]; module

/-- The hypotheses of `malament` that the lemmas below use. -/
structure Hyp (a u : Spacetime n) (S : Spacetime n → Spacetime n → Prop) : Prop where
  hu : 0 < minkowskiQuad u
  eqv : Equivalence S
  invar : ∀ f, IsObserverSimilarity a u f → ∀ x y, S x y ↔ S (f x) (f y)

variable {a u : Spacetime n} {S : Spacetime n → Spacetime n → Prop}

lemma Hyp.transl (H : Hyp a u S) (t : ℝ) {x y : Spacetime n} (h : S x y) :
    S (x + t • u) (y + t • u) := by
  have key : S (a + t • u + (1 : ℝ) • (x - a)) (a + t • u + (1 : ℝ) • (y - a)) :=
    (H.invar _ (isSim_of (wl_zero a u) (wl_mem a u t) one_pos LinearMap.id (fun _ => rfl)
      (one_smul ℝ u).symm one_ne_zero) x y).1 h
  have e : ∀ z : Spacetime n, a + t • u + (1 : ℝ) • (z - a) = z + t • u := by
    intro z; rw [one_smul]; abel
  rwa [e, e] at key

lemma Hyp.fix (H : Hyp a u S) {p : Spacetime n} (hp : p ∈ worldline a u) {c μ : ℝ}
    (hc : 0 < c) (L : Spacetime n →ₗ[ℝ] Spacetime n)
    (hL : ∀ w, minkowskiQuad (L w) = minkowskiQuad w) (hLu : L u = μ • u) (hμ : μ ≠ 0)
    {v : Spacetime n} (h : S p (p + v)) : S p (p + c • L v) := by
  have key : S (p + c • L (p - p)) (p + c • L (p + v - p)) :=
    (H.invar _ (isSim_of hp hp hc L hL hLu hμ) p (p + v)).1 h
  rwa [sub_self, map_zero, smul_zero, add_zero, add_sub_cancel_left] at key

/-- Dilation about a point of the worldline. -/
lemma Hyp.dil (H : Hyp a u S) {p : Spacetime n} (hp : p ∈ worldline a u) {r : ℝ} (hr : 0 < r)
    {v : Spacetime n} (h : S p (p + v)) : S p (p + r • v) :=
  H.fix hp (μ := 1) hr LinearMap.id (fun _ => rfl) (one_smul ℝ u).symm one_ne_zero h

/-- Time reflection about a point of the worldline. -/
lemma Hyp.rev (H : Hyp a u S) {p : Spacetime n} (hp : p ∈ worldline a u)
    {v : Spacetime n} (h : S p (p + v)) : S p (p + mrefl u v) := by
  have := H.fix hp (c := 1) (μ := -1) one_pos (mrefl u) (quad_mrefl H.hu.ne')
    (mrefl_self H.hu.ne') (by norm_num) h
  rwa [one_smul] at this

/-- Householder reflection in a direction orthogonal to `u`, about a point of the worldline. -/
lemma Hyp.hh (H : Hyp a u S) {p : Spacetime n} (hp : p ∈ worldline a u) {d : Spacetime n}
    (hd : mB d u = 0) (hd0 : d ≠ 0) {v : Spacetime n} (h : S p (p + v)) :
    S p (p + mrefl d v) := by
  have hQd := (quad_neg_of_orth H.hu hd hd0).ne
  have hud : mB u d = 0 := by rw [mB_comm]; exact hd
  have hfix : mrefl d u = (1 : ℝ) • u := by rw [one_smul]; exact mrefl_of_orth hud
  have := H.fix hp (c := 1) (μ := 1) one_pos (mrefl d) (quad_mrefl hQd) hfix one_ne_zero h
  rwa [one_smul] at this

/-- Move the orthogonal part of a related point to any other nonzero orthogonal vector. -/
lemma Hyp.move (H : Hyp a u S) {p : Spacetime n} (hp : p ∈ worldline a u) {r : ℝ}
    {w₁ w : Spacetime n} (hw₁ : mB w₁ u = 0) (hw₁0 : w₁ ≠ 0) (hw : mB w u = 0) (hw0 : w ≠ 0)
    (h : S p (p + (r • u + w₁))) : ∃ k : ℝ, 0 < k ∧ S p (p + ((k * r) • u + w)) := by
  have hQ1 := quad_neg_of_orth H.hu hw₁ hw₁0
  have hQ := quad_neg_of_orth H.hu hw hw0
  have hpos : 0 < minkowskiQuad w / minkowskiQuad w₁ := div_pos_of_neg_of_neg hQ hQ1
  obtain ⟨k, hk0, hk2⟩ : ∃ k : ℝ, 0 < k ∧ k ^ 2 = minkowskiQuad w / minkowskiQuad w₁ :=
    ⟨Real.sqrt _, Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le⟩
  have h1 := H.dil hp hk0 h
  have e1 : k • (r • u + w₁) = (k * r) • u + k • w₁ := by module
  rw [e1] at h1
  refine ⟨k, hk0, ?_⟩
  by_cases hd : k • w₁ - w = 0
  · rwa [sub_eq_zero.1 hd] at h1
  · have hdu : mB (k • w₁ - w) u = 0 := by rw [mB_sub_left, mB_smul_left, hw₁, hw]; ring
    have hud : mB u (k • w₁ - w) = 0 := by rw [mB_comm]; exact hdu
    have hQeq : minkowskiQuad (k • w₁) = minkowskiQuad w := by
      rw [quad_smul, hk2, div_mul_cancel₀ _ hQ1.ne]
    have hQd := (quad_neg_of_orth H.hu hdu hd).ne
    have h2 := H.hh hp hdu hd h1
    rwa [map_add, mrefl_swap hQeq hQd, map_smul, mrefl_of_orth hud] at h2

lemma Hyp.base (H : Hyp a u S) (hnt : ∃ x ∈ worldline a u, ∃ y ∉ worldline a u, S x y)
    {p : Spacetime n} (hp : p ∈ worldline a u) :
    ∃ (r : ℝ) (w₁ : Spacetime n), mB w₁ u = 0 ∧ w₁ ≠ 0 ∧ S p (p + (r • u + w₁)) := by
  have hQ := H.hu.ne'
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  obtain ⟨sx, rfl⟩ := wl_iff.1 hx
  obtain ⟨s₀, rfl⟩ := wl_iff.1 hp
  have h1 := H.transl (s₀ - sx) hxy
  have e : a + sx • u + (s₀ - sx) • u = a + s₀ • u := by module
  rw [e] at h1
  obtain ⟨r, w₁, hw₁, hy'⟩ := decomp_pt hQ (a + s₀ • u) (y + (s₀ - sx) • u)
  rw [hy'] at h1
  refine ⟨r, w₁, hw₁, ?_, h1⟩
  rintro rfl
  apply hy
  have hmem := (wl_add_iff hQ hp (s := r) hw₁).2 rfl
  rw [← hy'] at hmem
  exact wl_of_add_smul hmem

/-- Step A: a point of the worldline is related to no other point of the worldline. -/
lemma Hyp.stepA (H : Hyp a u S) (hnt : ∃ x ∈ worldline a u, ∃ y ∉ worldline a u, S x y)
    (hnu : ∃ x y, ¬ S x y) {p : Spacetime n} (hp : p ∈ worldline a u) {t : ℝ} (ht : t ≠ 0)
    (h : S p (p + t • u)) : False := by
  have hQ := H.hu.ne'
  have h' : S p (p + (-t) • u) := by
    have := H.rev hp h
    rwa [map_smul, mrefl_self hQ, smul_smul, mul_neg_one] at this
  have hall : ∀ r : ℝ, S p (p + r • u) := by
    intro r
    rcases lt_trichotomy (r / t) 0 with hneg | hzero | hpos
    · have hpos' : 0 < r / (-t) := by rw [div_neg]; linarith
      have := H.dil hp hpos' h'
      rwa [smul_smul, div_mul_cancel₀ _ (neg_ne_zero.2 ht)] at this
    · have hr : r = 0 := (div_eq_zero_iff.1 hzero).resolve_right ht
      rw [hr, zero_smul, add_zero]; exact H.eqv.refl p
    · have := H.dil hp hpos h
      rwa [smul_smul, div_mul_cancel₀ _ ht] at this
  obtain ⟨r₁, w₁, hw₁, hw₁0, h1⟩ := H.base hnt hp
  have huniv : ∀ z, S p z := by
    intro z
    obtain ⟨s, w, hw, rfl⟩ := decomp_pt hQ p z
    by_cases hw0 : w = 0
    · rw [hw0, add_zero]; exact hall s
    · obtain ⟨k, -, h2⟩ := H.move hp hw₁ hw₁0 hw hw0 h1
      have h3 := H.transl (s - k * r₁) h2
      have e : p + ((k * r₁) • u + w) + (s - k * r₁) • u = p + (s • u + w) := by module
      rw [e] at h3
      exact H.eqv.trans (hall _) h3
  obtain ⟨x, y, hxy⟩ := hnu
  exact hxy (H.eqv.trans (H.eqv.symm (huniv x)) (huniv y))

/-- Step B: a related point has no component along `u`. -/
lemma Hyp.stepB (H : Hyp a u S) (hnt : ∃ x ∈ worldline a u, ∃ y ∉ worldline a u, S x y)
    (hnu : ∃ x y, ¬ S x y) {p : Spacetime n} (hp : p ∈ worldline a u) {s : ℝ}
    {w : Spacetime n} (hw : mB w u = 0) (h : S p (p + (s • u + w))) : s = 0 := by
  by_contra hs
  have h1 := H.rev hp h
  rw [mrefl_u_apply H.hu.ne' s hw] at h1
  have h2 := H.transl (2 * s) h1
  have e : p + ((-s) • u + w) + (2 * s) • u = p + (s • u + w) := by module
  rw [e] at h2
  exact H.stepA hnt hnu hp (mul_ne_zero two_ne_zero hs) (H.eqv.trans h (H.eqv.symm h2))

/-- Step C: a point of the worldline is related to its whole orthogonal hyperplane. -/
lemma Hyp.stepC (H : Hyp a u S) (hnt : ∃ x ∈ worldline a u, ∃ y ∉ worldline a u, S x y)
    (hnu : ∃ x y, ¬ S x y) {p : Spacetime n} (hp : p ∈ worldline a u) {w : Spacetime n}
    (hw : mB w u = 0) : S p (p + w) := by
  obtain ⟨r, w₁, hw₁, hw₁0, h1⟩ := H.base hnt hp
  have hr := H.stepB hnt hnu hp hw₁ h1
  by_cases hw0 : w = 0
  · rw [hw0, add_zero]; exact H.eqv.refl p
  · obtain ⟨k, -, h2⟩ := H.move hp hw₁ hw₁0 hw hw0 h1
    rwa [hr, mul_zero, zero_smul, zero_add] at h2

/-! ### Similarities are causal automorphisms -/

lemma inj_of_quad {L : Spacetime n →ₗ[ℝ] Spacetime n}
    (hL : ∀ w, minkowskiQuad (L w) = minkowskiQuad w) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : ∀ w, mB v w = 0 := fun w => by
    rw [← lorentz_mB hL, hv, mB_zero_left]
  have e1 := h1 (1, 0)
  have e2 := h1 (0, v.2)
  simp only [mB, mul_one, mul_zero, inner_zero_right, sub_zero, zero_sub,
    real_inner_self_eq_norm_sq, neg_eq_zero] at e1 e2
  exact Prod.ext e1 (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp e2))

lemma aut_of_sim {f : Spacetime n → Spacetime n} (hf : IsObserverSimilarity a u f) :
    IsObserverAut a u f := by
  obtain ⟨⟨c, hc, L, hL, b, hfx⟩, himg⟩ := hf
  have hinj := inj_of_quad hL
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  refine ⟨⟨fun x y hxy => ?_, fun z => ?_⟩, fun x y => ?_, himg⟩
  · rw [hfx, hfx] at hxy
    have h1 : c • L x = c • L y := add_left_cancel hxy
    have h2 : L x = L y := by
      have := congrArg (fun z => c⁻¹ • z) h1
      simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using this
    exact hinj h2
  · obtain ⟨x, hx⟩ := hsurj (c⁻¹ • (z - b))
    refine ⟨x, ?_⟩
    rw [hfx, hx, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]; abel
  · show 0 ≤ minkowskiQuad (y - x) ↔ 0 ≤ minkowskiQuad (f y - f x)
    have e : f y - f x = c • L (y - x) := by rw [hfx, hfx, map_sub, smul_sub]; abel
    rw [e, quad_smul, hL]
    have hc2 : 0 < c ^ 2 := pow_pos hc 2
    constructor
    · intro h; exact mul_nonneg hc2.le h
    · intro h
      by_contra hneg
      have := mul_neg_of_pos_of_neg hc2 (not_le.1 hneg)
      linarith

end MalamentAux

open MalamentAux ZeemanAux in
/-- **Malament's theorem, strong form.** An equivalence relation that is invariant under every
similarity keeping the worldline, relates some point of the worldline to some point off it, and
is not universal, is standard simultaneity. -/
theorem malament (a u : Spacetime n) (hu : 0 < minkowskiQuad u)
    (S : Spacetime n → Spacetime n → Prop) (hS : Equivalence S)
    (hinv : ∀ f, IsObserverSimilarity a u f → ∀ x y, S x y ↔ S (f x) (f y))
    (hnontriv : ∃ x ∈ worldline a u, ∃ y ∉ worldline a u, S x y)
    (hnotuniv : ∃ x y, ¬ S x y) :
    ∀ x y, S x y ↔ StdSimul u x y := by
  have H : Hyp a u S := ⟨hu, hS, hinv⟩
  have hQ := hu.ne'
  intro x y
  obtain ⟨sx, wx, hwx, rfl⟩ := decomp_pt hQ a x
  obtain ⟨sy, wy, hwy, rfl⟩ := decomp_pt hQ a y
  have hpx := wl_mem a u sx
  have cx := H.stepC hnontriv hnotuniv hpx hwx
  have cy := H.stepC hnontriv hnotuniv (wl_mem a u sy) hwy
  have ex : a + (sx • u + wx) = a + sx • u + wx := (add_assoc _ _ _).symm
  have ey : a + (sy • u + wy) = a + sy • u + wy := (add_assoc _ _ _).symm
  rw [ex, ey]
  have hstd : StdSimul u (a + sx • u + wx) (a + sy • u + wy) ↔ sy = sx := by
    unfold StdSimul
    rw [mInner_eq]
    have e : a + sy • u + wy - (a + sx • u + wx) = (sy - sx) • u + (wy - wx) := by module
    rw [e, mB_add_left, mB_smul_left, mB_sub_left, hwx, hwy, ← quad_eq_mB, sub_self, add_zero,
      mul_eq_zero, sub_eq_zero]
    exact ⟨fun h => h.resolve_right hQ, Or.inl⟩
  rw [hstd]
  constructor
  · intro h
    by_contra hne
    have h' : S (a + sx • u) (a + sx • u + (sy - sx) • u) := by
      have e : a + sx • u + (sy - sx) • u = a + sy • u := by module
      rw [e]; exact hS.trans cx (hS.trans h (hS.symm cy))
    exact H.stepA hnontriv hnotuniv hpx (sub_ne_zero.2 hne) h'
  · intro h
    subst h
    exact hS.trans (hS.symm cx) cy

/-- **Malament's theorem (1977)**, in his form: invariance under every causal automorphism that
keeps the worldline. -/
theorem malament_causal (a u : Spacetime n) (hu : 0 < minkowskiQuad u)
    (S : Spacetime n → Spacetime n → Prop) (hS : Equivalence S)
    (hinv : ∀ f, IsObserverAut a u f → ∀ x y, S x y ↔ S (f x) (f y))
    (hnontriv : ∃ x ∈ worldline a u, ∃ y ∉ worldline a u, S x y)
    (hnotuniv : ∃ x y, ¬ S x y) :
    ∀ x y, S x y ↔ StdSimul u x y :=
  malament a u hu S hS (fun f hf => hinv f (MalamentAux.aut_of_sim hf)) hnontriv hnotuniv

open MalamentAux ZeemanAux in
/-- Standard simultaneity has all the properties in `malament` (so the theorem is not vacuous). -/
theorem stdSimul_properties (hn : 1 ≤ n) (a u : Spacetime n) (hu : 0 < minkowskiQuad u) :
    Equivalence (StdSimul u) ∧
    (∀ f, IsObserverSimilarity a u f → ∀ x y, StdSimul u x y ↔ StdSimul u (f x) (f y)) ∧
    (∃ x ∈ worldline a u, ∃ y ∉ worldline a u, StdSimul u x y) ∧
    (∃ x y, ¬ StdSimul u x y) := by
  have hQ := hu.ne'
  refine ⟨⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩, ?_, ?_, ?_⟩
  · show mB (x - x) u = 0
    rw [sub_self, mB_zero_left]
  · have h' : mB (y - x) u = 0 := h
    show mB (x - y) u = 0
    rw [← neg_sub, mB_neg_left, h', neg_zero]
  · have h1' : mB (y - x) u = 0 := h1
    have h2' : mB (z - y) u = 0 := h2
    show mB (z - x) u = 0
    have e : z - x = (z - y) + (y - x) := by abel
    rw [e, mB_add_left, h1', h2', add_zero]
  · intro f hf x y
    obtain ⟨⟨c, hc, L, hL, b, hfx⟩, himg⟩ := hf
    have hmem : ∀ s : ℝ, f (a + s • u) ∈ worldline a u := by
      intro s; rw [← himg]; exact Set.mem_image_of_mem f (wl_mem a u s)
    obtain ⟨t₀, ht₀⟩ := wl_iff.1 (hmem 0)
    obtain ⟨t₁, ht₁⟩ := wl_iff.1 (hmem 1)
    have hLu : c • L u = (t₁ - t₀) • u := by
      have e : f (a + (1 : ℝ) • u) - f (a + (0 : ℝ) • u) = c • L u := by
        rw [hfx, hfx, one_smul, zero_smul, add_zero, map_add, smul_add]; abel
      rw [← e, ht₁, ht₀]; module
    have hu0 : u ≠ 0 := by
      intro h0; rw [h0, quad_eq_mB, mB_zero_left] at hu; exact lt_irrefl _ hu
    have hκ : t₁ - t₀ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hLu
      have hL0 : L u = 0 := (smul_eq_zero.1 hLu).resolve_left hc.ne'
      exact hu0 (inj_of_quad hL (hL0.trans (map_zero L).symm))
    have hu' : u = (c / (t₁ - t₀)) • L u := by
      rw [div_eq_inv_mul, ← smul_smul, hLu, smul_smul, inv_mul_cancel₀ hκ, one_smul]
    show mB (y - x) u = 0 ↔ mB (f y - f x) u = 0
    have e : f y - f x = c • L (y - x) := by rw [hfx, hfx, map_sub, smul_sub]; abel
    have e2 : mB (c • L (y - x)) u = (c * (c / (t₁ - t₀))) * mB (y - x) u := by
      conv_lhs => rw [hu']
      rw [mB_smul_left, mB_smul_right, lorentz_mB hL]; ring
    have hcκ : c * (c / (t₁ - t₀)) ≠ 0 := mul_ne_zero hc.ne' (div_ne_zero hc.ne' hκ)
    rw [e, e2, mul_eq_zero, or_iff_right hcκ]
  · obtain ⟨e, he⟩ := exists_unit hn
    obtain ⟨v, hv⟩ : ∃ v : Spacetime n, v = (0, e) := ⟨_, rfl⟩
    refine ⟨a, wl_zero a u, a + perpU u v, fun hmem => ?_, ?_⟩
    · have hmem' : a + ((0 : ℝ) • u + perpU u v) ∈ worldline a u := by
        rwa [zero_smul, zero_add]
      have h0 := (wl_add_iff hQ (wl_zero a u) (perpU_orth hQ v)).1 hmem'
      have hv' : v = (mB v u / minkowskiQuad u) • u := by
        have := perpU_decomp u v
        rwa [h0, add_zero] at this
      have hq : minkowskiQuad v = -1 := by rw [hv]; simp [minkowskiQuad, he]
      have hq' : 0 ≤ minkowskiQuad v := by
        rw [hv', quad_smul]; exact mul_nonneg (sq_nonneg _) hu.le
      linarith
    · show mB (a + perpU u v - a) u = 0
      rw [add_sub_cancel_left]; exact perpU_orth hQ v
  · refine ⟨a, a + u, ?_⟩
    show ¬ mB (a + u - a) u = 0
    rw [add_sub_cancel_left, ← quad_eq_mB]; exact hQ

/-- `z` receives a light signal sent from `x`: `z` is on the future light cone of `x`. -/
def LightReaches (x z : Spacetime n) : Prop := CausalLE x z ∧ minkowskiQuad (z - x) = 0

/-- Simultaneity by received light signals: light from `x` and light from `y` reach the observer
at the same event. -/
def SignalSimul (a u : Spacetime n) (x y : Spacetime n) : Prop :=
  ∃ s : ℝ, LightReaches x (a + s • u) ∧ LightReaches y (a + s • u)

/-- A causal automorphism of the time-oriented causal order that keeps the observer's
worldline. -/
def IsOrientedObserverAut (a u : Spacetime n) (f : Spacetime n → Spacetime n) : Prop :=
  Function.Bijective f ∧ (∀ x y, CausalLE x y ↔ CausalLE (f x) (f y)) ∧
    f '' worldline a u = worldline a u

namespace MalamentAux

open ZeemanAux

/-! ### Light signals reaching the worldline -/

lemma quad_pos_of {u : Spacetime n} (hu : ‖u.2‖ < u.1) : 0 < minkowskiQuad u := by
  have h0 := norm_nonneg u.2
  have : 0 < (u.1 - ‖u.2‖) * (u.1 + ‖u.2‖) := mul_pos (by linarith) (by linarith)
  unfold minkowskiQuad; nlinarith

lemma mB_pos_of_InK {p u : Spacetime n} (hp : InK p) (hp1 : 0 < p.1) (hu : ‖u.2‖ < u.1) :
    0 < mB p u := by
  unfold InK at hp
  unfold mB
  have h1 := real_inner_le_norm p.2 u.2
  have h2 : ‖p.2‖ * ‖u.2‖ ≤ p.1 * ‖u.2‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have h3 : p.1 * ‖u.2‖ < p.1 * u.1 := mul_lt_mul_of_pos_left hu hp1
  linarith

/-- Light from every event reaches the worldline. -/
lemma exists_reach {a u : Spacetime n} (hu : ‖u.2‖ < u.1) (x : Spacetime n) :
    ∃ s : ℝ, LightReaches x (a + s • u) := by
  have hQu := quad_pos_of hu
  obtain ⟨α, w, hw, rfl⟩ := decomp_pt hQu.ne' a x
  have hnn : 0 ≤ -minkowskiQuad w / minkowskiQuad u :=
    div_nonneg (by linarith [orth_quad_nonpos hQu hw]) hQu.le
  obtain ⟨σ, hσ0, hσ2⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ σ ^ 2 = -minkowskiQuad w / minkowskiQuad u :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt hnn⟩
  refine ⟨α + σ, ?_⟩
  have e : a + (α + σ) • u - (a + (α • u + w)) = σ • u - w := by module
  have hQ0 : minkowskiQuad (σ • u - w) = 0 := by
    rw [quad_sub, quad_smul, mB_smul_left, mB_comm u w, hw, hσ2, div_mul_cancel₀ _ hQu.ne']
    ring
  have hB : mB (σ • u - w) u = σ * minkowskiQuad u := by
    rw [mB_sub_left, mB_smul_left, hw, ← quad_eq_mB, sub_zero]
  have hK : InK (σ • u - w) := by
    refine InK_of_sq ?_ hQ0.symm.le
    by_contra hneg
    have hneg' := not_le.1 hneg
    have hK' : InK (-(σ • u - w)) :=
      InK_of_sq (by simp only [Prod.fst_neg]; linarith) (by rw [quad_neg]; exact hQ0.symm.le)
    have := mB_pos_of_InK hK' (by simp only [Prod.fst_neg]; linarith) hu
    rw [mB_neg_left, hB] at this
    linarith [mul_nonneg hσ0 hQu.le]
  exact ⟨by rw [causalLE_iff_InK, e]; exact hK, by rw [e]; exact hQ0⟩

lemma reach_not_lt {a u x : Spacetime n} (hu : ‖u.2‖ < u.1) {s t : ℝ}
    (hs : LightReaches x (a + s • u)) (ht : LightReaches x (a + t • u)) : ¬ s < t := by
  intro hst
  have hQu := quad_pos_of hu
  have huK : InK u := hu.le
  obtain ⟨hK, hQ0⟩ := hs
  obtain ⟨-, hQ1⟩ := ht
  have e : a + t • u - x = (a + s • u - x) + (t - s) • u := by module
  rw [e, quad_add, hQ0, quad_smul, mB_smul_right] at hQ1
  have hB : 0 ≤ mB (a + s • u - x) u := mB_nonneg_of_InK ((causalLE_iff_InK _ _).1 hK) huK
  have h1 : 0 < (t - s) ^ 2 * minkowskiQuad u := mul_pos (pow_pos (sub_pos.2 hst) 2) hQu
  have h2 : 0 ≤ (t - s) * mB (a + s • u - x) u := mul_nonneg (sub_pos.2 hst).le hB
  linarith

/-- Light from an event reaches the worldline only once. -/
lemma reach_unique {a u x : Spacetime n} (hu : ‖u.2‖ < u.1) {s t : ℝ}
    (hs : LightReaches x (a + s • u)) (ht : LightReaches x (a + t • u)) : s = t :=
  le_antisymm (not_lt.1 (reach_not_lt hu ht hs)) (not_lt.1 (reach_not_lt hu hs ht))

end MalamentAux

open MalamentAux ZeemanAux in
/-- **Time reversal is essential (Sarkar-Stachel).** With the time-oriented causal order, the
uniqueness fails: simultaneity by received light signals is an equivalence relation, invariant
under every time-oriented causal automorphism keeping the worldline, nontrivial and not
universal, yet it is not standard simultaneity. -/
theorem malament_needs_time_reversal (hn : 2 ≤ n) (a u : Spacetime n) (hu : ‖u.2‖ < u.1) :
    Equivalence (SignalSimul a u) ∧
    (∀ f, IsOrientedObserverAut a u f →
      ∀ x y, SignalSimul a u x y ↔ SignalSimul a u (f x) (f y)) ∧
    (∃ x ∈ worldline a u, ∃ y ∉ worldline a u, SignalSimul a u x y) ∧
    (∃ x y, ¬ SignalSimul a u x y) ∧
    ∃ x y, SignalSimul a u x y ∧ ¬ StdSimul u x y := by
  have hQu := quad_pos_of hu
  -- a light signal `k` arriving at the event `a + u` of the worldline
  obtain ⟨e, he⟩ := exists_unit (show 1 ≤ n by omega)
  obtain ⟨k, hk⟩ : ∃ k : Spacetime n, k = (1, e) := ⟨_, rfl⟩
  have hkK : InK k := by rw [hk]; exact le_of_eq he
  have hkQ : minkowskiQuad k = 0 := by rw [hk]; simp [minkowskiQuad, he]
  have hk1 : 0 < k.1 := by rw [hk]; exact one_pos
  have hkB : 0 < mB k u := mB_pos_of_InK hkK hk1 hu
  have hx : LightReaches (a + (1 : ℝ) • u) (a + (1 : ℝ) • u) := by
    refine ⟨?_, ?_⟩
    · rw [causalLE_iff_InK, sub_self]; simp [InK]
    · rw [sub_self, quad_eq_mB, mB_zero_left]
  have hy : LightReaches (a + (1 : ℝ) • u - k) (a + (1 : ℝ) • u) := by
    refine ⟨?_, ?_⟩
    · rw [causalLE_iff_InK, sub_sub_cancel]; exact hkK
    · rw [sub_sub_cancel]; exact hkQ
  have hss : SignalSimul a u (a + (1 : ℝ) • u) (a + (1 : ℝ) • u - k) := ⟨1, hx, hy⟩
  have hyO : a + (1 : ℝ) • u - k ∉ worldline a u := by
    intro hm
    obtain ⟨t, ht⟩ := wl_iff.1 hm
    have hk' : k = (1 - t) • u := by
      have e' : k = a + (1 : ℝ) • u - (a + (1 : ℝ) • u - k) := by abel
      rw [e', ht]; module
    have h0 : (1 - t) ^ 2 * minkowskiQuad u = 0 := by rw [← quad_smul, ← hk', hkQ]
    have h1 : 1 - t = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 h0).resolve_right hQu.ne')
    rw [h1, zero_smul] at hk'
    rw [hk'] at hk1
    exact lt_irrefl _ hk1
  have hnstd : ¬ StdSimul u (a + (1 : ℝ) • u) (a + (1 : ℝ) • u - k) := by
    unfold StdSimul
    rw [mInner_eq, sub_sub_cancel_left, mB_neg_left]
    exact neg_ne_zero.2 hkB.ne'
  refine ⟨⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩, ?_,
    ⟨_, wl_mem a u 1, _, hyO, hss⟩, ?_, ⟨_, _, hss, hnstd⟩⟩
  · obtain ⟨s, hs⟩ := exists_reach (a := a) hu x
    exact ⟨s, hs, hs⟩
  · obtain ⟨s, h1, h2⟩ := h
    exact ⟨s, h2, h1⟩
  · obtain ⟨s, hx1, hy1⟩ := h1
    obtain ⟨t, hy2, hz2⟩ := h2
    have hst := reach_unique hu hy1 hy2
    subst hst
    exact ⟨s, hx1, hz2⟩
  · intro f hf x y
    obtain ⟨hbij, hcaus, himg⟩ := hf
    obtain ⟨c, hc, L, hL, b, hfx⟩ := zeeman hn f hbij hcaus
    have hLR : ∀ x z, LightReaches x z ↔ LightReaches (f x) (f z) := by
      intro x z
      have e' : f z - f x = c • L (z - x) := by rw [hfx, hfx, map_sub, smul_sub]; abel
      unfold LightReaches
      rw [e', quad_smul, hL.1, ← hcaus x z]
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, mul_zero]⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (mul_eq_zero.1 h2).resolve_left hc2⟩
    have hmem : ∀ s : ℝ, f (a + s • u) ∈ worldline a u := by
      intro s; rw [← himg]; exact Set.mem_image_of_mem f (wl_mem a u s)
    constructor
    · rintro ⟨s, h1, h2⟩
      obtain ⟨t, ht⟩ := wl_iff.1 (hmem s)
      refine ⟨t, ?_, ?_⟩
      · rw [← ht]; exact (hLR _ _).1 h1
      · rw [← ht]; exact (hLR _ _).1 h2
    · rintro ⟨t, h1, h2⟩
      have hm : a + t • u ∈ f '' worldline a u := by rw [himg]; exact wl_mem a u t
      obtain ⟨z, hz, hfz⟩ := hm
      obtain ⟨s, rfl⟩ := wl_iff.1 hz
      refine ⟨s, (hLR _ _).2 ?_, (hLR _ _).2 ?_⟩
      · rw [hfz]; exact h1
      · rw [hfz]; exact h2
  · refine ⟨a, a + u, ?_⟩
    rintro ⟨s, ⟨-, h1⟩, ⟨-, h2⟩⟩
    have e1 : a + s • u - a = s • u := by abel
    have e2 : a + s • u - (a + u) = (s - 1) • u := by module
    rw [e1, quad_smul] at h1
    rw [e2, quad_smul] at h2
    have hs : s = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 h1).resolve_right hQu.ne')
    have hs' : s - 1 = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 h2).resolve_right hQu.ne')
    linarith

end Physics

#print axioms Physics.malament
#print axioms Physics.malament_causal
#print axioms Physics.stdSimul_properties
#print axioms Physics.malament_needs_time_reversal
