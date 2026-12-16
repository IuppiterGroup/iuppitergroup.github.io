-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import Mathlib

/-!
# Wigner's symmetry theorem

A map `T` on a finite-dimensional complex inner product space that preserves the modulus of every
inner product agrees, up to a phase at each vector, with a linear or a conjugate-linear isometry.

Proof (coordinate proof in the style of Bargmann). Fix an orthonormal basis `e` and an index `i0`.
The vectors `T (e k)` form an orthonormal basis; re-phase them to `g k` so that `T (e i0 + e k)` has
equal `g i0`- and `g k`-coordinates. Writing `Y x k = ⟪g k, T x⟫` and `X x k = ⟪e k, x⟫`, one has
`‖Y x k‖ = ‖X x k‖`, and the test vectors `e i0 + e k`, `e i0 + I • e k` show that
`conj (Y x i0) * Y x k` equals `conj (X x i0) * X x k` or its conjugate, with the choice depending
only on `k`. The test vectors `e i0 + e j + e k`, `e i0 + I • e j + I • e k` show the choice is the
same for all `k`. This gives `‖⟪U x, T x⟫‖ = ‖x‖²` for the (semi)linear isometry
`U x = ∑ σ (X x k) • g k` (`σ` the identity or conjugation), first when `X x i0 ≠ 0` and then for
all `x` (using `e i0 + x`); equality in Cauchy–Schwarz then gives `T x = c • U x`.
-/

open scoped InnerProductSpace ComplexConjugate

namespace Physics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Elementary complex-number facts -/

private lemma normSq_eq_of_norm_eq {z w : ℂ} (h : ‖z‖ = ‖w‖) :
    Complex.normSq z = Complex.normSq w := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]

private lemma cx_gram_id {p q p' q' : ℂ} (hp : ‖p‖ = ‖p'‖) (hq : ‖q‖ = ‖q'‖)
    (h1 : ‖p + q‖ = ‖p' + q'‖) (h2 : ‖p - Complex.I * q‖ = ‖p' - Complex.I * q'‖) :
    conj p * q = conj p' * q' := by
  have hp := normSq_eq_of_norm_eq hp
  have hq := normSq_eq_of_norm_eq hq
  have h1 := normSq_eq_of_norm_eq h1
  have h2 := normSq_eq_of_norm_eq h2
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hp hq h1 h2
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  · linear_combination (h1 - hp - hq) / 2
  · linear_combination (h2 - hp - hq) / 2

private lemma cx_gram_conj {p q p' q' : ℂ} (hp : ‖p‖ = ‖p'‖) (hq : ‖q‖ = ‖q'‖)
    (h1 : ‖p + q‖ = ‖p' + q'‖) (h2 : ‖p + Complex.I * q‖ = ‖p' - Complex.I * q'‖) :
    conj p * q = p' * conj q' := by
  have hp := normSq_eq_of_norm_eq hp
  have hq := normSq_eq_of_norm_eq hq
  have h1 := normSq_eq_of_norm_eq h1
  have h2 := normSq_eq_of_norm_eq h2
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hp hq h1 h2
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  · linear_combination (h1 - hp - hq) / 2
  · linear_combination (hp + hq - h2) / 2

private lemma cx_dich {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ‖a + b‖ = ‖1 + Complex.I‖) : b = Complex.I * a ∨ b = -Complex.I * a := by
  have ha' : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq, ha]; norm_num
  have hb' : Complex.normSq b = 1 := by rw [Complex.normSq_eq_norm_sq, hb]; norm_num
  have hab' := normSq_eq_of_norm_eq hab
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im] at ha' hb' hab'
  have e3 : a.re * b.re + a.im * b.im = 0 := by linear_combination (hab' - ha' - hb') / 2
  have e4 : (b.re * a.im - b.im * a.re) ^ 2 = 1 := by
    linear_combination (a.re * a.re + a.im * a.im) * hb' + ha' - (a.re * b.re + a.im * b.im) * e3
  have e5 : (b.re * a.im - b.im * a.re - 1) * (b.re * a.im - b.im * a.re + 1) = 0 := by
    linear_combination e4
  rcases mul_eq_zero.mp e5 with h | h
  · right
    have hs : (b.re - a.im) ^ 2 + (b.im + a.re) ^ 2 = 0 := by
      linear_combination hb' + ha' - 2 * h
    have h1 : (b.re - a.im) ^ 2 = 0 := by
      linarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
    have h2 : (b.im + a.re) ^ 2 = 0 := by
      linarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
    have h1' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    have h2' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    apply Complex.ext <;> simp <;> linarith
  · left
    have hs : (b.re + a.im) ^ 2 + (b.im - a.re) ^ 2 = 0 := by
      linear_combination hb' + ha' + 2 * h
    have h1 : (b.re + a.im) ^ 2 = 0 := by
      linarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
    have h2 : (b.im - a.re) ^ 2 = 0 := by
      linarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
    have h1' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    have h2' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    apply Complex.ext <;> simp <;> linarith

private lemma cx_solve {α y z : ℂ} (hα : ‖α‖ = 1) (h : conj α * y = z) : y = z * α := by
  have h1 : α * conj α = 1 := by rw [Complex.mul_conj', hα]; norm_num
  calc y = (α * conj α) * y := by rw [h1, one_mul]
    _ = (conj α * y) * α := by ring
    _ = z * α := by rw [h]

private lemma cx_phase {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) : A = conj (B / A) * B := by
  have hA1 : A * conj A = 1 := by rw [Complex.mul_conj', hA]; norm_num
  have hB1 : conj B * B = 1 := by rw [Complex.conj_mul', hB]; norm_num
  have hA0 : conj A ≠ 0 := by
    intro h; rw [h, mul_zero] at hA1; exact zero_ne_one hA1
  rw [map_div₀, div_mul_eq_mul_div, eq_div_iff hA0]
  linear_combination hA1 - hB1

/-! ### Generalities -/

private lemma norm_T_eq {T : H → H} (hT : ∀ x y, ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (x : H) :
    ‖T x‖ = ‖x‖ := by
  have h := hT x x
  simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

private lemma parseval_g {ι : Type*} [Fintype ι] (g : OrthonormalBasis ι ℂ H) (a b : H) :
    ⟪a, b⟫_ℂ = ∑ m, conj ⟪g m, a⟫_ℂ * ⟪g m, b⟫_ℂ := by
  rw [← g.sum_inner_mul_inner a b]
  simp only [inner_conj_symm]

private lemma sum_three {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℂ} {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : ∀ m, m ≠ a → m ≠ b → m ≠ c → f m = 0) :
    ∑ m, f m = f a + f b + f c := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) (fun m _ hm => ?_)]
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact h m hm.1 hm.2.1 hm.2.2

/-- If `‖⟪U x, T x⟫‖ = ‖x‖²` for an isometry `U` and a norm-preserving `T`, then `T x` is a
unimodular multiple of `U x` (equality case of Cauchy–Schwarz). -/
private lemma finish_of_inner {σ : ℂ →+* ℂ} [RingHomIsometric σ] (T : H → H)
    (hTn : ∀ x, ‖T x‖ = ‖x‖) (U : H →ₛₗᵢ[σ] H) (x : H) (h : ‖⟪U x, T x⟫_ℂ‖ = ‖x‖ ^ 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ T x = c • U x := by
  by_cases hx : x = 0
  · refine ⟨1, by simp, ?_⟩
    have h1 : T x = 0 := by rw [← norm_eq_zero, hTn, hx, norm_zero]
    rw [h1, hx, map_zero, smul_zero]
  · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hU : U x ≠ 0 := by rw [← norm_ne_zero_iff, U.norm_map]; exact hx'
    have hTx : T x ≠ 0 := by rw [← norm_ne_zero_iff, hTn]; exact hx'
    obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff hU hTx).mp (by rw [h, U.norm_map, hTn, sq])
    refine ⟨r, ?_, hr⟩
    have h2 := congrArg norm hr
    rw [norm_smul, U.norm_map, hTn] at h2
    exact mul_right_cancel₀ hx' (h2.symm.trans (one_mul _).symm)

/-! ### The core argument -/

section Core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The (semi)linear isometry `x ↦ ∑ σ ⟪e k, x⟫ • g k`. -/
private noncomputable def mkU (σ : ℂ →+* ℂ) [RingHomIsometric σ] (e g : OrthonormalBasis ι ℂ H) :
    H →ₛₗᵢ[σ] H where
  toFun x := ∑ k, σ ⟪e k, x⟫_ℂ • g k
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_smul, Finset.smul_sum]
  norm_map' x := by
    show ‖∑ k, σ ⟪e k, x⟫_ℂ • g k‖ = ‖x‖
    have h1 : ∀ k, ⟪g k, ∑ j, σ ⟪e j, x⟫_ℂ • g j⟫_ℂ = σ ⟪e k, x⟫_ℂ := fun k =>
      g.orthonormal.inner_right_fintype _ k
    have h2 := g.sum_sq_norm_inner_right (∑ j, σ ⟪e j, x⟫_ℂ • g j)
    simp only [h1, RingHomIsometric.norm_map, e.sum_sq_norm_inner_right] at h2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2.symm

omit [DecidableEq ι] in
private lemma mkU_apply (σ : ℂ →+* ℂ) [RingHomIsometric σ] (e g : OrthonormalBasis ι ℂ H)
    (x : H) : mkU σ e g x = ∑ k, σ ⟪e k, x⟫_ℂ • g k := rfl

variable (T : H → H) (e g : OrthonormalBasis ι ℂ H) (i0 : ι)

private lemma core_R (hT : ∀ x y, ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖)
    (hg1 : ∀ x k, ‖⟪g k, T x⟫_ℂ‖ = ‖⟪e k, x⟫_ℂ‖)
    (hg3 : ∀ k, ⟪g i0, T (e i0 + e k)⟫_ℂ = ⟪g k, T (e i0 + e k)⟫_ℂ)
    {k : ι} (hk : k ≠ i0) (x : H) :
    ‖⟪g i0, T x⟫_ℂ + ⟪g k, T x⟫_ℂ‖ = ‖⟪e i0, x⟫_ℂ + ⟪e k, x⟫_ℂ‖ := by
  have hsum : ⟪T (e i0 + e k), T x⟫_ℂ =
      conj ⟪g i0, T (e i0 + e k)⟫_ℂ * (⟪g i0, T x⟫_ℂ + ⟪g k, T x⟫_ℂ) := by
    rw [parseval_g g (T _) (T x), Fintype.sum_eq_add i0 k (Ne.symm hk), ← hg3 k, mul_add]
    rintro m ⟨hm1, hm2⟩
    have : ⟪g m, T (e i0 + e k)⟫_ℂ = 0 := by
      rw [← norm_eq_zero, hg1]; simp [e.inner_eq_ite, hm1, hm2]
    simp [this]
  have hγ : ‖⟪g i0, T (e i0 + e k)⟫_ℂ‖ = 1 := by
    rw [hg1]; simp [e.inner_eq_ite, Ne.symm hk]
  have h := hT (e i0 + e k) x
  rw [hsum, norm_mul, Complex.norm_conj, hγ, one_mul, inner_add_left] at h
  exact h

private lemma core_D (hT : ∀ x y, ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖)
    (hg1 : ∀ x k, ‖⟪g k, T x⟫_ℂ‖ = ‖⟪e k, x⟫_ℂ‖)
    (hg3 : ∀ k, ⟪g i0, T (e i0 + e k)⟫_ℂ = ⟪g k, T (e i0 + e k)⟫_ℂ)
    {k : ι} (hk : k ≠ i0) :
    ⟪g k, T (e i0 + Complex.I • e k)⟫_ℂ = Complex.I * ⟪g i0, T (e i0 + Complex.I • e k)⟫_ℂ ∨
    ⟪g k, T (e i0 + Complex.I • e k)⟫_ℂ = -Complex.I * ⟪g i0, T (e i0 + Complex.I • e k)⟫_ℂ := by
  have h := core_R T e g i0 hT hg1 hg3 hk (e i0 + Complex.I • e k)
  apply cx_dich
  · rw [hg1]; simp [e.inner_eq_ite, Ne.symm hk]
  · rw [hg1]; simp [e.inner_eq_ite, hk]
  · rw [h]; simp [e.inner_eq_ite, hk, Ne.symm hk]

private lemma core_S (hT : ∀ x y, ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖)
    (hg1 : ∀ x k, ‖⟪g k, T x⟫_ℂ‖ = ‖⟪e k, x⟫_ℂ‖) {k : ι} (hk : k ≠ i0) (x : H) :
    ‖conj ⟪g i0, T (e i0 + Complex.I • e k)⟫_ℂ * ⟪g i0, T x⟫_ℂ +
        conj ⟪g k, T (e i0 + Complex.I • e k)⟫_ℂ * ⟪g k, T x⟫_ℂ‖ =
      ‖⟪e i0, x⟫_ℂ - Complex.I * ⟪e k, x⟫_ℂ‖ := by
  have h := hT (e i0 + Complex.I • e k) x
  rw [parseval_g g (T _) (T x), Fintype.sum_eq_add i0 k (Ne.symm hk)] at h
  · rw [h, inner_add_left, inner_smul_left, Complex.conj_I]
    congr 1
    ring
  · rintro m ⟨hm1, hm2⟩
    have : ⟪g m, T (e i0 + Complex.I • e k)⟫_ℂ = 0 := by
      rw [← norm_eq_zero, hg1]
      simp [e.inner_eq_ite, hm1, hm2]
    simp [this]

private lemma core_GA (hT : ∀ x y, ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖)
    (hg1 : ∀ x k, ‖⟪g k, T x⟫_ℂ‖ = ‖⟪e k, x⟫_ℂ‖)
    (hg3 : ∀ k, ⟪g i0, T (e i0 + e k)⟫_ℂ = ⟪g k, T (e i0 + e k)⟫_ℂ)
    {k : ι} (hk : k ≠ i0)
    (hA : ⟪g k, T (e i0 + Complex.I • e k)⟫_ℂ =
      Complex.I * ⟪g i0, T (e i0 + Complex.I • e k)⟫_ℂ) (x : H) :
    conj ⟪g i0, T x⟫_ℂ * ⟪g k, T x⟫_ℂ = conj ⟪e i0, x⟫_ℂ * ⟪e k, x⟫_ℂ := by
  have hS := core_S T e g i0 hT hg1 hk x
  have ha : ‖⟪g i0, T (e i0 + Complex.I • e k)⟫_ℂ‖ = 1 := by
    rw [hg1]; simp [e.inner_eq_ite, Ne.symm hk]
  rw [hA] at hS
  have h1 : ∀ a p q : ℂ, conj a * p + conj (Complex.I * a) * q =
      conj a * (p - Complex.I * q) := by
    intro a p q; simp only [map_mul, Complex.conj_I]; ring
  rw [h1, norm_mul, Complex.norm_conj, ha, one_mul] at hS
  exact cx_gram_id (hg1 x i0) (hg1 x k) (core_R T e g i0 hT hg1 hg3 hk x) hS

private lemma core_GB (hT : ∀ x y, ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖)
    (hg1 : ∀ x k, ‖⟪g k, T x⟫_ℂ‖ = ‖⟪e k, x⟫_ℂ‖)
    (hg3 : ∀ k, ⟪g i0, T (e i0 + e k)⟫_ℂ = ⟪g k, T (e i0 + e k)⟫_ℂ)
    {k : ι} (hk : k ≠ i0)
    (hB : ⟪g k, T (e i0 + Complex.I • e k)⟫_ℂ =
      -Complex.I * ⟪g i0, T (e i0 + Complex.I • e k)⟫_ℂ) (x : H) :
    conj ⟪g i0, T x⟫_ℂ * ⟪g k, T x⟫_ℂ = ⟪e i0, x⟫_ℂ * conj ⟪e k, x⟫_ℂ := by
  have hS := core_S T e g i0 hT hg1 hk x
  have ha : ‖⟪g i0, T (e i0 + Complex.I • e k)⟫_ℂ‖ = 1 := by
    rw [hg1]; simp [e.inner_eq_ite, Ne.symm hk]
  rw [hB] at hS
  have h1 : ∀ a p q : ℂ, conj a * p + conj (-Complex.I * a) * q =
      conj a * (p + Complex.I * q) := by
    intro a p q; simp only [map_mul, map_neg, Complex.conj_I]; ring
  rw [h1, norm_mul, Complex.norm_conj, ha, one_mul] at hS
  exact cx_gram_conj (hg1 x i0) (hg1 x k) (core_R T e g i0 hT hg1 hg3 hk x) hS

/-- The two kinds of behaviour cannot occur in two different directions. -/
private lemma core_cons (hT : ∀ x y, ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖)
    (hg1 : ∀ x k, ‖⟪g k, T x⟫_ℂ‖ = ‖⟪e k, x⟫_ℂ‖)
    {j k : ι} (hj : j ≠ i0) (hk : k ≠ i0) (hjk : j ≠ k)
    (hA : ∀ x, conj ⟪g i0, T x⟫_ℂ * ⟪g j, T x⟫_ℂ = conj ⟪e i0, x⟫_ℂ * ⟪e j, x⟫_ℂ)
    (hB : ∀ x, conj ⟪g i0, T x⟫_ℂ * ⟪g k, T x⟫_ℂ = ⟪e i0, x⟫_ℂ * conj ⟪e k, x⟫_ℂ) :
    False := by
  obtain ⟨x, hx⟩ : ∃ x, x = e i0 + Complex.I • e j + Complex.I • e k := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = e i0 + e j + e k := ⟨_, rfl⟩
  have hj' := Ne.symm hj
  have hk' := Ne.symm hk
  have hjk' := Ne.symm hjk
  have hx0 : ⟪e i0, x⟫_ℂ = 1 := by
    simp [hx, e.inner_eq_ite, hj', hk']
  have hxj : ⟪e j, x⟫_ℂ = Complex.I := by
    simp [hx, e.inner_eq_ite, hj, hjk]
  have hxk : ⟪e k, x⟫_ℂ = Complex.I := by
    simp [hx, e.inner_eq_ite, hk, hjk']
  have hx'0 : ⟪e i0, x'⟫_ℂ = 1 := by
    simp [hx', e.inner_eq_ite, hj', hk']
  have hx'j : ⟪e j, x'⟫_ℂ = 1 := by
    simp [hx', e.inner_eq_ite, hj, hjk]
  have hx'k : ⟪e k, x'⟫_ℂ = 1 := by
    simp [hx', e.inner_eq_ite, hk, hjk']
  have hα : ‖⟪g i0, T x⟫_ℂ‖ = 1 := by rw [hg1, hx0, norm_one]
  have hβ : ‖⟪g i0, T x'⟫_ℂ‖ = 1 := by rw [hg1, hx'0, norm_one]
  have hYj : ⟪g j, T x⟫_ℂ = Complex.I * ⟪g i0, T x⟫_ℂ :=
    cx_solve hα (by rw [hA, hx0, hxj, map_one, one_mul])
  have hYk : ⟪g k, T x⟫_ℂ = -Complex.I * ⟪g i0, T x⟫_ℂ :=
    cx_solve hα (by rw [hB, hx0, hxk, Complex.conj_I, one_mul])
  have hY'j : ⟪g j, T x'⟫_ℂ = 1 * ⟪g i0, T x'⟫_ℂ :=
    cx_solve hβ (by rw [hA, hx'0, hx'j, map_one, one_mul])
  have hY'k : ⟪g k, T x'⟫_ℂ = 1 * ⟪g i0, T x'⟫_ℂ :=
    cx_solve hβ (by rw [hB, hx'0, hx'k, map_one, one_mul])
  have hzero : ∀ y : H, (∀ m, m ≠ i0 → m ≠ j → m ≠ k → ⟪e m, y⟫_ℂ = 0) →
      ∀ m, m ≠ i0 → m ≠ j → m ≠ k → ⟪g m, T y⟫_ℂ = 0 := by
    intro y hy m h1 h2 h3
    rw [← norm_eq_zero, hg1, hy m h1 h2 h3, norm_zero]
  have hxz : ∀ m, m ≠ i0 → m ≠ j → m ≠ k → ⟪e m, x⟫_ℂ = 0 := by
    intro m h1 h2 h3
    simp [hx, e.inner_eq_ite, h1, h2, h3]
  have hsum : ⟪T x', T x⟫_ℂ = conj ⟪g i0, T x'⟫_ℂ * ⟪g i0, T x⟫_ℂ := by
    rw [parseval_g g (T x') (T x), sum_three hj' hk' hjk]
    · rw [hYj, hYk, hY'j, hY'k]; ring
    · intro m h1 h2 h3
      rw [hzero x hxz m h1 h2 h3, mul_zero]
  have hin : ⟪x', x⟫_ℂ = 1 + 2 * Complex.I := by
    simp [hx, hx', e.inner_eq_ite,
      hj, hk, hjk, hj', hk', hjk']
    ring
  have h := hT x' x
  rw [hsum, hin, norm_mul, Complex.norm_conj, hα, hβ, mul_one] at h
  have h2 : Complex.normSq (1 + 2 * Complex.I) = 1 := by
    rw [Complex.normSq_eq_norm_sq, ← h]; norm_num
  simp [Complex.normSq_apply] at h2

variable {T e g i0}

omit [DecidableEq ι] in
private lemma core_main {σ : ℂ →+* ℂ} [RingHomIsometric σ]
    (hg1 : ∀ x k, ‖⟪g k, T x⟫_ℂ‖ = ‖⟪e k, x⟫_ℂ‖)
    (hGC : ∀ x k, conj ⟪g i0, T x⟫_ℂ * ⟪g k, T x⟫_ℂ = conj (σ ⟪e i0, x⟫_ℂ) * σ ⟪e k, x⟫_ℂ)
    (x : H) (hx : ⟪e i0, x⟫_ℂ ≠ 0) : ‖⟪mkU σ e g x, T x⟫_ℂ‖ = ‖x‖ ^ 2 := by
  have h1 : ⟪mkU σ e g x, T x⟫_ℂ = ∑ k, conj (σ ⟪e k, x⟫_ℂ) * ⟪g k, T x⟫_ℂ := by
    rw [mkU_apply, sum_inner]
    simp only [inner_smul_left]
  have h2 : conj ⟪g i0, T x⟫_ℂ * ⟪mkU σ e g x, T x⟫_ℂ =
      conj (σ ⟪e i0, x⟫_ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, Finset.mul_sum, ← e.sum_sq_norm_inner_right x]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc conj ⟪g i0, T x⟫_ℂ * (conj (σ ⟪e k, x⟫_ℂ) * ⟪g k, T x⟫_ℂ)
        = conj (σ ⟪e k, x⟫_ℂ) * (conj ⟪g i0, T x⟫_ℂ * ⟪g k, T x⟫_ℂ) := by ring
      _ = conj (σ ⟪e k, x⟫_ℂ) * (conj (σ ⟪e i0, x⟫_ℂ) * σ ⟪e k, x⟫_ℂ) := by rw [hGC]
      _ = conj (σ ⟪e i0, x⟫_ℂ) * (conj (σ ⟪e k, x⟫_ℂ) * σ ⟪e k, x⟫_ℂ) := by ring
      _ = conj (σ ⟪e i0, x⟫_ℂ) * (‖⟪e k, x⟫_ℂ‖ : ℂ) ^ 2 := by
        rw [Complex.conj_mul', RingHomIsometric.norm_map]
  have h3 := congrArg norm h2
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, hg1,
    RingHomIsometric.norm_map] at h3
  have hx' : ‖⟪e i0, x⟫_ℂ‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [mul_left_cancel₀ hx' h3]
  simp

omit [DecidableEq ι] in
private lemma core_all {σ : ℂ →+* ℂ} [RingHomIsometric σ]
    (hT : ∀ x y, ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (hTn : ∀ x, ‖T x‖ = ‖x‖)
    (hg1 : ∀ x k, ‖⟪g k, T x⟫_ℂ‖ = ‖⟪e k, x⟫_ℂ‖)
    (hGC : ∀ x k, conj ⟪g i0, T x⟫_ℂ * ⟪g k, T x⟫_ℂ = conj (σ ⟪e i0, x⟫_ℂ) * σ ⟪e k, x⟫_ℂ)
    (x : H) : ‖⟪mkU σ e g x, T x⟫_ℂ‖ = ‖x‖ ^ 2 := by
  by_cases hx : ⟪e i0, x⟫_ℂ = 0
  · have hu : ⟪e i0, e i0 + x⟫_ℂ ≠ 0 := by simp [hx]
    obtain ⟨c, hc, hcu⟩ :=
      finish_of_inner T hTn (mkU σ e g) _ (core_main hg1 hGC _ hu)
    have hUe : mkU σ e g (e i0) = g i0 := by
      rw [mkU_apply, Fintype.sum_eq_single i0]
      · simp
      · intro k hk; simp [e.inner_eq_zero hk]
    have h1 := hT (e i0 + x) x
    rw [hcu, map_add (mkU σ e g), hUe, inner_smul_left, inner_add_left, norm_mul,
      Complex.norm_conj, hc, one_mul] at h1
    have hg0 : ⟪g i0, T x⟫_ℂ = 0 := by rw [← norm_eq_zero, hg1, hx, norm_zero]
    rw [hg0, zero_add] at h1
    rw [h1, inner_add_left, hx, zero_add, inner_self_eq_norm_sq_to_K]
    simp
  · exact core_main hg1 hGC x hx

variable (T e i0)

/-- Re-phasing the orthonormal basis `T (e k)`. -/
private lemma exists_g [FiniteDimensional ℂ H] (hT : ∀ x y, ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖)
    (hTn : ∀ x, ‖T x‖ = ‖x‖) :
    ∃ g : OrthonormalBasis ι ℂ H, (∀ x k, ‖⟪g k, T x⟫_ℂ‖ = ‖⟪e k, x⟫_ℂ‖) ∧
      (∀ k, ⟪g i0, T (e i0 + e k)⟫_ℂ = ⟪g k, T (e i0 + e k)⟫_ℂ) := by
  let α : ι → ℂ := fun k => ⟪T (e i0), T (e i0 + e k)⟫_ℂ
  let β : ι → ℂ := fun k => ⟪T (e k), T (e i0 + e k)⟫_ℂ
  let d : ι → ℂ := fun k => if k = i0 then 1 else β k / α k
  have hα : ∀ k, k ≠ i0 → ‖α k‖ = 1 := fun k hk => by
    simp only [α]; rw [hT]; simp [e.inner_eq_ite, Ne.symm hk]
  have hβ : ∀ k, k ≠ i0 → ‖β k‖ = 1 := fun k hk => by
    simp only [β]; rw [hT]; simp [e.inner_eq_ite, hk]
  have hd : ∀ k, ‖d k‖ = 1 := by
    intro k
    by_cases hk : k = i0
    · simp [d, hk]
    · simp only [d, hk, ite_false, norm_div, hα k hk, hβ k hk]
      norm_num
  let v : ι → H := fun k => d k • T (e k)
  have hv : Orthonormal ℂ v := by
    refine ⟨fun k => ?_, fun j k hjk => ?_⟩
    · simp [v, norm_smul, hd, hTn]
    · have h0 : ⟪T (e j), T (e k)⟫_ℂ = 0 := by
        rw [← norm_eq_zero, hT, e.inner_eq_zero hjk, norm_zero]
      simp [v, inner_smul_left, inner_smul_right, h0]
  have hcard : Fintype.card ι = Module.finrank ℂ H :=
    (Module.finrank_eq_card_basis e.toBasis).symm
  have : Nonempty ι := ⟨i0⟩
  let b := basisOfOrthonormalOfCardEqFinrank hv hcard
  have hb : Orthonormal ℂ (b : ι → H) := by
    rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hv
  let g := b.toOrthonormalBasis hb
  have hgv : ∀ k, g k = d k • T (e k) := fun k => by simp [g, b, v]
  refine ⟨g, fun x k => ?_, fun k => ?_⟩
  · rw [hgv, inner_smul_left, norm_mul, Complex.norm_conj, hd, one_mul, hT]
  · rw [hgv, hgv]
    by_cases hk : k = i0
    · rw [hk]
    · have hd0 : d i0 = 1 := by simp [d]
      have hdk : d k = β k / α k := by simp [d, hk]
      rw [hd0, one_smul, hdk, inner_smul_left]
      exact cx_phase (hα k hk) (hβ k hk)

end Core

/-- **Wigner's theorem** (vector form, map not assumed linear, continuous or onto).
If a map `T` preserves the modulus of every inner product, then `T` agrees, up to a phase
`c x` of modulus one at each vector, with a linear isometry or with a conjugate-linear isometry. -/
theorem wigner [FiniteDimensional ℂ H] (T : H → H)
    (hT : ∀ x y, ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) :
    (∃ U : H →ₗᵢ[ℂ] H, ∀ x, ∃ c : ℂ, ‖c‖ = 1 ∧ T x = c • U x) ∨
    (∃ U : H →ₗᵢ⋆[ℂ] H, ∀ x, ∃ c : ℂ, ‖c‖ = 1 ∧ T x = c • U x) := by
  classical
  have hTn : ∀ x, ‖T x‖ = ‖x‖ := norm_T_eq hT
  by_cases h0 : Module.finrank ℂ H = 0
  · left
    have hz : ∀ x : H, x = 0 := finrank_zero_iff_forall_zero.mp h0
    exact ⟨LinearIsometry.id, fun x => ⟨1, by simp, by rw [hz (T x), hz x]; simp⟩⟩
  · let e := stdOrthonormalBasis ℂ H
    let i0 : Fin (Module.finrank ℂ H) := ⟨0, Nat.pos_of_ne_zero h0⟩
    obtain ⟨g, hg1, hg3⟩ := exists_g T e i0 hT hTn
    by_cases hdir : ∃ j, j ≠ i0 ∧ ⟪g j, T (e i0 + Complex.I • e j)⟫_ℂ =
        Complex.I * ⟪g i0, T (e i0 + Complex.I • e j)⟫_ℂ
    · left
      obtain ⟨j, hj, hjA⟩ := hdir
      have hGC : ∀ x k, conj ⟪g i0, T x⟫_ℂ * ⟪g k, T x⟫_ℂ =
          conj ((RingHom.id ℂ) ⟪e i0, x⟫_ℂ) * (RingHom.id ℂ) ⟪e k, x⟫_ℂ := by
        intro x k
        simp only [RingHom.id_apply]
        by_cases hk : k = i0
        · rw [hk, Complex.conj_mul', Complex.conj_mul', hg1]
        · by_cases hjk : j = k
          · rw [← hjk]
            exact core_GA T e g i0 hT hg1 hg3 hj hjA x
          · rcases core_D T e g i0 hT hg1 hg3 hk with hkA | hkB
            · exact core_GA T e g i0 hT hg1 hg3 hk hkA x
            · exact (core_cons T e g i0 hT hg1 hj hk hjk
                (core_GA T e g i0 hT hg1 hg3 hj hjA) (core_GB T e g i0 hT hg1 hg3 hk hkB)).elim
      exact ⟨mkU (RingHom.id ℂ) e g, fun x =>
        finish_of_inner T hTn _ x (core_all hT hTn hg1 hGC x)⟩
    · right
      simp only [not_exists, not_and] at hdir
      have hGC : ∀ x k, conj ⟪g i0, T x⟫_ℂ * ⟪g k, T x⟫_ℂ =
          conj ((starRingEnd ℂ) ⟪e i0, x⟫_ℂ) * (starRingEnd ℂ) ⟪e k, x⟫_ℂ := by
        intro x k
        rw [Complex.conj_conj]
        by_cases hk : k = i0
        · rw [hk, Complex.conj_mul', Complex.mul_conj', hg1]
        · rcases core_D T e g i0 hT hg1 hg3 hk with hkA | hkB
          · exact absurd hkA (hdir k hk)
          · exact core_GB T e g i0 hT hg1 hg3 hk hkB x
      exact ⟨mkU (starRingEnd ℂ) e g, fun x =>
        finish_of_inner T hTn _ x (core_all hT hTn hg1 hGC x)⟩

/-- The transition probability between two pure states (rays), computed from any representatives. -/
noncomputable def transitionProb (p q : Projectivization ℂ H) : ℝ :=
  ‖⟪p.rep, q.rep⟫_ℂ‖ ^ 2 / (‖p.rep‖ ^ 2 * ‖q.rep‖ ^ 2)

private lemma transitionProb_mk {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) :
    transitionProb (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy) =
      ‖⟪x, y⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ y hy
  unfold transitionProb
  rw [← ha, ← hb, Units.smul_def, Units.smul_def, inner_smul_left, inner_smul_right, norm_smul,
    norm_smul, norm_mul, norm_mul, Complex.norm_conj]
  have ha0 : ‖(a : ℂ)‖ ≠ 0 := by simp
  have hb0 : ‖(b : ℂ)‖ ≠ 0 := by simp
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp

/-- A ray map induced, vector by vector up to phases, by a (semi)linear isometry `U` is the
projectivization of `U`. -/
private lemma proj_of_vec {σ : ℂ →+* ℂ} [RingHomIsometric σ]
    (f : Projectivization ℂ H → Projectivization ℂ H) (T : H → H)
    (hTdef : ∀ x (hx : x ≠ 0), T x = ((‖x‖ / ‖(f (Projectivization.mk ℂ x hx)).rep‖ : ℝ) : ℂ) •
      (f (Projectivization.mk ℂ x hx)).rep)
    (U : H →ₛₗᵢ[σ] H) (hU : ∀ x, ∃ c : ℂ, ‖c‖ = 1 ∧ T x = c • U x) :
    ∀ p, f p = Projectivization.map U.toLinearMap U.injective p := by
  intro p
  induction p using Projectivization.ind with
  | h x hx =>
    obtain ⟨c, -, hcx⟩ := hU x
    rw [Projectivization.map_mk]
    have hr0 := Projectivization.rep_nonzero (f (Projectivization.mk ℂ x hx))
    rw [← Projectivization.mk_rep (f (Projectivization.mk ℂ x hx)),
      Projectivization.mk_eq_mk_iff']
    refine ⟨((‖(f (Projectivization.mk ℂ x hx)).rep‖ / ‖x‖ : ℝ) : ℂ) * c, ?_⟩
    rw [LinearIsometry.coe_toLinearMap, mul_smul, ← hcx, hTdef x hx, smul_smul,
      ← Complex.ofReal_mul]
    have h1 : ‖(f (Projectivization.mk ℂ x hx)).rep‖ / ‖x‖ *
        (‖x‖ / ‖(f (Projectivization.mk ℂ x hx)).rep‖) = 1 := by
      have : ‖(f (Projectivization.mk ℂ x hx)).rep‖ ≠ 0 := norm_ne_zero_iff.mpr hr0
      have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      field_simp
    rw [h1, Complex.ofReal_one, one_smul]

/-- **Wigner's theorem** (ray form, as physicists state it). A map on pure states that preserves
all transition probabilities is induced by a unitary or an antiunitary operator. -/
theorem wigner_projective [FiniteDimensional ℂ H] (f : Projectivization ℂ H → Projectivization ℂ H)
    (hf : ∀ p q, transitionProb (f p) (f q) = transitionProb p q) :
    (∃ U : H →ₗᵢ[ℂ] H, ∀ p, f p = Projectivization.map U.toLinearMap U.injective p) ∨
    (∃ U : H →ₗᵢ⋆[ℂ] H, ∀ p, f p = Projectivization.map U.toLinearMap U.injective p) := by
  classical
  let T : H → H := fun x => if hx : x = 0 then 0 else
    ((‖x‖ / ‖(f (Projectivization.mk ℂ x hx)).rep‖ : ℝ) : ℂ) • (f (Projectivization.mk ℂ x hx)).rep
  have hTdef : ∀ x (hx : x ≠ 0), T x = ((‖x‖ / ‖(f (Projectivization.mk ℂ x hx)).rep‖ : ℝ) : ℂ) •
      (f (Projectivization.mk ℂ x hx)).rep := fun x hx => by simp [T, hx]
  have hT0 : T 0 = 0 := by simp [T]
  have hT : ∀ x y, ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
    intro x y
    by_cases hx : x = 0
    · rw [hx, hT0]; simp
    by_cases hy : y = 0
    · rw [hy, hT0]; simp
    have h := hf (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy)
    rw [transitionProb_mk hx hy] at h
    unfold transitionProb at h
    rw [hTdef x hx, hTdef y hy]
    obtain ⟨r, hr⟩ : ∃ r, r = (f (Projectivization.mk ℂ x hx)).rep := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = (f (Projectivization.mk ℂ y hy)).rep := ⟨_, rfl⟩
    have hr0 : ‖r‖ ≠ 0 := by rw [hr]; exact norm_ne_zero_iff.mpr (Projectivization.rep_nonzero _)
    have hs0 : ‖s‖ ≠ 0 := by rw [hs]; exact norm_ne_zero_iff.mpr (Projectivization.rep_nonzero _)
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    rw [← hr, ← hs] at h ⊢
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have key : ‖⟪r, s⟫_ℂ‖ / (‖r‖ * ‖s‖) = ‖⟪x, y⟫_ℂ‖ / (‖x‖ * ‖y‖) := by
      have h' : (‖⟪r, s⟫_ℂ‖ / (‖r‖ * ‖s‖)) ^ 2 = (‖⟪x, y⟫_ℂ‖ / (‖x‖ * ‖y‖)) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, mul_pow]; exact h
      exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h'
    calc ‖x‖ / ‖r‖ * (‖y‖ / ‖s‖ * ‖⟪r, s⟫_ℂ‖)
        = (‖x‖ * ‖y‖) * (‖⟪r, s⟫_ℂ‖ / (‖r‖ * ‖s‖)) := by ring
      _ = (‖x‖ * ‖y‖) * (‖⟪x, y⟫_ℂ‖ / (‖x‖ * ‖y‖)) := by rw [key]
      _ = ‖⟪x, y⟫_ℂ‖ := by field_simp
  rcases wigner T hT with ⟨U, hU⟩ | ⟨U, hU⟩
  · exact Or.inl ⟨U, proj_of_vec f T hTdef U hU⟩
  · exact Or.inr ⟨U, proj_of_vec f T hTdef U hU⟩

end Physics

#print axioms Physics.wigner
#print axioms Physics.transitionProb
#print axioms Physics.wigner_projective
