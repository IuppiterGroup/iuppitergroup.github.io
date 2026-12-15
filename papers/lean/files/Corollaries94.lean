-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

import OAI.LinearAlgebra.SpectralBooks.ExactExponent

/-!
# Closed forms for the exact rectangular exponent

OpenAI's formalization states the rectangular exponent as
`x + y + (max ((x + y) z - x y) 0)^2 / (4 x y z)` with the weights sorted.
Here we derive simpler closed forms from that statement:

* `(ab + bc + ca)^2 / (4abc)` whenever `1/a, 1/b, 1/c` satisfy the triangle
  inequalities, and the sum of the two largest weights otherwise;
* `ω(1, 1, k) = (2k + 1)^2 / (4k)` for `k ≥ 1/2`;
* the specific exponents used by classical algorithms.

`formalOmega F w12 w23 w31` multiplies a `⌈N^w31⌉ × ⌈N^w12⌉` matrix by a
`⌈N^w12⌉ × ⌈N^w23⌉` matrix. All formulas below are symmetric in the weights.
-/

namespace ERHCorollaries.MatMul

open OAI.LinearAlgebra.SpectralBooks

variable (F : Type*) [Field F]

/-- **Closed form.** If `1/a, 1/b, 1/c` satisfy the triangle inequalities, the exponent
of multiplying matrices with sides `N^a, N^b, N^c` is `(ab + bc + ca)^2 / (4abc)`. -/
theorem omega_closed_form (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : b * c ≤ a * (b + c)) (h2 : a * c ≤ b * (a + c)) (h3 : a * b ≤ c * (a + b)) :
    formalOmega F a b c = (a * b + b * c + c * a) ^ 2 / (4 * a * b * c) := by
  rw [rectangular_exponent]
  simp only [max_eq_left ha.le, max_eq_left hb.le, max_eq_left hc.le]
  set x := max a (max b c) with hx
  set z := min a (min b c) with hz
  set y := a + b + c - x - z with hy
  have hxpos : 0 < x := lt_of_lt_of_le ha (le_max_left _ _)
  have hzpos : 0 < z := lt_min ha (lt_min hb hc)
  have hypos : 0 < y := by
    simp only [hy, hx, hz, max_def, min_def]; split_ifs <;> linarith
  have he3 : x * y * z = a * b * c := by
    simp only [hy, hx, hz, max_def, min_def]
    split_ifs <;> first
      | ring1
      | (exfalso; linarith)
  have he2 : x * y + y * z + z * x = a * b + b * c + c * a := by
    simp only [hy, hx, hz, max_def, min_def]
    split_ifs <;> first
      | ring1
      | (exfalso; linarith)
  have hd : 0 ≤ (x + y) * z - x * y := by
    simp only [hy, hx, hz, max_def, min_def]; split_ifs <;> nlinarith
  rw [max_eq_left hd, ← he2, show 4 * a * b * c = 4 * (a * b * c) by ring, ← he3]
  field_simp
  ring

/-- Outside the triangle regime the exponent is the trivial bound, the sum of the two
largest weights. Stated here for weights ordered `x ≥ y ≥ z > 0`. -/
theorem omega_flat (x y z : ℝ) (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x)
    (hflat : (x + y) * z ≤ x * y) : formalOmega F x y z = x + y := by
  rw [rectangular_exponent]
  have hy : 0 < y := lt_of_lt_of_le hz hyz
  have hx : 0 < x := lt_of_lt_of_le hy hxy
  simp only [max_eq_left hx.le, max_eq_left hy.le, max_eq_left hz.le, max_eq_left hyz,
    max_eq_left hxy, min_eq_right hyz, min_eq_right (le_trans hyz hxy)]
  rw [show x + y + z - x - z = y by ring, max_eq_right (by linarith)]
  simp

/-- `ω(1, 1, k) = (2k + 1)^2 / (4k)` for every `k ≥ 1/2`. -/
theorem omega_one_one (k : ℝ) (hk : 1 / 2 ≤ k) :
    formalOmega F 1 1 k = (2 * k + 1) ^ 2 / (4 * k) := by
  have hk0 : 0 < k := by linarith
  rw [omega_closed_form F 1 1 k one_pos one_pos hk0 (by nlinarith) (by nlinarith) (by nlinarith)]
  field_simp
  ring

/-- Four-clique detection uses `ω(1, 1, 2) = 25/8`. -/
theorem omega_one_one_two : formalOmega F 1 1 2 = 25 / 8 := by
  rw [omega_one_one F 2 (by norm_num)]; norm_num

/-- Five-clique detection uses `ω(1, 2, 2) = 4`: the trivial bound. -/
theorem omega_one_two_two : formalOmega F 1 2 2 = 4 := by
  rw [omega_closed_form F 1 2 2 one_pos two_pos two_pos (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- Seven-clique detection uses `ω(2, 2, 3) = 16/3`. -/
theorem omega_two_two_three : formalOmega F 2 2 3 = 16 / 3 := by
  rw [omega_closed_form F 2 2 3 two_pos two_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- Zwick's equation `ω(1, μ, 1) = 1 + 2μ` holds at `μ = 1/2`. -/
theorem zwick_half : formalOmega F 1 (1 / 2) 1 = 1 + 2 * (1 / 2) := by
  rw [omega_closed_form F 1 (1 / 2) 1 one_pos (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

/-- `k`-clique detection for `k = 3t + 1` uses `ω(t, t, t + 1) = (3t + 2)^2 / (4(t + 1))`. -/
theorem omega_clique_one (t : ℝ) (ht : 1 ≤ t) :
    formalOmega F t t (t + 1) = (3 * t + 2) ^ 2 / (4 * (t + 1)) := by
  have h0 : 0 < t := by linarith
  rw [omega_closed_form F t t (t + 1) h0 h0 (by linarith) (by nlinarith) (by nlinarith)
    (by nlinarith)]
  field_simp
  ring

/-- `k`-clique detection for `k = 3t + 2` uses `ω(t, t + 1, t + 1) = (3t + 1)^2 / (4t)`. -/
theorem omega_clique_two (t : ℝ) (ht : 1 ≤ t) :
    formalOmega F t (t + 1) (t + 1) = (3 * t + 1) ^ 2 / (4 * t) := by
  have h0 : 0 < t := by linarith
  rw [omega_closed_form F t (t + 1) (t + 1) h0 (by linarith) (by linarith) (by nlinarith)
    (by nlinarith) (by nlinarith)]
  field_simp
  ring

/-- Zwick's equation `ω(1, μ, 1) = 1 + 2μ - t` for weights up to `n^t` is solved by
`μ = (t + √(1 + t²)) / 2`. -/
theorem zwick_weighted (t : ℝ) (ht : 0 ≤ t) :
    let μ := (t + Real.sqrt (1 + t ^ 2)) / 2
    formalOmega F 1 μ 1 = 1 + 2 * μ - t := by
  intro μ
  have hs : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ Real.sqrt (1 + t ^ 2) := by
    nlinarith [hs, Real.sqrt_nonneg (1 + t ^ 2), sq_nonneg t]
  have hμ : 1 / 2 ≤ μ := by simp only [μ]; linarith
  have hμ0 : 0 < μ := by linarith
  have hkey : 4 * μ ^ 2 - 4 * μ * t - 1 = 0 := by simp only [μ]; nlinarith [hs]
  rw [omega_closed_form F 1 μ 1 one_pos hμ0 one_pos (by nlinarith) (by nlinarith)
    (by nlinarith)]
  field_simp
  nlinarith [hkey]

end ERHCorollaries.MatMul

#print axioms ERHCorollaries.MatMul.omega_closed_form
#print axioms ERHCorollaries.MatMul.omega_one_one
#print axioms ERHCorollaries.MatMul.omega_one_one_two
#print axioms ERHCorollaries.MatMul.omega_one_two_two
#print axioms ERHCorollaries.MatMul.zwick_half
#print axioms ERHCorollaries.MatMul.omega_flat
#print axioms ERHCorollaries.MatMul.omega_two_two_three
#print axioms ERHCorollaries.MatMul.omega_clique_one
#print axioms ERHCorollaries.MatMul.omega_clique_two
#print axioms ERHCorollaries.MatMul.zwick_weighted
