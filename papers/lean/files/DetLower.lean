-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
-- The `jacobi` lemma is adapted from openai/math, lean/OAI/LinearAlgebra/Determinant/Jacobi.lean
-- (Apache-2.0). Everything else here is new.

import OAI.LinearAlgebra.SpectralBooks.ExactExponent
import OAI.LinearAlgebra.MatrixMultiplication.Arithmetic.ProgramComposition

/-!
# A determinant lower bound from the formal matrix-multiplication exponent

* `baur_strassen`: reverse-mode differentiation of division-free straight-line programs
  (OpenAI's `Program` model); all partial derivatives of one register cost `≤ 5 * cost`.
* `mm_le_det`: an `N × N` matrix product is a block of the adjugate of
  `[[I, A, 0], [0, I, B], [0, 0, I]]`, so it is read off the gradient of `det` at size `3N`.
* `det_exponent_lower`: every admissible determinant exponent is `≥ 9/4`, using OpenAI's
  `square_exponent : formalOmega F 1 1 1 = 9/4`.

The reverse sweep is built on an auxiliary list representation (`LProg`, registers addressed by
absolute position) and converted to and from OpenAI's `Program` at the end.
-/

namespace ERHCorollaries.Determinant
open OAI.MatrixMultiplication.Arithmetic OAI.LinearAlgebra.SpectralBooks MvPolynomial

noncomputable section

/-- The generic N×N matrix. -/
def generic (F : Type*) [CommRing F] (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) F) :=
  Matrix.of fun i j => X (i, j)

/-- Some register of a division-free program holds the determinant as a formal polynomial. -/
def ComputesDet {F : Type*} [Field F] {N r : ℕ} (P : Program F (Fin N × Fin N) r) : Prop :=
  ∃ o : Fin r, registerPolynomial P o = (generic F N).det

def DetAdmissibleExponent (F : Type*) [Field F] (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ (r : ℕ) (P : Program F (Fin N × Fin N) r), ComputesDet P ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

section ListPrograms

variable {F I : Type*} [Field F]

@[simp] lemma gp_constant {R : Type*} (c : F) (v : R → MvPolynomial I F) :
    gatePolynomial (Gate.constant c : Gate F I R) v = C c := rfl
@[simp] lemma gp_input {R : Type*} (i : I) (v : R → MvPolynomial I F) :
    gatePolynomial (Gate.input i : Gate F I R) v = X i := rfl
@[simp] lemma gp_add {R : Type*} (a b : R) (v : R → MvPolynomial I F) :
    gatePolynomial (Gate.add a b : Gate F I R) v = v a + v b := rfl
@[simp] lemma gp_sub {R : Type*} (a b : R) (v : R → MvPolynomial I F) :
    gatePolynomial (Gate.sub a b : Gate F I R) v = v a - v b := rfl
@[simp] lemma gp_mul {R : Type*} (a b : R) (v : R → MvPolynomial I F) :
    gatePolynomial (Gate.mul a b : Gate F I R) v = v a * v b := rfl

lemma gp_mapRegister {R S : Type*} (f : R → S) (v : S → MvPolynomial I F) (g : Gate F I R) :
    gatePolynomial (g.mapRegister f) v = gatePolynomial g (v ∘ f) := by
  cases g <;> rfl

/-- A straight-line program as a list of gates, newest first; registers are addressed by
their absolute position (the oldest gate is register `0`). -/
abbrev LProg (F I : Type*) := List (Gate F I ℕ)

/-- Register polynomials of a list program; out-of-range registers read `0`. -/
def rval : LProg F I → ℕ → MvPolynomial I F
  | [], _ => 0
  | g :: L, k => if k = L.length then gatePolynomial g (rval L) else rval L k

def lcost : LProg F I → ℕ
  | [] => 0
  | g :: L => g.cost + lcost L

omit [Field F] in
lemma lcost_cons (g : Gate F I ℕ) (L : LProg F I) : lcost (g :: L) = g.cost + lcost L := rfl

lemma rval_cons (g : Gate F I ℕ) (L : LProg F I) (k : ℕ) :
    rval (g :: L) k = if k = L.length then gatePolynomial g (rval L) else rval L k := rfl

lemma rval_cons_eq (g : Gate F I ℕ) (L : LProg F I) {k : ℕ} (h : k = L.length) :
    rval (g :: L) k = gatePolynomial g (rval L) := by
  rw [rval_cons, ite_eq_left h]

lemma rval_cons_self (g : Gate F I ℕ) (L : LProg F I) :
    rval (g :: L) L.length = gatePolynomial g (rval L) := rval_cons_eq g L rfl

lemma rval_cons_ne (g : Gate F I ℕ) (L : LProg F I) {k : ℕ} (h : k ≠ L.length) :
    rval (g :: L) k = rval L k := by
  rw [rval_cons, ite_eq_right h]

/-- `W'` extends `W`: same registers below `W.length`. -/
structure LExt (W W' : LProg F I) : Prop where
  len : W.length ≤ W'.length
  val : ∀ k < W.length, rval W' k = rval W k

lemma LExt.refl (W : LProg F I) : LExt W W := ⟨le_rfl, fun _ _ => rfl⟩

lemma LExt.trans {W₁ W₂ W₃ : LProg F I} (h₁ : LExt W₁ W₂) (h₂ : LExt W₂ W₃) : LExt W₁ W₃ :=
  ⟨h₁.len.trans h₂.len, fun k hk => (h₂.val k (lt_of_lt_of_le hk h₁.len)).trans (h₁.val k hk)⟩

lemma LExt.cons (g : Gate F I ℕ) (W : LProg F I) : LExt W (g :: W) :=
  ⟨by simp, fun _ hk => rval_cons_ne g W (Nat.ne_of_lt hk)⟩

/-- Value of an optional register (`none` is the zero polynomial). -/
def ov (W : LProg F I) : Option ℕ → MvPolynomial I F
  | none => 0
  | some j => rval W j

/-- An optional register that exists in `W`. -/
def OB (W : LProg F I) (o : Option ℕ) : Prop := ∀ j, o = some j → j < W.length

lemma OB.mono {W W' : LProg F I} (h : LExt W W') {o : Option ℕ} (ho : OB W o) : OB W' o :=
  fun j hj => lt_of_lt_of_le (ho j hj) h.len

lemma ov_ext {W W' : LProg F I} (h : LExt W W') {o : Option ℕ} (ho : OB W o) :
    ov W' o = ov W o := by
  cases o with
  | none => rfl
  | some j => exact h.val j (ho j rfl)

def SB (W : LProg F I) (S : ℕ → Option ℕ) (n : ℕ) : Prop := ∀ k < n, OB W (S k)

def AB (W : LProg F I) (A : I → Option ℕ) : Prop := ∀ i, OB W (A i)

/-- Add register `x` into an optional accumulator. -/
def accum (W : LProg F I) : Option ℕ → ℕ → LProg F I × ℕ
  | none, x => (W, x)
  | some j, x => (Gate.add j x :: W, W.length)

/-- Subtract register `x` from an optional accumulator. -/
def accumSub (W : LProg F I) : Option ℕ → ℕ → LProg F I × ℕ
  | none, x => (Gate.sub W.length x :: Gate.constant 0 :: W, W.length + 1)
  | some j, x => (Gate.sub j x :: W, W.length)

lemma accum_spec (W : LProg F I) (o : Option ℕ) (x : ℕ) (ho : OB W o) (hx : x < W.length) :
    LExt W (accum W o x).1 ∧ (accum W o x).2 < (accum W o x).1.length ∧
    rval (accum W o x).1 (accum W o x).2 = ov W o + rval W x ∧
    lcost (accum W o x).1 + (if o = none then 1 else 0) = lcost W + 1 := by
  cases o with
  | none => exact ⟨LExt.refl W, hx, by simp [accum, ov], by simp [accum]⟩
  | some j =>
    refine ⟨LExt.cons _ W, by simp [accum], ?_, by simp [accum, lcost, Gate.cost]; omega⟩
    simp only [accum, rval_cons_self, gp_add, ov]

lemma accumSub_spec (W : LProg F I) (o : Option ℕ) (x : ℕ) (ho : OB W o) (hx : x < W.length) :
    LExt W (accumSub W o x).1 ∧ (accumSub W o x).2 < (accumSub W o x).1.length ∧
    rval (accumSub W o x).1 (accumSub W o x).2 = ov W o - rval W x ∧
    lcost (accumSub W o x).1 = lcost W + 1 := by
  cases o with
  | none =>
    refine ⟨(LExt.cons _ W).trans (LExt.cons _ _), by simp [accumSub],
      ?_, by simp [accumSub, lcost, Gate.cost]; omega⟩
    simp only [accumSub]
    rw [rval_cons_eq _ _ (by simp), gp_sub, rval_cons_self, gp_constant,
      rval_cons_ne _ _ (Nat.ne_of_lt hx)]
    simp [ov]
  | some j =>
    refine ⟨LExt.cons _ W, by simp [accumSub], ?_, by simp [accumSub, lcost, Gate.cost]; omega⟩
    simp only [accumSub, rval_cons_self, gp_sub, ov]

/-- Number of live seeds below `n`. -/
def phi (S : ℕ → Option ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => phi S n + (if S n = none then 0 else 1)

lemma phi_congr {S S' : ℕ → Option ℕ} : ∀ n, (∀ k < n, S k = S' k) → phi S n = phi S' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [phi]
    rw [phi_congr n (fun k hk => h k (by omega)), h n (by omega)]

lemma phi_update (S : ℕ → Option ℕ) (a y : ℕ) : ∀ n, a < n →
    phi (Function.update S a (some y)) n = phi S n + (if S a = none then 1 else 0)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [phi]
    by_cases h' : a < n
    · rw [phi_update S a y n h', Function.update_of_ne (show n ≠ a by omega)]
      exact Nat.add_right_comm _ _ _
    · obtain rfl : a = n := by omega
      rw [phi_congr (S := Function.update S a (some y)) (S' := S) a
        (fun k hk => Function.update_of_ne (show k ≠ a by omega) _ _), Function.update_self]
      cases hS : S a <;> simp

lemma phi_none (n : ℕ) : phi (fun _ => none) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [phi, ih]

lemma phi_succ_some {S : ℕ → Option ℕ} {n s : ℕ} (h : S n = some s) :
    phi S (n + 1) = phi S n + 1 := by simp [phi, h]

lemma phi_succ_none {S : ℕ → Option ℕ} {n : ℕ} (h : S n = none) :
    phi S (n + 1) = phi S n := by simp [phi, h]

/-- Add register `x` into the seed of register `a`. -/
def seedAdd (W : LProg F I) (S : ℕ → Option ℕ) (a x : ℕ) : LProg F I × (ℕ → Option ℕ) :=
  ((accum W (S a) x).1, Function.update S a (some (accum W (S a) x).2))

/-- Subtract register `x` from the seed of register `a`. -/
def seedSub (W : LProg F I) (S : ℕ → Option ℕ) (a x : ℕ) : LProg F I × (ℕ → Option ℕ) :=
  ((accumSub W (S a) x).1, Function.update S a (some (accumSub W (S a) x).2))

lemma seedAdd_spec (W : LProg F I) (S : ℕ → Option ℕ) (n a x : ℕ) (hS : SB W S n) (ha : a < n)
    (hx : x < W.length) :
    LExt W (seedAdd W S a x).1 ∧ SB (seedAdd W S a x).1 (seedAdd W S a x).2 n ∧
    (∀ k < n, ov (seedAdd W S a x).1 ((seedAdd W S a x).2 k) =
      ov W (S k) + if k = a then rval W x else 0) ∧
    lcost (seedAdd W S a x).1 + phi (seedAdd W S a x).2 n = lcost W + phi S n + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := accum_spec W (S a) x (hS a ha) hx
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro k hk j hj
    simp only [seedAdd] at hj ⊢
    by_cases hka : k = a
    · subst hka
      rw [Function.update_self] at hj
      obtain rfl := Option.some.inj hj
      exact h2
    · rw [Function.update_of_ne hka] at hj
      exact lt_of_lt_of_le (hS k hk j hj) h1.len
  · intro k hk
    simp only [seedAdd]
    by_cases hka : k = a
    · subst hka
      rw [Function.update_self, ite_eq_left rfl]
      exact h3
    · rw [Function.update_of_ne hka, ite_eq_right hka, add_zero]
      exact ov_ext h1 (hS k hk)
  · simp only [seedAdd]
    rw [phi_update S a _ n ha]
    omega

lemma seedSub_spec (W : LProg F I) (S : ℕ → Option ℕ) (n a x : ℕ) (hS : SB W S n) (ha : a < n)
    (hx : x < W.length) :
    LExt W (seedSub W S a x).1 ∧ SB (seedSub W S a x).1 (seedSub W S a x).2 n ∧
    (∀ k < n, ov (seedSub W S a x).1 ((seedSub W S a x).2 k) =
      ov W (S k) + if k = a then -rval W x else 0) ∧
    lcost (seedSub W S a x).1 + phi (seedSub W S a x).2 n ≤ lcost W + phi S n + 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := accumSub_spec W (S a) x (hS a ha) hx
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro k hk j hj
    simp only [seedSub] at hj ⊢
    by_cases hka : k = a
    · subst hka
      rw [Function.update_self] at hj
      obtain rfl := Option.some.inj hj
      exact h2
    · rw [Function.update_of_ne hka] at hj
      exact lt_of_lt_of_le (hS k hk j hj) h1.len
  · intro k hk
    simp only [seedSub]
    by_cases hka : k = a
    · subst hka
      rw [Function.update_self, ite_eq_left rfl, ← sub_eq_add_neg]
      exact h3
    · rw [Function.update_of_ne hka, ite_eq_right hka, add_zero]
      exact ov_ext h1 (hS k hk)
  · simp only [seedSub]
    rw [phi_update S a _ n ha, h4]
    split_ifs <;> omega

lemma two_updates {W₀ W W₁ W₂ : LProg F I} {S S₁ S₂ : ℕ → Option ℕ} {n a b : ℕ}
    {x y : MvPolynomial I F} (h0 : ∀ k < n, ov W₀ (S k) = ov W (S k))
    (h1 : ∀ k < n, ov W₁ (S₁ k) = ov W₀ (S k) + if k = a then x else 0)
    (h2 : ∀ k < n, ov W₂ (S₂ k) = ov W₁ (S₁ k) + if k = b then y else 0)
    (ha : a < n) (hb : b < n) (d : ℕ → MvPolynomial I F) :
    ∑ k ∈ Finset.range n, ov W₂ (S₂ k) * d k =
      ∑ k ∈ Finset.range n, ov W (S k) * d k + x * d a + y * d b := by
  calc ∑ k ∈ Finset.range n, ov W₂ (S₂ k) * d k
      = ∑ k ∈ Finset.range n, (ov W (S k) + (if k = a then x else 0) +
          (if k = b then y else 0)) * d k :=
        Finset.sum_congr rfl fun k hk => by
          rw [h2 k (Finset.mem_range.1 hk), h1 k (Finset.mem_range.1 hk),
            h0 k (Finset.mem_range.1 hk)]
    _ = _ := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_range, ite_eq_left ha, ite_eq_left hb]

lemma sum_ext {W W' : LProg F I} (h : LExt W W') {S : ℕ → Option ℕ} {n : ℕ} (hS : SB W S n)
    (d : ℕ → MvPolynomial I F) :
    ∑ k ∈ Finset.range n, ov W' (S k) * d k = ∑ k ∈ Finset.range n, ov W (S k) * d k :=
  Finset.sum_congr rfl fun k hk => by rw [ov_ext h (hS k (Finset.mem_range.1 hk))]

def GateWF (n : ℕ) : Gate F I ℕ → Prop
  | .constant _ => True
  | .input _ => True
  | .add a b => a < n ∧ b < n
  | .sub a b => a < n ∧ b < n
  | .mul a b => a < n ∧ b < n

def WF : LProg F I → Prop
  | [] => True
  | g :: L => GateWF L.length g ∧ WF L

/-! ### Conversion between OpenAI programs and list programs -/

/-- An OpenAI program as a list program: register `i` of `Program F I r` sits at `r - 1 - i`. -/
def ofProg : {r : ℕ} → Program F I r → LProg F I
  | _, .nil => []
  | r + 1, .step p g => g.mapRegister (fun i : Fin r => r - 1 - i.val) :: ofProg p

omit [Field F] in
lemma ofProg_step {r : ℕ} (p : Program F I r) (g : Gate F I (Fin r)) :
    ofProg (p.step g) = g.mapRegister (fun i : Fin r => r - 1 - i.val) :: ofProg p := rfl

omit [Field F] in
lemma ofProg_length {r : ℕ} (P : Program F I r) : (ofProg P).length = r := by
  induction P with
  | nil => rfl
  | @step r p g ih => rw [ofProg_step, List.length_cons, ih]

omit [Field F] in
lemma lcost_ofProg {r : ℕ} (P : Program F I r) : lcost (ofProg P) = P.cost := by
  induction P with
  | nil => rfl
  | @step r p g ih =>
    rw [ofProg_step, lcost_cons, ih, Gate.cost_mapRegister, Program.cost_step, Nat.add_comm]

omit [Field F] in
lemma ofProg_wf {r : ℕ} (P : Program F I r) : WF (ofProg P) := by
  induction P with
  | nil => trivial
  | @step r p g ih =>
    rw [ofProg_step]
    refine ⟨?_, ih⟩
    rw [ofProg_length]
    cases g with
    | constant c => trivial
    | input j => trivial
    | add a b =>
      simp only [Gate.mapRegister, GateWF]
      exact ⟨by have := a.isLt; omega, by have := b.isLt; omega⟩
    | sub a b =>
      simp only [Gate.mapRegister, GateWF]
      exact ⟨by have := a.isLt; omega, by have := b.isLt; omega⟩
    | mul a b =>
      simp only [Gate.mapRegister, GateWF]
      exact ⟨by have := a.isLt; omega, by have := b.isLt; omega⟩

lemma rval_ofProg {r : ℕ} (P : Program F I r) (i : Fin r) :
    rval (ofProg P) (r - 1 - i.val) = registerPolynomial P i := by
  induction P with
  | nil => exact i.elim0
  | @step r p g ih =>
    have hlen : (ofProg p).length = r := ofProg_length p
    rw [ofProg_step]
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 : r + 1 - 1 - (0 : Fin (r + 1)).val = (ofProg p).length := by simp [hlen]
      rw [registerPolynomial_zero, rval_cons_eq _ _ h0, gp_mapRegister]
      congr 1
      funext j
      exact ih j
    · have hj := j.isLt
      have h1 : r + 1 - 1 - (j.succ).val ≠ (ofProg p).length := by
        simp only [Fin.val_succ, hlen]; omega
      have h2 : r + 1 - 1 - (j.succ).val = r - 1 - j.val := by
        simp only [Fin.val_succ]; omega
      rw [registerPolynomial_succ, rval_cons_ne _ _ h1, h2, ih j]

/-- Position of absolute register `k` in a program with `n + 1` registers, where the extra
oldest register holds the constant `0` (out-of-range registers are sent there). -/
def pos (n k : ℕ) : Fin (n + 1) := ⟨if k < n then n - 1 - k else n, by split <;> omega⟩

/-- A list program as an OpenAI program, with one extra `constant 0` gate at the bottom. -/
def toProg : (L : LProg F I) → Program F I (L.length + 1)
  | [] => Program.nil.step (.constant 0)
  | g :: L => (toProg L).step (g.mapRegister (pos L.length))

lemma pos_succ (n k : ℕ) (h : k ≠ n) : pos (n + 1) k = (pos n k).succ := by
  apply Fin.ext
  simp only [pos, Fin.val_succ]
  split_ifs <;> omega

lemma pos_self (n : ℕ) : pos (n + 1) n = 0 := by
  apply Fin.ext
  simp [pos]

lemma rval_toProg : ∀ (L : LProg F I) (k : ℕ),
    registerPolynomial (toProg L) (pos L.length k) = rval L k
  | [], k => by
    rw [show pos ([] : LProg F I).length k = 0 from Fin.ext (by simp [pos])]
    exact map_zero (C : F →+* MvPolynomial I F)
  | g :: L, k => by
    show registerPolynomial ((toProg L).step (g.mapRegister (pos L.length)))
      (pos (L.length + 1) k) = rval (g :: L) k
    by_cases hk : k = L.length
    · subst hk
      rw [pos_self, registerPolynomial_zero, gp_mapRegister, rval_cons_self]
      congr 1
      funext k
      exact rval_toProg L k
    · rw [pos_succ _ _ hk, registerPolynomial_succ, rval_toProg L k, rval_cons_ne _ _ hk]

lemma toProg_cost : ∀ (L : LProg F I), (toProg L).cost = lcost L
  | [] => rfl
  | g :: L => by
    show (toProg L).cost + (g.mapRegister (pos L.length)).cost = g.cost + lcost L
    rw [toProg_cost L, Gate.cost_mapRegister, Nat.add_comm]

lemma rval_getD (W : LProg F I) {o : Option ℕ} (ho : OB W o) :
    rval (Gate.constant 0 :: W) (o.getD W.length) = ov W o := by
  cases o with
  | none =>
    rw [Option.getD_none, rval_cons_self, gp_constant, map_zero]
    rfl
  | some j =>
    rw [Option.getD_some, rval_cons_ne _ _ (Nat.ne_of_lt (ho j rfl))]
    rfl

/-- A program of cost zero holds only constants and inputs. -/
lemma cost_zero_poly {r : ℕ} (P : Program F I r) :
    P.cost = 0 → ∀ o : Fin r, (∃ c, registerPolynomial P o = C c) ∨
      (∃ j, registerPolynomial P o = X j) := by
  induction P with
  | nil => intro _ o; exact o.elim0
  | @step r p g ih =>
    intro h o
    have h' : p.cost + g.cost = 0 := h
    refine Fin.cases ?_ (fun j => ?_) o
    · rw [registerPolynomial_zero]
      cases g with
      | constant c => exact Or.inl ⟨c, rfl⟩
      | input j => exact Or.inr ⟨j, rfl⟩
      | add a b => simp [Gate.cost] at h'
      | sub a b => simp [Gate.cost] at h'
      | mul a b => simp [Gate.cost] at h'
    · rw [registerPolynomial_succ]
      exact ih (by omega) j

variable [DecidableEq I]

/-- One reverse-mode step: propagate the seed register `s` of a gate to its arguments. -/
def bstep (g : Gate F I ℕ) (s : ℕ) (W : LProg F I) (S : ℕ → Option ℕ) (A : I → Option ℕ) :
    LProg F I × (ℕ → Option ℕ) × (I → Option ℕ) :=
  match g with
  | .constant _ => (W, S, A)
  | .input i => ((accum W (A i) s).1, S, Function.update A i (some (accum W (A i) s).2))
  | .add a b =>
    let T := seedAdd W S a s
    let U := seedAdd T.1 T.2 b s
    (U.1, U.2, A)
  | .sub a b =>
    let T := seedAdd W S a s
    let U := seedSub T.1 T.2 b s
    (U.1, U.2, A)
  | .mul a b =>
    let W₁ := Gate.mul s a :: Gate.mul s b :: W
    let T := seedAdd W₁ S a W.length
    let U := seedAdd T.1 T.2 b (W.length + 1)
    (U.1, U.2, A)

lemma bstep_spec (g : Gate F I ℕ) (s n : ℕ) (W : LProg F I) (S : ℕ → Option ℕ)
    (A : I → Option ℕ) (f : ℕ → MvPolynomial I F) (hg : GateWF n g)
    (hWf : ∀ k < n, rval W k = f k) (hn : n ≤ W.length) (hs : s < W.length) (hS : SB W S n)
    (hA : AB W A) :
    LExt W (bstep g s W S A).1 ∧ SB (bstep g s W S A).1 (bstep g s W S A).2.1 n ∧
    AB (bstep g s W S A).1 (bstep g s W S A).2.2 ∧
    (∀ i, ov (bstep g s W S A).1 ((bstep g s W S A).2.2 i) +
        ∑ k ∈ Finset.range n, ov (bstep g s W S A).1 ((bstep g s W S A).2.1 k) * pderiv i (f k) =
      ov W (A i) + ∑ k ∈ Finset.range n, ov W (S k) * pderiv i (f k) +
        rval W s * pderiv i (gatePolynomial g f)) ∧
    lcost (bstep g s W S A).1 + phi (bstep g s W S A).2.1 n ≤ lcost W + phi S n + 3 * g.cost + 1 := by
  cases g with
  | constant c =>
    dsimp only [bstep]
    refine ⟨LExt.refl W, hS, hA, fun i => ?_, by simp [Gate.cost]⟩
    simp
  | input j =>
    dsimp only [bstep]
    obtain ⟨p1, p2, p3, p4⟩ := accum_spec W (A j) s (hA j) hs
    refine ⟨p1, fun k hk => (hS k hk).mono p1, fun i => ?_, fun i => ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        intro j' hj'
        obtain rfl := Option.some.inj hj'
        exact p2
      · rw [Function.update_of_ne hij]
        exact (hA i).mono p1
    · rw [sum_ext p1 hS]
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self, gp_input, pderiv_X_self]
        show rval _ _ + _ = _
        rw [p3]
        ring
      · rw [Function.update_of_ne hij, ov_ext p1 (hA i), gp_input,
          pderiv_X_of_ne (Ne.symm hij)]
        ring
    · simp only [Gate.cost]
      omega
  | add a b =>
    dsimp only [bstep]
    obtain ⟨ha, hb⟩ := hg
    obtain ⟨t1, t2, t3, t4⟩ := seedAdd_spec W S n a s hS ha hs
    obtain ⟨u1, u2, u3, u4⟩ := seedAdd_spec _ _ n b s t2 hb (lt_of_lt_of_le hs t1.len)
    have e := t1.trans u1
    refine ⟨e, u2, fun i => (hA i).mono e, fun i => ?_, ?_⟩
    · rw [ov_ext e (hA i), two_updates (fun _ _ => rfl) t3 u3 ha hb, t1.val s hs, gp_add,
        map_add]
      ring
    · simp only [Gate.cost]
      omega
  | sub a b =>
    dsimp only [bstep]
    obtain ⟨ha, hb⟩ := hg
    obtain ⟨t1, t2, t3, t4⟩ := seedAdd_spec W S n a s hS ha hs
    obtain ⟨u1, u2, u3, u4⟩ := seedSub_spec _ _ n b s t2 hb (lt_of_lt_of_le hs t1.len)
    have e := t1.trans u1
    refine ⟨e, u2, fun i => (hA i).mono e, fun i => ?_, ?_⟩
    · rw [ov_ext e (hA i), two_updates (fun _ _ => rfl) t3 u3 ha hb, t1.val s hs, gp_sub,
        map_sub]
      ring
    · simp only [Gate.cost]
      omega
  | mul a b =>
    dsimp only [bstep]
    obtain ⟨ha, hb⟩ := hg
    have e0 : LExt W (Gate.mul s a :: Gate.mul s b :: W) := (LExt.cons _ W).trans (LExt.cons _ _)
    have hS0 : SB (Gate.mul s a :: Gate.mul s b :: W) S n := fun k hk => (hS k hk).mono e0
    obtain ⟨t1, t2, t3, t4⟩ := seedAdd_spec _ S n a W.length hS0 ha (by simp)
    obtain ⟨u1, u2, u3, u4⟩ := seedAdd_spec _ _ n b (W.length + 1) t2 hb
      (lt_of_lt_of_le (by simp) t1.len)
    have e := e0.trans (t1.trans u1)
    have hx : rval (Gate.mul s a :: Gate.mul s b :: W) W.length = rval W s * f b := by
      rw [rval_cons_ne _ _ (by simp), rval_cons_self, gp_mul, hWf b hb]
    have hy : rval (seedAdd (Gate.mul s a :: Gate.mul s b :: W) S a W.length).1 (W.length + 1)
        = rval W s * f a := by
      rw [t1.val _ (by simp), rval_cons_eq _ _ (by simp), gp_mul,
        rval_cons_ne _ _ (Nat.ne_of_lt hs), rval_cons_ne _ _ (Nat.ne_of_lt (by omega)), hWf a ha]
    refine ⟨e, u2, fun i => (hA i).mono e, fun i => ?_, ?_⟩
    · rw [ov_ext e (hA i), two_updates (fun k hk => ov_ext e0 (hS k hk)) t3 u3 ha hb, hx, hy,
        gp_mul, pderiv_mul]
      ring
    · simp only [Gate.cost, lcost_cons] at t4 ⊢
      omega

/-- The reverse sweep over a list program (newest gate first). -/
def sweep : LProg F I → LProg F I → (ℕ → Option ℕ) → (I → Option ℕ) →
    LProg F I × (I → Option ℕ)
  | [], W, _, A => (W, A)
  | g :: L, W, S, A =>
    match S L.length with
    | none => sweep L W S A
    | some s => sweep L (bstep g s W S A).1 (bstep g s W S A).2.1 (bstep g s W S A).2.2

lemma sweep_cons_none {g : Gate F I ℕ} {L W : LProg F I} {S : ℕ → Option ℕ} {A : I → Option ℕ}
    (h : S L.length = none) : sweep (g :: L) W S A = sweep L W S A := by
  simp only [sweep, h]

lemma sweep_cons_some {g : Gate F I ℕ} {L W : LProg F I} {S : ℕ → Option ℕ} {A : I → Option ℕ}
    {s : ℕ} (h : S L.length = some s) :
    sweep (g :: L) W S A =
      sweep L (bstep g s W S A).1 (bstep g s W S A).2.1 (bstep g s W S A).2.2 := by
  simp only [sweep, h]

theorem sweep_spec : ∀ (L W : LProg F I) (S : ℕ → Option ℕ) (A : I → Option ℕ),
    WF L → L.length ≤ W.length → (∀ k < L.length, rval W k = rval L k) →
    SB W S L.length → AB W A →
    LExt W (sweep L W S A).1 ∧ AB (sweep L W S A).1 (sweep L W S A).2 ∧
    (∀ i, ov (sweep L W S A).1 ((sweep L W S A).2 i) =
      ov W (A i) + ∑ k ∈ Finset.range L.length, ov W (S k) * pderiv i (rval L k)) ∧
    lcost (sweep L W S A).1 ≤ lcost W + 3 * lcost L + phi S L.length
  | [], W, S, A, _, _, _, _, hA => by
    refine ⟨LExt.refl W, hA, fun i => ?_, ?_⟩
    · simp [sweep]
    · simp [sweep, lcost, phi]
  | g :: L, W, S, A, hWF, hlen, hWL, hS, hA => by
    obtain ⟨hg, hWF'⟩ := hWF
    simp only [List.length_cons] at hlen hWL hS ⊢
    have hsplit : ∀ (σ : ℕ → MvPolynomial I F) (i : I),
        ∑ k ∈ Finset.range (L.length + 1), σ k * pderiv i (rval (g :: L) k) =
          σ L.length * pderiv i (gatePolynomial g (rval L)) +
            ∑ k ∈ Finset.range L.length, σ k * pderiv i (rval L k) := by
      intro σ i
      rw [Finset.sum_range_succ, rval_cons_self, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [rval_cons_ne g L (Finset.mem_range.1 hk).ne]
    have hWL' : ∀ k < L.length, rval W k = rval L k := fun k hk =>
      (hWL k (by omega)).trans (rval_cons_ne g L (by omega))
    have hS' : SB W S L.length := fun k hk => hS k (by omega)
    cases hs : S L.length with
    | none =>
      rw [sweep_cons_none hs]
      obtain ⟨e, hA', hval, hcost⟩ := sweep_spec L W S A hWF' (by omega) hWL' hS' hA
      refine ⟨e, hA', fun i => ?_, ?_⟩
      · rw [hval i, hsplit, hs]
        simp [ov]
      · rw [lcost_cons, phi_succ_none hs]
        omega
    | some s =>
      rw [sweep_cons_some hs]
      have hsW : s < W.length := hS L.length (by omega) s hs
      obtain ⟨b1, b2, b3, b4, b5⟩ :=
        bstep_spec g s L.length W S A (rval L) hg hWL' (by omega) hsW hS' hA
      obtain ⟨e, hA', hval, hcost⟩ := sweep_spec L _ _ _ hWF' (le_trans (by omega) b1.len)
        (fun k hk => (b1.val k (by omega)).trans (hWL' k hk)) b2 b3
      refine ⟨b1.trans e, hA', fun i => ?_, ?_⟩
      · rw [hval i, b4 i, hsplit, hs]
        simp only [ov]
        ring
      · rw [lcost_cons, phi_succ_some hs]
        omega


/-- Baur–Strassen on list programs: gradient of one register in `≤ 4 * cost + 1` operations. -/
theorem bs_list {r : ℕ} (P : Program F I r) (o : Fin r) :
    ∃ (W : LProg F I) (g : I → ℕ), lcost W ≤ 4 * P.cost + 1 ∧
      ∀ i, rval W (g i) = pderiv i (registerPolynomial P o) := by
  have ho : r - 1 - o.val < (ofProg P).length := by
    have := o.isLt; rw [ofProg_length]; omega
  have hSB : SB (Gate.constant (1 : F) :: ofProg P)
      (Function.update (fun _ => none) (r - 1 - o.val) (some (ofProg P).length))
      (ofProg P).length := by
    intro k _ j hj
    by_cases hk : k = r - 1 - o.val
    · subst hk
      rw [Function.update_self] at hj
      obtain rfl := Option.some.inj hj
      simp
    · rw [Function.update_of_ne hk] at hj
      simp at hj
  obtain ⟨e, hA, hval, hcost⟩ := sweep_spec (ofProg P) (Gate.constant (1 : F) :: ofProg P)
    (Function.update (fun _ => none) (r - 1 - o.val) (some (ofProg P).length)) (fun _ => none)
    (ofProg_wf P) (by simp) (fun k hk => rval_cons_ne _ _ (Nat.ne_of_lt hk)) hSB
    (fun i j hj => by simp at hj)
  refine ⟨Gate.constant 0 :: (sweep (ofProg P) (Gate.constant (1 : F) :: ofProg P)
      (Function.update (fun _ => none) (r - 1 - o.val) (some (ofProg P).length))
      (fun _ => none)).1,
    fun i => ((sweep (ofProg P) (Gate.constant (1 : F) :: ofProg P)
      (Function.update (fun _ => none) (r - 1 - o.val) (some (ofProg P).length))
      (fun _ => none)).2 i).getD (sweep (ofProg P) (Gate.constant (1 : F) :: ofProg P)
      (Function.update (fun _ => none) (r - 1 - o.val) (some (ofProg P).length))
      (fun _ => none)).1.length, ?_, fun i => ?_⟩
  · have hphi : phi (Function.update (fun _ => none) (r - 1 - o.val) (some (ofProg P).length))
        (ofProg P).length = 1 := by
      rw [phi_update _ _ _ _ ho, phi_none]
      simp
    rw [hphi, lcost_cons, lcost_ofProg] at hcost
    rw [lcost_cons]
    simp only [Gate.cost] at hcost ⊢
    omega
  · rw [rval_getD _ (hA i), hval i]
    have hS : ∀ k, ov (Gate.constant (1 : F) :: ofProg P)
        (Function.update (fun _ => none) (r - 1 - o.val) (some (ofProg P).length) k) =
          if k = r - 1 - o.val then 1 else 0 := by
      intro k
      by_cases hk : k = r - 1 - o.val
      · rw [hk, Function.update_self, ite_eq_left rfl]
        show rval _ _ = _
        rw [rval_cons_self, gp_constant, map_one]
      · rw [Function.update_of_ne hk, ite_eq_right hk]
        rfl
    simp only [hS, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, ite_eq_left ho,
      rval_ofProg]
    show 0 + _ = _
    rw [zero_add]

end ListPrograms

/-- Baur–Strassen for division-free straight-line programs: all partial derivatives of one
register cost at most a constant times the program. -/
theorem baur_strassen {F I : Type*} [Field F] [DecidableEq I] {r : ℕ} (P : Program F I r) (o : Fin r) :
    ∃ (r' : ℕ) (Q : Program F I r') (g : I → Fin r'),
      Q.cost ≤ 5 * P.cost ∧ ∀ i, registerPolynomial Q (g i) = pderiv i (registerPolynomial P o) := by
  by_cases h0 : P.cost = 0
  · refine ⟨2, (Program.nil.step (.constant 0)).step (.constant 1), ?_⟩
    rcases cost_zero_poly P h0 o with ⟨c, hc⟩ | ⟨j, hj⟩
    · refine ⟨fun _ => (0 : Fin 1).succ, by simp [Program.cost, Gate.cost], fun i => ?_⟩
      rw [hc, pderiv_C, registerPolynomial_succ, registerPolynomial_zero, gp_constant, map_zero]
    · refine ⟨fun i => if j = i then 0 else (0 : Fin 1).succ, by simp [Program.cost, Gate.cost],
        fun i => ?_⟩
      dsimp only
      rw [hj]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl, registerPolynomial_zero, gp_constant, pderiv_X_self, map_one]
      · rw [ite_eq_right hji, registerPolynomial_succ, registerPolynomial_zero, gp_constant, map_zero,
          pderiv_X_of_ne hji]
  · obtain ⟨W, g, hc, hg⟩ := bs_list P o
    refine ⟨W.length + 1, toProg W, fun i => pos W.length (g i), ?_, fun i => ?_⟩
    · rw [toProg_cost]
      omega
    · rw [rval_toProg, hg]

section Jacobi

variable {R S n : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] [Algebra S R]

private lemma derive_prod (D : Derivation S R R) {J : Type*} [DecidableEq J] (s : Finset J)
    (x : J → R) :
    D (∏ i ∈ s, x i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D (x i) else x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.sum_insert hi, Finset.prod_insert hi, ite_eq_left rfl, add_comm, Finset.mul_sum]
    congr 1
    · rw [mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => (ite_eq_right (by rintro rfl; contradiction)).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert hi, ite_eq_right (by rintro rfl; contradiction)]

/-- Jacobi's formula for a derivation (adapted from OpenAI's
`OAI/LinearAlgebra/Determinant/Jacobi.lean`). -/
lemma jacobi (D : Derivation S R R) (A : Matrix n n R) :
    D A.det = (A.adjugate * A.map D).trace := by
  change _ = ∑ i, A.adjugate.mulVec (fun j => D (A j i)) i
  simp_rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_apply,
    Matrix.updateCol_apply]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derive_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  split <;> simp_all

end Jacobi

section DetAlgebra

variable {F : Type*} [Field F]

lemma pderiv_det_generic (N : ℕ) (p q : Fin N) :
    pderiv (p, q) (generic F N).det = (generic F N).adjugate q p := by
  rw [jacobi]
  simp [Matrix.trace, Matrix.mul_apply, generic, pderiv_X, Pi.single_apply, ite_and]

lemma map_adj_apply {R S n : Type*} [CommRing R] [CommRing S] [Algebra F R] [Algebra F S]
    [Fintype n] [DecidableEq n] (f : R →ₐ[F] S) (G : Matrix n n R) (q p : n) :
    f (G.adjugate q p) = (G.map f).adjugate q p :=
  congrFun (congrFun (AlgHom.map_adjugate f G) q) p

lemma registerPolynomial_mapSource {I J : Type*} (f : I → J ⊕ F) {r : ℕ}
    (p : Program F I r) (i : Fin r) :
    registerPolynomial (p.mapSource f) i =
      bind₁ (fun j => Sum.elim X C (f j)) (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | @step r p g ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [registerPolynomial_zero]
      show gatePolynomial (g.mapSource f) (registerPolynomial (p.mapSource f)) = _
      cases g with
      | constant c => simp [Gate.mapSource, gatePolynomial]
      | input j => cases h : f j <;> simp [Gate.mapSource, h, gatePolynomial]
      | add a b => simp [Gate.mapSource, ih, gatePolynomial]
      | sub a b => simp [Gate.mapSource, ih, gatePolynomial]
      | mul a b => simp [Gate.mapSource, ih, gatePolynomial]
    · exact ih j

section Block

variable (F) (N : ℕ)

abbrev BIdx (N : ℕ) := Fin N ⊕ (Fin N ⊕ Fin N)

def matA : Matrix (Fin N) (Fin N) (MvPolynomial (MatrixInput N N N) F) :=
  Matrix.of fun i j => X (Sum.inl (i, j))

def matB : Matrix (Fin N) (Fin N) (MvPolynomial (MatrixInput N N N) F) :=
  Matrix.of fun j k => X (Sum.inr (j, k))

/-- `[[I, A, 0], [0, I, B], [0, 0, I]]`. -/
def blockM : Matrix (BIdx N) (BIdx N) (MvPolynomial (MatrixInput N N N) F) :=
  Matrix.fromBlocks 1 (Matrix.fromCols (matA F N) 0) 0 (Matrix.fromBlocks 1 (matB F N) 0 1)

/-- `[[I, -A, AB], [0, I, -B], [0, 0, I]]`. -/
def blockK : Matrix (BIdx N) (BIdx N) (MvPolynomial (MatrixInput N N N) F) :=
  Matrix.fromBlocks 1 (Matrix.fromCols (-matA F N) (matA F N * matB F N)) 0
    (Matrix.fromBlocks 1 (-matB F N) 0 1)

lemma blockM_det : (blockM F N).det = 1 := by
  unfold blockM
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
  simp

lemma blockM_mul_blockK : blockM F N * blockK F N = 1 := by
  unfold blockM blockK
  rw [Matrix.fromBlocks_multiply]
  have hD : (Matrix.fromBlocks 1 (matB F N) 0 1 :
      Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) (MvPolynomial (MatrixInput N N N) F)) *
      Matrix.fromBlocks 1 (-matB F N) 0 1 = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp
  have hC : Matrix.fromCols (matA F N) (0 : Matrix (Fin N) (Fin N) _) *
      (Matrix.fromBlocks 1 (-matB F N) 0 1 :
        Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) (MvPolynomial (MatrixInput N N N) F)) =
      Matrix.fromCols (matA F N) (-(matA F N * matB F N)) := by
    rw [Matrix.fromCols_mul_fromBlocks]
    simp
  rw [hC, hD]
  have hTR : (1 : Matrix (Fin N) (Fin N) (MvPolynomial (MatrixInput N N N) F)) *
      Matrix.fromCols (-matA F N) (matA F N * matB F N) +
      Matrix.fromCols (matA F N) (-(matA F N * matB F N)) = 0 := by
    ext i (j | j) <;> simp
  rw [hTR]
  simp

lemma blockM_adjugate : (blockM F N).adjugate = blockK F N := by
  calc (blockM F N).adjugate = (blockM F N).adjugate * (blockM F N * blockK F N) := by
        rw [blockM_mul_blockK, Matrix.mul_one]
    _ = ((blockM F N).adjugate * blockM F N) * blockK F N := by rw [Matrix.mul_assoc]
    _ = blockK F N := by rw [Matrix.adjugate_mul, blockM_det, one_smul, Matrix.one_mul]

lemma blockK_entry (i k : Fin N) :
    blockK F N (Sum.inl i) (Sum.inr (Sum.inr k)) =
      ∑ j, X (Sum.inl (i, j)) * X (Sum.inr (j, k)) := by
  simp [blockK, Matrix.mul_apply, matA, matB]

/-- The entries of `blockM` as constants or inputs. -/
def ent : BIdx N → BIdx N → MatrixInput N N N ⊕ F
  | .inl i, .inl i' => .inr (if i = i' then 1 else 0)
  | .inl i, .inr (.inl j) => .inl (.inl (i, j))
  | .inl _, .inr (.inr _) => .inr 0
  | .inr (.inl _), .inl _ => .inr 0
  | .inr (.inl j), .inr (.inl j') => .inr (if j = j' then 1 else 0)
  | .inr (.inl j), .inr (.inr k) => .inl (.inr (j, k))
  | .inr (.inr _), .inl _ => .inr 0
  | .inr (.inr _), .inr (.inl _) => .inr 0
  | .inr (.inr k), .inr (.inr k') => .inr (if k = k' then 1 else 0)

lemma ent_spec (u v : BIdx N) : Sum.elim X C (ent F N u v) = blockM F N u v := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;>
    simp [ent, blockM, matA, matB, Matrix.one_apply]

noncomputable def eqv : BIdx N ≃ Fin (3 * N) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]; omega)

/-- The substitution `X ↦ [[I, A, 0], [0, I, B], [0, 0, I]]`. -/
noncomputable def sigma : Fin (3 * N) × Fin (3 * N) → MatrixInput N N N ⊕ F :=
  fun xy => ent F N ((eqv N).symm xy.1) ((eqv N).symm xy.2)

lemma generic_map_subst :
    (generic F (3 * N)).map (bind₁ fun xy => Sum.elim X C (sigma F N xy)) =
      (blockM F N).submatrix (eqv N).symm (eqv N).symm := by
  ext x y
  simp [generic, sigma, ent_spec]

lemma subst_adj (i k : Fin N) :
    bind₁ (fun xy => Sum.elim X C (sigma F N xy))
        ((generic F (3 * N)).adjugate (eqv N (Sum.inl i)) (eqv N (Sum.inr (Sum.inr k)))) =
      ∑ j, X (Sum.inl (i, j)) * X (Sum.inr (j, k)) := by
  rw [map_adj_apply, generic_map_subst, Matrix.adjugate_submatrix_equiv_self,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, blockM_adjugate,
    blockK_entry]

end Block

end DetAlgebra


/-- Matrix multiplication reduces to the determinant at three times the size. -/
theorem mm_le_det {F : Type*} [Field F] {N r : ℕ} (P : Program F (Fin (3 * N) × Fin (3 * N)) r)
    (h : ComputesDet P) : ∃ M : MatrixAlgorithm F N N N, FormalCorrect M ∧ M.cost ≤ 5 * P.cost := by
  obtain ⟨o, ho⟩ := h
  obtain ⟨r', Q, g, hc, hg⟩ := baur_strassen P o
  refine ⟨⟨r', Q.mapSource (sigma F N),
    fun i k => g (eqv N (Sum.inr (Sum.inr k)), eqv N (Sum.inl i))⟩, ?_, ?_⟩
  · intro i k
    show registerPolynomial (Q.mapSource (sigma F N)) (g _) = _
    rw [registerPolynomial_mapSource, hg, ho, pderiv_det_generic, subst_adj]
  · show (Q.mapSource (sigma F N)).cost ≤ 5 * P.cost
    rw [Program.cost_mapSource]
    exact hc

/-- Every admissible exponent for the determinant is at least 9/4. -/
theorem det_exponent_lower (F : Type*) [Field F] (τ : ℝ) (h : DetAdmissibleExponent F τ) :
    (9 : ℝ) / 4 ≤ τ := by
  have hadm : FormalAdmissibleExponent F 1 1 1 τ := by
    intro ε hε
    obtain ⟨C, hC, hb⟩ := h ε hε
    refine ⟨5 * C * 3 ^ (τ + ε), by positivity, fun N hN => ?_⟩
    obtain ⟨r, P, hP, hcost⟩ := hb (3 * N) (by omega)
    obtain ⟨M, hM, hMc⟩ := mm_le_det P hP
    have hw : wireDimension N 1 = N := by simp [wireDimension]
    rw [hw]
    refine ⟨M, hM, ?_⟩
    calc (M.cost : ℝ) ≤ 5 * (P.cost : ℝ) := by exact_mod_cast hMc
      _ ≤ 5 * (C * ((3 * N : ℕ) : ℝ) ^ (τ + ε)) := by linarith
      _ = 5 * C * 3 ^ (τ + ε) * (N : ℝ) ^ (τ + ε) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)]
        ring
  have hbdd : BddBelow {τ : ℝ | FormalAdmissibleExponent F 1 1 1 τ} := by
    by_contra hnb
    have h1 := square_exponent F
    rw [formalOmega, Real.sInf_of_not_bddBelow hnb] at h1
    norm_num at h1
  have h2 : formalOmega F 1 1 1 ≤ τ := csInf_le hbdd hadm
  rwa [square_exponent] at h2

end

end ERHCorollaries.Determinant

#print axioms ERHCorollaries.Determinant.baur_strassen
#print axioms ERHCorollaries.Determinant.mm_le_det
#print axioms ERHCorollaries.Determinant.det_exponent_lower
