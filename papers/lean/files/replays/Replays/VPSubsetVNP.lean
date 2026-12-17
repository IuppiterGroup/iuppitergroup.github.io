-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
-- The definitions in namespace `OAI.Chk.VPVNP` are copied verbatim from openai/math,
-- lean/ComparatorChallenges/VPVNP.lean (Apache-2.0), to audit the statement.

import Mathlib

/-!
# Non-vacuity check for the VP ≠ VNP statement

The challenge states `IsVP ≠ IsVNP` as predicates on families `n ↦ MvPolynomial (Fin n × Bool) F`.
Inequality of predicates would also hold if some VP family failed to be VNP, which would make
the statement say nothing about lower bounds. We prove here, from the challenge definitions alone
(copied verbatim below, independent of OpenAI's proof), that every VP family is VNP. Hence
`IsVP ≠ IsVNP` is equivalent to the existence of a VNP family outside VP
(`ne_iff_exists_vnp_not_vp`), the usual meaning of VP ≠ VNP.

We also check that VP is not degenerate: a family of degree `n` with `n` multiplications is in VP.
-/

namespace OAI.Chk.VPVNP

open scoped Classical

/-! ## The challenge definitions, verbatim -/

def Computes {F σ : Type*} [Field F] (s : ℕ) (p : MvPolynomial σ F) : Prop :=
  ∃ v : Fin s → MvPolynomial σ F,
    let available (k : ℕ) (x : MvPolynomial σ F) :=
      (∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s, j.val < k ∧ v j = x
    available s p ∧ ∀ i : Fin s, ∃ a b, available i.val a ∧ available i.val b ∧
      (v i = a + b ∨ v i = a - b ∨ v i = a * b)

def PolynomiallyBounded (f : ℕ → ℕ) : Prop := ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

abbrev Family (F : Type*) [Field F] (σ : ℕ → Type) := (n : ℕ) → MvPolynomial (σ n) F

variable {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]

def PFamily (p : Family F σ) : Prop :=
  PolynomiallyBounded (fun n => Fintype.card (σ n)) ∧
    PolynomiallyBounded (fun n => (p n).totalDegree)

def IsVP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n, Computes (s n) (p n)

def IsVNP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ (W : ℕ → Type) (inst : ∀ n, Fintype (W n)) (g : Family F (fun n => σ n ⊕ W n)),
    PolynomiallyBounded (fun n => @Fintype.card _ (inst n)) ∧ IsVP g ∧ ∀ n,
      p n = ∑ y : W n → Bool, MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0))) (g n)

/-! ## VP ⊆ VNP -/

/-- Renaming variables maps a gate table to a gate table of the same size. -/
theorem computes_rename {σ' τ : Type*} (f : σ' → τ) {s : ℕ} {p : MvPolynomial σ' F}
    (h : Computes s p) : Computes s (MvPolynomial.rename f p) := by
  obtain ⟨v, hout, hgate⟩ := h
  refine ⟨fun i => MvPolynomial.rename f (v i), ?_, ?_⟩
  · -- the transported availability predicate
    have key : ∀ (k : ℕ) (x : MvPolynomial σ' F),
        ((∃ j : σ', MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
          ∃ j : Fin s, j.val < k ∧ v j = x) →
        ((∃ j : τ, MvPolynomial.X j = MvPolynomial.rename f x) ∨
          (∃ a : F, MvPolynomial.C a = MvPolynomial.rename f x) ∨
          ∃ j : Fin s, j.val < k ∧ MvPolynomial.rename f (v j) = MvPolynomial.rename f x) := by
      rintro k x (⟨j, rfl⟩ | ⟨a, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inl ⟨f j, (MvPolynomial.rename_X f j).symm⟩
      · exact Or.inr (Or.inl ⟨a, (MvPolynomial.rename_C f a).symm⟩)
      · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
    exact key s p hout
  · intro i
    obtain ⟨a, b, ha, hb, hop⟩ := hgate i
    have key : ∀ (x : MvPolynomial σ' F),
        ((∃ j : σ', MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
          ∃ j : Fin s, j.val < i.val ∧ v j = x) →
        ((∃ j : τ, MvPolynomial.X j = MvPolynomial.rename f x) ∨
          (∃ a : F, MvPolynomial.C a = MvPolynomial.rename f x) ∨
          ∃ j : Fin s, j.val < i.val ∧ MvPolynomial.rename f (v j) = MvPolynomial.rename f x) := by
      rintro x (⟨j, rfl⟩ | ⟨c, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inl ⟨f j, (MvPolynomial.rename_X f j).symm⟩
      · exact Or.inr (Or.inl ⟨c, (MvPolynomial.rename_C f c).symm⟩)
      · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
    refine ⟨MvPolynomial.rename f a, MvPolynomial.rename f b, key a ha, key b hb, ?_⟩
    dsimp only
    rcases hop with h | h | h <;> rw [h]
    · exact Or.inl (map_add _ a b)
    · exact Or.inr (Or.inl (map_sub _ a b))
    · exact Or.inr (Or.inr (map_mul _ a b))

/-- Every VP family is a VNP family: take no witness variables. -/
theorem isVNP_of_isVP (p : Family F σ) (hp : IsVP p) : IsVNP p := by
  obtain ⟨⟨hcard, hdeg⟩, s, hs, hc⟩ := hp
  refine ⟨⟨hcard, hdeg⟩, fun _ => Empty, fun _ => inferInstance,
    fun n => MvPolynomial.rename Sum.inl (p n), ⟨0, 0, 0, fun n _ => by simp⟩, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, s, hs, fun n => computes_rename Sum.inl (hc n)⟩
    · simpa [Fintype.card_sum] using hcard
    · obtain ⟨A, d, N, h⟩ := hdeg
      exact ⟨A, d, N, fun n hn => (MvPolynomial.totalDegree_rename_le _ _).trans (h n hn)⟩
  · intro n
    rw [Fintype.sum_unique, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename,
      Sum.elim_comp_inl, MvPolynomial.eval₂_eta]

/-- With VP ⊆ VNP, the challenge's `≠` says exactly that some VNP family is not in VP. -/
theorem ne_iff_exists_vnp_not_vp (F : Type*) [Field F] :
    (IsVP : Family F (fun n => Fin n × Bool) → Prop) ≠ IsVNP ↔
      ∃ p : Family F (fun n => Fin n × Bool), IsVNP p ∧ ¬ IsVP p := by
  constructor
  · intro hne
    by_contra hall
    refine hne (funext fun p => propext ⟨isVNP_of_isVP p, fun hv => ?_⟩)
    by_contra hnp
    exact hall ⟨p, hv, hnp⟩
  · rintro ⟨p, hv, hnp⟩ heq
    exact hnp ((congrFun heq p).symm ▸ hv)

/-! ## VP is not degenerate -/

/-- Powering without repeated squaring: `X^(n+1)` with `n+1` multiplication gates. -/
theorem computes_pow {σ' : Type*} (j : σ') (n : ℕ) :
    Computes (n + 1) ((MvPolynomial.X j : MvPolynomial σ' F) ^ (n + 1)) := by
  refine ⟨fun i => MvPolynomial.X j ^ (i.val + 1), ?_, fun i => ?_⟩
  · exact Or.inr (Or.inr ⟨Fin.last n, by simp, rfl⟩)
  · have hi := i.isLt
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · refine ⟨MvPolynomial.X j, MvPolynomial.C 1, Or.inl ⟨j, rfl⟩, Or.inr (Or.inl ⟨1, rfl⟩),
        Or.inr (Or.inr ?_)⟩
      show MvPolynomial.X j ^ (i.val + 1) = MvPolynomial.X j * MvPolynomial.C 1
      rw [h0, zero_add, pow_one, map_one, mul_one]
    · refine ⟨MvPolynomial.X j ^ (i.val - 1 + 1), MvPolynomial.X j,
        Or.inr (Or.inr ⟨⟨i.val - 1, by omega⟩, by simp only; omega, rfl⟩), Or.inl ⟨j, rfl⟩,
        Or.inr (Or.inr ?_)⟩
      show MvPolynomial.X j ^ (i.val + 1) = MvPolynomial.X j ^ (i.val - 1 + 1) * MvPolynomial.X j
      rw [Nat.sub_add_cancel hpos, pow_succ]

/-- The power family `x₀ⁿ` (and `1` at `n = 0`) on the challenge's variable sets. -/
noncomputable def powFamily (F : Type*) [Field F] : Family F (fun n => Fin n × Bool) :=
  fun n => if h : 0 < n then MvPolynomial.X (⟨0, h⟩, true) ^ n else 1

theorem powFamily_totalDegree (n : ℕ) : (powFamily F n).totalDegree = n := by
  by_cases h : 0 < n
  · simp only [powFamily, dif_pos h]
    exact MvPolynomial.totalDegree_X_pow _ n
  · simp only [powFamily, dif_neg h, MvPolynomial.totalDegree_one]
    omega

theorem computes_powFamily (n : ℕ) : Computes n (powFamily F n) := by
  by_cases h : 0 < n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [powFamily, dif_pos h]
    exact computes_pow _ k
  · obtain rfl : n = 0 := by omega
    simp only [powFamily, lt_irrefl, dif_neg, not_false_eq_true]
    exact ⟨Fin.elim0, Or.inr (Or.inl ⟨1, map_one _⟩), fun i => i.elim0⟩

/-- A family whose degree is exactly `n` is in VP: VP is not degenerate. -/
theorem isVP_powFamily : IsVP (powFamily F) := by
  refine ⟨⟨⟨2, 1, 0, fun n _ => ?_⟩, ⟨1, 1, 0, fun n _ => ?_⟩⟩,
    fun n => n, ⟨1, 1, 0, fun n _ => by simp⟩, computes_powFamily⟩
  · simp [Fintype.card_prod]; omega
  · show (powFamily F n).totalDegree ≤ 1 * n ^ 1
    rw [powFamily_totalDegree]; simp

end OAI.Chk.VPVNP

#print axioms OAI.Chk.VPVNP.isVNP_of_isVP
#print axioms OAI.Chk.VPVNP.ne_iff_exists_vnp_not_vp
#print axioms OAI.Chk.VPVNP.isVP_powFamily
#print axioms OAI.Chk.VPVNP.powFamily_totalDegree
