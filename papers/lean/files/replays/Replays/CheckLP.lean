-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
-- The definitions in namespace `OAI.Chk.LP` are copied from openai/math,
-- lean/ComparatorChallenges/LinearProgramming.lean (Apache-2.0), to check statement fidelity.

import OAI.Optimization.LinearProgramming.Optimization

/-!
# Statement check for the strongly polynomial LP formalization

The definitions below are copied from the comparator challenge
`ComparatorChallenges/LinearProgramming.lean` into a fresh namespace `OAI.Chk.LP`. The challenge's
inductive type `Instr` and structure `State` are nominal, so they are taken from the solution;
`tools/Compare.lean` checks separately that they are identical declarations. Dot notation on
`State` (`s.putData`) is written as an application of the copied function.

The two `example`s close the challenge statements, phrased with the copied definitions, by
OpenAI's theorems. This typechecks only if the copied definitions agree with the solution's.
-/

namespace OAI.Chk.LP

open OAI.Optimization.LinearProgramming.RAM (Instr Program State)
open Matrix

variable {K : Type*}

def start [Zero K] (dims : List Nat) (input : List K) : State K where
  pc := 0
  data i := input[i]?.getD 0
  index i := dims[i]?.getD 0
  output := none

def putData (s : State K) (dst : Nat) (x : K) : State K :=
  { s with pc := s.pc + 1, data := Function.update s.data dst x }

def putIndex (s : State K) (dst x : Nat) : State K :=
  { s with pc := s.pc + 1, index := Function.update s.index dst x }

def execInstr [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (i : Instr) (s : State K) : Option (State K) :=
  match i with
  | .const d q => some (putData s d (q : K))
  | .copy d a => some (putData s d (s.data a))
  | .add d a b => some (putData s d (s.data a + s.data b))
  | .sub d a b => some (putData s d (s.data a - s.data b))
  | .mul d a b => some (putData s d (s.data a * s.data b))
  | .div d a b => if s.data b = 0 then none else some (putData s d (s.data a / s.data b))
  | .load d a => some (putData s d (s.data (s.index a)))
  | .store a d => some (putData s (s.index a) (s.data d))
  | .addrConst d n => some (putIndex s d n)
  | .addrCopy d a => some (putIndex s d (s.index a))
  | .incr d a => some (putIndex s d (s.index a + 1))
  | .decr d a => some (putIndex s d (s.index a - 1))
  | .addrLoad d a => some (putIndex s d (s.index (s.index a)))
  | .addrStore a d => some (putIndex s (s.index a) (s.index d))
  | .branchLT a b yes no => some { s with pc := if s.data a < s.data b then yes else no }
  | .branchAddrLT a b yes no => some { s with pc := if s.index a < s.index b then yes else no }
  | .jump target => some { s with pc := target }
  | .halt tag => some { s with output := some tag }

def step [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Program) (s : State K) : Option (State K) :=
  match s.output, p[s.pc]? with
  | none, some i => execInstr i s
  | _, _ => none

def Trace [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Program) (s : State K) (k : Nat) (t : Fin (k + 1) → State K) : Prop :=
  t 0 = s ∧ ∀ i : Fin k, step p (t i.castSucc) = some (t i.succ)

def polyBound (c e n : Nat) : Nat := c * (n + 1) ^ e

def ratBits (q : ℚ) : Nat := 3 + q.num.natAbs.log2 + q.den.log2

def totalBits (xs : List ℚ) : Nat := (xs.map ratBits).sum

def scalarBound (B : Nat) (s : State ℚ) : Prop := ∀ j, ratBits (s.data j) ≤ B

def lpInput {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) : List K :=
  (List.ofFn fun i => List.ofFn (A i)).flatten ++ List.ofFn b

def readVector (s : State K) (offset n : Nat) : Fin n → K := fun i => s.data (offset + i.val)

def Feasible [Field K] [LinearOrder K] {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (x : Fin d → K) : Prop := A *ᵥ x ≤ b

def Certificate [Field K] [LinearOrder K] {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b y : Fin m → K) : Prop :=
  0 ≤ y ∧ A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y < 0 ∧
    (Finset.univ.filter fun i => y i ≠ 0).card ≤ A.rank + 1

def FeasibilityOutput [Field K] [LinearOrder K] {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (s : State K) : Prop :=
  (s.output = some 0 ∧ Feasible A b (readVector s 0 d)) ∨
  (s.output = some 1 ∧ Certificate A b (readVector s 0 m))

def OptimizationOutput {m d : Nat} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (c : Fin d → ℚ) (s : State ℚ) : Prop :=
  let x := readVector s 0 d
  let y := readVector s d m
  let value := s.data (d + m)
  let v := readVector s d d
  (s.output = some 0 ∧ Certificate A b (readVector s 0 m)) ∨
  (s.output = some 1 ∧ Feasible A b x ∧ 0 ≤ y ∧ A.transpose *ᵥ y = c ∧
    c ⬝ᵥ x = value ∧ b ⬝ᵥ y = value ∧ ∀ z, Feasible A b z → c ⬝ᵥ z ≤ value) ∨
  (s.output = some 2 ∧ Feasible A b x ∧ A *ᵥ v ≤ 0 ∧ c ⬝ᵥ v = 1)

def StronglyPolynomialFeasibility : Prop :=
  ∃ (p : Program) (c e bC bE : Nat), ∀ (m d : Nat), 0 < m → 0 < d →
    ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
      Trace p (start [m, d] (lpInput A b)) k t ∧ k ≤ polyBound c e (m + d) ∧
      (∀ i, scalarBound (polyBound bC bE (totalBits (lpInput A b))) (t i)) ∧
      FeasibilityOutput A b (t (Fin.last k))

def StronglyPolynomialOptimization : Prop :=
  ∃ (p : Program) (c e bC bE : Nat), ∀ (m d : Nat), 0 < m → 0 < d →
    ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (obj : Fin d → ℚ),
    let input := lpInput A b ++ List.ofFn obj
    ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
      Trace p (start [m, d] input) k t ∧ k ≤ polyBound c e (m + d) ∧
      (∀ i, scalarBound (polyBound bC bE (totalBits input)) (t i)) ∧
      OptimizationOutput A b obj (t (Fin.last k))

/-! The machine semantics agree with the solution's. The elaborator does not unfold the
two compiled `match` expressions against each other, so we prove the agreement by cases. -/

open OAI.Optimization.LinearProgramming in
theorem execInstr_eq [Field K] [LinearOrder K] [IsStrictOrderedRing K] (i : Instr) (s : State K) :
    execInstr i s = RAM.execInstr i s := by
  cases i <;> rfl

open OAI.Optimization.LinearProgramming in
theorem step_eq [Field K] [LinearOrder K] [IsStrictOrderedRing K] (p : Program) (s : State K) :
    step p s = RAM.step p s := by
  unfold step RAM.step
  cases s.output <;> cases p[s.pc]? <;> simp [execInstr_eq]

open OAI.Optimization.LinearProgramming in
theorem trace_eq [Field K] [LinearOrder K] [IsStrictOrderedRing K] (p : Program) (s : State K)
    (k : Nat) (t : Fin (k + 1) → State K) : Trace p s k t ↔ RAM.Trace p s k t := by
  simp only [Trace, RAM.Trace, step_eq]

open OAI.Optimization.LinearProgramming in
theorem feasibility_iff : StronglyPolynomialFeasibility ↔
    OAI.Optimization.LinearProgramming.StronglyPolynomialFeasibility := by
  simp only [StronglyPolynomialFeasibility, OAI.Optimization.LinearProgramming.StronglyPolynomialFeasibility,
    trace_eq]
  rfl

open OAI.Optimization.LinearProgramming in
theorem optimization_iff : StronglyPolynomialOptimization ↔
    OAI.Optimization.LinearProgramming.StronglyPolynomialOptimization := by
  simp only [StronglyPolynomialOptimization, OAI.Optimization.LinearProgramming.StronglyPolynomialOptimization,
    trace_eq]
  rfl

/-- The challenge's feasibility statement, closed by OpenAI's theorem. -/
example : StronglyPolynomialFeasibility :=
  feasibility_iff.mpr OAI.Optimization.LinearProgramming.strongly_polynomial_feasibility

/-- The challenge's optimization statement, closed by OpenAI's theorem. -/
example : StronglyPolynomialOptimization :=
  optimization_iff.mpr OAI.Optimization.LinearProgramming.strongly_polynomial_optimization

end OAI.Chk.LP

#print axioms OAI.Optimization.LinearProgramming.strongly_polynomial_feasibility
#print axioms OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
#print axioms OAI.Chk.LP.feasibility_iff
#print axioms OAI.Chk.LP.optimization_iff
