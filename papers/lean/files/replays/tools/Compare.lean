-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
import Lean

/-!
# A small Comparator-style check

Usage (from `lean/replays`):
`lake env lean --run tools/Compare.lean <challenge module> <solution module> <theorem>...`

The challenge module (statement with `sorry`) and the solution module define the same
constant names, so they cannot be imported together. This program imports each into its own
`Environment` and walks every constant reachable from the named theorems' statements in the
challenge environment:

* a constant that the challenge imports from a library (Mathlib, Init, ...) must come from the
  same module in the solution environment and have the same type;
* a constant declared in the challenge file must exist in the solution environment with the same
  kind and the same type, and, for definitions, the same value (up to alpha-equivalence); for
  inductive types the parameters, indices, constructors and recursor rules must agree. Values of
  theorems are not compared (proof irrelevance), except that the named theorems must be
  theorems in the solution.

Finally it collects, by its own traversal of the solution environment (not the precomputed
axiom tables stored in the .olean files), every axiom that the named theorems depend on.
-/

open Lean

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `«<none>»

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-- Axioms reachable from `roots`, by a plain traversal of types and values. -/
partial def axiomsOf (env : Environment) (roots : Array Name) : IO (NameSet × Nat) := do
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => throw <| IO.userError s!"axiomsOf: unknown constant {n}"
    | some c =>
      let more : Array Name := match c with
        | .axiomInfo _ => #[]
        | .defnInfo v => v.value.getUsedConstants
        | .thmInfo v => v.value.getUsedConstants
        | .opaqueInfo v => v.value.getUsedConstants
        | .quotInfo _ => #[]
        | .inductInfo v => v.ctors.toArray ++ v.all.toArray
        | .ctorInfo v => #[v.induct]
        | .recInfo v => v.all.toArray ++ (v.rules.toArray.map (·.rhs.getUsedConstants)).flatten
      if c matches .axiomInfo _ then axs := axs.insert n
      todo := todo ++ c.type.getUsedConstants ++ more
  return (axs, seen.size)

def main (args : List String) : IO UInt32 := do
  let chal :: sol :: thms := args
    | IO.eprintln "usage: Compare <challenge module> <solution module> <theorem>..."; return 2
  let chalMod := chal.toName
  let thms := thms.map String.toName
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := chalMod }] {} (loadExts := false)
  let envS ← importModules #[{ module := sol.toName }] {} (loadExts := false)
  let mut todo : Array Name := thms.toArray
  let mut seen : NameSet := {}
  let mut errs : Array String := #[]
  let mut local_ : Array Name := #[]
  let mut nLib := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some cC := envC.find? n
      | errs := errs.push s!"{n}: not in the challenge environment"; continue
    let some cS := envS.find? n
      | errs := errs.push s!"{n}: not in the solution environment"; continue
    let mC := modOf envC n
    if mC != chalMod then
      -- A library constant: it must be the very same declaration in the solution environment.
      nLib := nLib + 1
      let mS := modOf envS n
      if mS != mC then errs := errs.push s!"{n}: from {mC} in the challenge but {mS} in the solution"
      if !(cC.type == cS.type) then errs := errs.push s!"{n}: library constant with different types"
      continue
    local_ := local_.push n
    if kindOf cC != kindOf cS then
      -- A `sorry` theorem in the challenge may only be matched by a theorem in the solution.
      errs := errs.push s!"{n}: {kindOf cC} in the challenge but {kindOf cS} in the solution"
    if cC.levelParams != cS.levelParams then errs := errs.push s!"{n}: universe parameters differ"
    if !(cC.type == cS.type) then errs := errs.push s!"{n}: TYPES DIFFER"
    todo := todo ++ cC.type.getUsedConstants
    match cC, cS with
    | .defnInfo a, .defnInfo b =>
      if !(a.value == b.value) then errs := errs.push s!"{n}: definition values differ"
      todo := todo ++ a.value.getUsedConstants
    | .opaqueInfo a, .opaqueInfo b =>
      if !(a.value == b.value) then errs := errs.push s!"{n}: opaque values differ"
      todo := todo ++ a.value.getUsedConstants
    | .inductInfo a, .inductInfo b =>
      if a.numParams != b.numParams || a.numIndices != b.numIndices || a.all != b.all ||
          a.ctors != b.ctors || a.isRec != b.isRec || a.isUnsafe != b.isUnsafe ||
          a.isReflexive != b.isReflexive || a.numNested != b.numNested then
        errs := errs.push s!"{n}: inductive headers differ"
      todo := todo ++ a.ctors.toArray ++ a.all.toArray
    | .ctorInfo a, .ctorInfo b =>
      if a.induct != b.induct || a.cidx != b.cidx || a.numParams != b.numParams ||
          a.numFields != b.numFields then
        errs := errs.push s!"{n}: constructor headers differ"
      todo := todo.push a.induct
    | .recInfo a, .recInfo b =>
      if a.numParams != b.numParams || a.numIndices != b.numIndices || a.numMotives != b.numMotives ||
          a.numMinors != b.numMinors || a.k != b.k || a.rules.length != b.rules.length ||
          !(a.rules.zip b.rules).all (fun (r, s) => r.ctor == s.ctor && r.nfields == s.nfields &&
            r.rhs == s.rhs) then
        errs := errs.push s!"{n}: recursors differ"
    | .thmInfo _, .thmInfo _ => pure ()   -- proofs are irrelevant
    | .axiomInfo _, _ => errs := errs.push s!"{n}: the challenge declares an axiom"
    | _, _ => pure ()
  IO.println s!"challenge {chal} vs solution {sol}"
  IO.println s!"constants compared: {seen.size} ({local_.size} declared in the challenge, {nLib} from libraries)"
  IO.println s!"challenge-local constants: {local_.qsort Name.lt}"
  for n in thms do
    if let some c := envS.find? n then
      IO.println s!"solution {n}: {kindOf c}, from module {modOf envS n}"
  let (axs, reach) ← axiomsOf envS thms.toArray
  IO.println s!"axioms reachable from the theorems in the solution ({reach} constants traversed): {axs.toList}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := axs.toList.filter (!allowed.contains ·)
  if !bad.isEmpty then errs := errs.push s!"non-standard axioms: {bad}"
  if errs.isEmpty then
    IO.println "RESULT: AGREE (all statements and the definitions they use are identical)"
    return 0
  else
    for e in errs do IO.println s!"MISMATCH {e}"
    IO.println s!"RESULT: {errs.size} problems"
    return 1
