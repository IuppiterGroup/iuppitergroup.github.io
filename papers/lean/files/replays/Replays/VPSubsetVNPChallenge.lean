-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
import Replays.VPSubsetVNP
import ComparatorChallenges.VPVNP

/-!
# The VP ⊆ VNP check, on the challenge's own constants

`Replays.VPSubsetVNP` proves its lemmas for verbatim copies of the challenge definitions. Here the
same lemmas are applied to the constants of `ComparatorChallenges.VPVNP` itself (the statement file
with `sorry`; only its definitions are used, never its theorem `vp_ne_vnp`). Each `example`
typechecks only if the copies agree with the challenge definitions.
-/

open OAI.Computability.VPVNP.Valiant.Project in
example {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)] (p : Family F σ) :
    IsVP p → IsVNP p :=
  OAI.Chk.VPVNP.isVNP_of_isVP p

open OAI.Computability.VPVNP.Valiant.Project in
example (F : Type*) [Field F] :
    (IsVP : Family F (fun n => Fin n × Bool) → Prop) ≠ IsVNP ↔
      ∃ p : Family F (fun n => Fin n × Bool), IsVNP p ∧ ¬ IsVP p :=
  OAI.Chk.VPVNP.ne_iff_exists_vnp_not_vp F

open OAI.Computability.VPVNP.Valiant.Project in
example (F : Type*) [Field F] : IsVP (OAI.Chk.VPVNP.powFamily F) :=
  OAI.Chk.VPVNP.isVP_powFamily
