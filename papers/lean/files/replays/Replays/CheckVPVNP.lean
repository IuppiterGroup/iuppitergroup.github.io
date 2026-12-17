-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
import OAI.Computability.VPVNP.ClassSeparation
import Replays.VPSubsetVNP

/-!
# Statement check for the VP ≠ VNP formalization

`Replays.VPSubsetVNP` holds verbatim copies of the challenge definitions
(`ComparatorChallenges/VPVNP.lean`) in namespace `OAI.Chk.VPVNP`. The first `example` is the
challenge statement written with the copies, closed by OpenAI's theorem; it typechecks only if
the copies agree with the solution's definitions. The second combines it with our proof that
VP ⊆ VNP: some family on the variables `Fin n × Bool` is in VNP and not in VP.
-/

universe u

example (F : Type u) [Field F] :
    (OAI.Chk.VPVNP.IsVP : OAI.Chk.VPVNP.Family F (fun n => Fin n × Bool) → Prop) ≠
      OAI.Chk.VPVNP.IsVNP :=
  OAI.Computability.VPVNP.Standalone.vp_ne_vnp F

theorem OAI.Chk.VPVNP.exists_vnp_not_vp (F : Type u) [Field F] :
    ∃ p : OAI.Chk.VPVNP.Family F (fun n => Fin n × Bool),
      OAI.Chk.VPVNP.IsVNP p ∧ ¬ OAI.Chk.VPVNP.IsVP p :=
  (OAI.Chk.VPVNP.ne_iff_exists_vnp_not_vp F).mp (OAI.Computability.VPVNP.Standalone.vp_ne_vnp F)

#print axioms OAI.Computability.VPVNP.Standalone.vp_ne_vnp
#print axioms OAI.Chk.VPVNP.exists_vnp_not_vp
#print axioms OAI.Computability.VPVNP.Valiant.Project.permanent_complete
