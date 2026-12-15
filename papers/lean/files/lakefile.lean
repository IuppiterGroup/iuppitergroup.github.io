import Lake
open Lake DSL

-- Minimal build of the import closure of OpenAI's ERH formalization
-- (OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures): it needs only Mathlib.
-- Toolchain and Mathlib pin copied from openai/math lean/lean-toolchain and lake-manifest.json.
package erhbuild where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib OAI where
  globs := #[.submodules `OAI]

lean_lib ComparatorChallenges where
  globs := #[.submodules `ComparatorChallenges]
