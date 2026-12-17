-- Copyright 2026 luppiter Group LLC. Prepared with Claude.
-- Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
import Lake
open Lake DSL

/-!
Independent replays of three openai/math proofs (HEAD d8a83e95f):
`OAI.Geometry.Hirsch.Main`, `OAI.Optimization.LinearProgramming.Optimization` and
`OAI.Computability.VPVNP.ClassSeparation`.

Mathlib d13f23b and its dependencies are path dependencies on the copies already built in
`../erh-build`, so their oleans are reused, not rebuilt. Toolchain v4.34.1, as in openai/math.
-/
package replays where
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

-- Mathlib d13f23b and the exact revisions it pins (same as openai/math lake-manifest.json).
require mathlib from "../erh-build/.lake/packages/mathlib"
require batteries from "../erh-build/.lake/packages/batteries"
require Qq from "../erh-build/.lake/packages/Qq"
require aesop from "../erh-build/.lake/packages/aesop"
require proofwidgets from "../erh-build/.lake/packages/proofwidgets"
  with NameMap.empty.insert `errorOnBuild
    "replays: ProofWidgets must reuse the JS built in erh-build"
require importGraph from "../erh-build/.lake/packages/importGraph"
require LeanSearchClient from "../erh-build/.lake/packages/LeanSearchClient"
require plausible from "../erh-build/.lake/packages/plausible"
require Cli from "../erh-build/.lake/packages/Cli"

-- Packages for OAI.Optimization.LinearProgramming.Optimization, pinned to the exact revisions
-- in openai/math lean/lake-manifest.json (HexLLLMathlib and HexBareiss are direct requirements
-- there; the others are its inherited entries, pinned here at the same revisions).
require HexLLLMathlib from git
  "https://github.com/leanprover/hex-lll-theory.git" @ "761108380d7bdae23181785d52703b4883388da1"
require HexBareiss from git
  "https://github.com/leanprover/hex-bareiss.git" @ "fea7d537c14531b3a699530f5c7776f69f0ed9a9"
require HexMatrix from git
  "https://github.com/leanprover/hex-matrix.git" @ "3ce0f3dcaf3b51a23af13aa15f8524f387aa015f"
require HexDeterminant from git
  "https://github.com/leanprover/hex-determinant.git" @ "dedc6f2f05b28ebeb66bb74c6d50f8975a67fa2e"
require HexRowReduce from git
  "https://github.com/leanprover/hex-row-reduce.git" @ "e0457cf4a48eecc7c78922cef6f5f8616f0e9a42"
require HexGramSchmidt from git
  "https://github.com/leanprover/hex-gram-schmidt.git" @ "b429e7229f1af397373da1da5ad1b06c8f9a8287"
require HexMatrixMathlib from git
  "https://github.com/leanprover/hex-matrix-mathlib.git" @ "60118ab8450fe128d4eb496ed27a83421081814a"
require HexBareissMathlib from git
  "https://github.com/leanprover/hex-bareiss-mathlib.git" @ "cd1d120172a3476fdb43c4baf0d4e490a57d913a"
require HexDeterminantMathlib from git
  "https://github.com/leanprover/hex-determinant-mathlib.git" @ "001818150bfeffc8699696e5ae8733723959292b"
require HexRowReduceMathlib from git
  "https://github.com/leanprover/hex-row-reduce-mathlib.git" @ "22934275fd44d164042a961a7c181391eca57310"
require HexGramSchmidtMathlib from git
  "https://github.com/leanprover/hex-gram-schmidt-mathlib.git" @ "c5c8f0561e94b06af7a05e2938ecdc07bc02d325"
require HexLLL from git
  "https://github.com/leanprover/hex-lll.git" @ "5676b60afa8401aea99c77091e94152d07e9c222"
require HexBasic from git
  "https://github.com/leanprover/hex-basic.git" @ "38d0794d2a3dae4ca080b40e0694d212cc357f33"
require HexArith from git
  "https://github.com/leanprover/hex-arith.git" @ "28ee623fae982665bc46301eaa50057c1ead224a"

-- Packages for OAI.Computability.VPVNP.ClassSeparation, pinned to the exact revisions in
-- openai/math lean/lake-manifest.json (direct requirements there).
require complexitylib from git
  "https://github.com/cslib-community/complexitylib.git" @ "242879e6913ca3b29005f7c48536896983d2ad2f"
require cslib from git
  "https://github.com/leanprover/cslib" @ "254e30e6d4299c51323aaeaf5f51a4763b375d4a"
require lemmata from git
  "https://github.com/ZIB-IOL/lemmata.git" @ "a2dd430f283febd755a6ee6932d0b0fdabfb330c" / "lean"

lean_lib OAI where
  globs := #[.submodules `OAI]

lean_lib Replays where
  globs := #[.submodules `Replays]

-- The challenge statement files, copied verbatim from openai/math lean/ComparatorChallenges/.
lean_lib ComparatorChallenges where
  globs := #[.submodules `ComparatorChallenges]

-- Negative control for the kernel replay: a module whose one theorem skipped the kernel check.
lean_lib Control where
  globs := #[.submodules `Control]
