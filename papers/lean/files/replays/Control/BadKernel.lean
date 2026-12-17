-- Negative control for the kernel replay (luppiter Group LLC, prepared with Claude).
-- Adds `Control.bad : False` with the proof term `True.intro`, skipping the kernel's type check.
-- The elaborator accepts it; `leanchecker --fresh Control.BadKernel` must reject it.
import Lean
open Lean Elab Command in
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl (.thmDecl { name := `Control.bad, levelParams := [], type := mkConst ``False,
                      value := mkConst ``True.intro })
