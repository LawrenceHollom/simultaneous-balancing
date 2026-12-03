import Lake
open Lake DSL

package «komlos-steinitz» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "db584cd6d46c92f209a44c0f1c829460d327499d"

lean_lib OAI where
  globs := #[.submodules `OAI]

@[default_target]
lean_lib KomlosSteinitz
