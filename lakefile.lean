import Lake
open Lake DSL

package "thuemorse" where
  -- add package configuration options here

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"

lean_lib «Thuemorse» where
  -- add library configuration options here

@[default_target]
lean_exe "thuemorse" where
  root := `Main
