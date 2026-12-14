import Lake
open Lake DSL

package «goldbach_zfc_reduction» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.15.0"

@[default_target]
lean_lib «GoldbachZfcReduction» where
  globs := #[.submodules `GoldbachZfcReduction]
