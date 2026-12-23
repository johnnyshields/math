import Lake
open Lake DSL

package «skew-restoration-bash» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`weak.linter.style.header, false⟩,
    ⟨`weak.linter.style.longFile, .ofNat 1500⟩
  ]
  lintDriver := "batteries/runLinter"

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.34.1"
require «skew-area-induction» from "../../skew-area-induction/lean"

@[default_target]
lean_lib SkewRestorationBash where
  globs := #[.andSubmodules `SkewRestorationBash]
