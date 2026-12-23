-- TODO-COPIED: skew-ribbon-clock/lean/lakefile.lean (package options, Vendor and Shields libraries unchanged; the paper libraries are this paper's)
import Lake
open Lake DSL

package «skew-ribbon-fourier» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`weak.linter.style.header, false⟩,
    ⟨`weak.linter.style.longFile, .ofNat 1500⟩
  ]
  lintDriver := "batteries/runLinter"

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.34.1"

lean_lib Vendor where
  srcDir := "../../_lean_shared"
  globs := #[.submodules `Vendor]
  leanOptions := #[⟨`weak.linter.mathlibStandardSet, false⟩]

lean_lib Shields where
  srcDir := "../../_lean_shared"
  globs := #[.submodules `Shields]

-- Modules copied from the sibling ribbon papers; see the `TODO-COPIED` line of each file.
lean_lib SkewRibbonCoarsenings where
  globs := #[.submodules `SkewRibbonCoarsenings]

lean_lib SkewRibbonAYB where
  globs := #[.submodules `SkewRibbonAYB]

lean_lib SkewRibbonClock where
  globs := #[.submodules `SkewRibbonClock]

@[default_target]
lean_lib SkewRibbonFourier where
  globs := #[.andSubmodules `SkewRibbonFourier]
