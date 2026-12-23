-- TODO-COPIED: skew-ribbon-period/lean/lakefile.lean
import Lake
open Lake DSL

package «skew-period-comparison» where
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

lean_lib GluingCore where
  globs := #[.submodules `GluingCore]

lean_lib CornerGluing where
  globs := #[.submodules `CornerGluing]

lean_lib SkewCornerDescent where
  globs := #[.submodules `SkewCornerDescent]

lean_lib SkewGluing where
  globs := #[.submodules `SkewGluing]

lean_lib SkewMarkedFactor where
  globs := #[.submodules `SkewMarkedFactor]

lean_lib SkewClassInflation where
  globs := #[.submodules `SkewClassInflation]

lean_lib SkewJacobiNegative where
  globs := #[.submodules `SkewJacobiNegative]

lean_lib SkewBoundaryReconstruction where
  globs := #[.submodules `SkewBoundaryReconstruction]

lean_lib SkewRibbonCoarsenings where
  globs := #[.submodules `SkewRibbonCoarsenings]

lean_lib SkewCofactorIndependence where
  globs := #[.submodules `SkewCofactorIndependence]

lean_lib SkewRibbonPeriod where
  globs := #[.submodules `SkewRibbonPeriod]

@[default_target]
lean_lib SkewPeriodComparison where
  globs := #[.andSubmodules `SkewPeriodComparison]
