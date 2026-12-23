-- TODO-COPIED: skew-ribbon-clock/lean/lakefile.lean (package options, Vendor and Shields libraries unchanged; the paper libraries are this paper's)
import Lake
open Lake DSL

package «skew-restoration-clock» where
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

-- Modules copied from the sibling paper skew-gluing; see the `TODO-COPIED` line of each file.
lean_lib SkewGluing where
  globs := #[.submodules `SkewGluing]

-- Modules copied from the sibling ribbon-period tree; see the `TODO-COPIED` line of each file.
lean_lib SkewMarkedFactor where
  globs := #[.submodules `SkewMarkedFactor]

lean_lib SkewClassInflation where
  globs := #[.submodules `SkewClassInflation]

lean_lib SkewRibbonPeriod where
  globs := #[.submodules `SkewRibbonPeriod]

-- Modules copied from the sibling corner-descent tree; see the `TODO-COPIED` line of each file.
lean_lib GluingCore where
  globs := #[.submodules `GluingCore]

lean_lib SkewCornerDescent where
  globs := #[.submodules `SkewCornerDescent]

lean_lib SkewAreaInduction where
  globs := #[.submodules `SkewAreaInduction]

lean_lib CornerGluing where
  globs := #[.submodules `CornerGluing]

-- Modules copied from the sibling area-induction tree; see the `TODO-COPIED` line of each file.
lean_lib SkewJacobiNegative where
  globs := #[.submodules `SkewJacobiNegative]

lean_lib SkewBoundaryReconstruction where
  globs := #[.submodules `SkewBoundaryReconstruction]

lean_lib SkewRibbonCoarsenings where
  globs := #[.submodules `SkewRibbonCoarsenings]

lean_lib SkewRibbonRecognition where
  globs := #[.submodules `SkewRibbonRecognition]

lean_lib SkewPeriodComparison where
  globs := #[.submodules `SkewPeriodComparison]

-- Modules copied from the sibling coframe-rigidity trees; see the `TODO-COPIED` line of each file.
lean_lib SkewCofactorIndependence where
  globs := #[.submodules `SkewCofactorIndependence]

lean_lib SkewCoframeRigidity where
  globs := #[.submodules `SkewCoframeRigidity]

@[default_target]
lean_lib SkewRestorationClock where
  globs := #[.andSubmodules `SkewRestorationClock]
