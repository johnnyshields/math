import Lake
open Lake DSL

package «skew-area-induction» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`weak.linter.style.header, false⟩,
    ⟨`weak.linter.style.longFile, .ofNat 1500⟩
  ]
  lintDriver := "batteries/runLinter"

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.34.1"

-- Declarations copied from unmerged Mathlib pull requests and external Lean
-- projects, shared across the papers in this repository.  Each unit names its
-- source and author; see `../../_lean_shared/Vendor/README.md`.
lean_lib Vendor where
  srcDir := "../../_lean_shared"
  globs := #[.submodules `Vendor]
  leanOptions := #[⟨`weak.linter.mathlibStandardSet, false⟩]

-- Our own Mathlib candidates, extracted from these papers and shared across
-- them; see `../../_lean_shared/Shields/README.md`.
lean_lib Shields where
  srcDir := "../../_lean_shared"
  globs := #[.submodules `Shields]

-- Copied companion-paper dependencies; copied modules carry `TODO-COPIED` headers.
lean_lib SkewGluing where
  globs := #[.andSubmodules `SkewGluing]

lean_lib SkewJacobiNegative where
  globs := #[.submodules `SkewJacobiNegative]

lean_lib SkewBoundaryReconstruction where
  globs := #[.submodules `SkewBoundaryReconstruction]

lean_lib SkewClassInflation where
  globs := #[.submodules `SkewClassInflation]

lean_lib SkewRibbonCoarsenings where
  globs := #[.submodules `SkewRibbonCoarsenings]

lean_lib SkewMarkedFactor where
  globs := #[.submodules `SkewMarkedFactor]

lean_lib SkewCofactorIndependence where
  globs := #[.submodules `SkewCofactorIndependence]

lean_lib SkewCoframeRigidity where
  globs := #[.submodules `SkewCoframeRigidity]

lean_lib CornerGluing where
  globs := #[.submodules `CornerGluing]

lean_lib GluingCore where
  globs := #[.submodules `GluingCore]

lean_lib SkewCornerDescent where
  globs := #[.submodules `SkewCornerDescent]

lean_lib SkewRibbonPeriod where
  globs := #[.submodules `SkewRibbonPeriod]

lean_lib SkewRibbonRecognition where
  globs := #[.submodules `SkewRibbonRecognition]

lean_lib SkewPeriodComparison where
  globs := #[.submodules `SkewPeriodComparison]

@[default_target]
lean_lib SkewAreaInduction where
  globs := #[.andSubmodules `SkewAreaInduction]
