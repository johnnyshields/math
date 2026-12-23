import Lake
open Lake DSL

package «skew-restoration-tensor» where
  weakLeanArgs := #["-j", "1"]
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

 lean_lib Shields where
   srcDir := "../../_lean_shared"
   globs := #[.submodules `Shields]

 lean_lib SkewGluing where
   globs := #[.submodules `SkewGluing]

 lean_lib SkewRestorationClock where
  globs := #[.submodules `SkewRestorationClock]

lean_lib SkewClassInflation where
  globs := #[.submodules `SkewClassInflation]

lean_lib SkewMarkedFactor where
  globs := #[.submodules `SkewMarkedFactor]

lean_lib SkewRibbonPeriod where
  globs := #[.submodules `SkewRibbonPeriod]

lean_lib CornerGluing where
  globs := #[.submodules `CornerGluing]

lean_lib SkewCornerDescent where
  globs := #[.submodules `SkewCornerDescent]

lean_lib SkewCofactorIndependence where
  globs := #[.submodules `SkewCofactorIndependence]

lean_lib SkewCoframeRigidity where
  globs := #[.submodules `SkewCoframeRigidity]

-- Modules copied from the sibling corner-descent tree; see the `TODO-COPIED` line of each file.
lean_lib GluingCore where
  globs := #[.submodules `GluingCore]

lean_lib SkewAreaInduction where
  globs := #[.submodules `SkewAreaInduction]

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

@[default_target]
lean_lib SkewRestorationTensor where
  globs := #[.andSubmodules `SkewRestorationTensor]
