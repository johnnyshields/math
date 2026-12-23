import Lake
open Lake DSL

package «toeplitz-newton-boundary» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`weak.linter.style.header, false⟩,      -- replaced by our own doc.header* checks
    ⟨`weak.linter.style.longFile, .ofNat 1500⟩
  ]
  lintDriver := "batteries/runLinter"

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.34.1"

-- Declarations copied from unmerged Mathlib pull requests, shared across the
-- papers in this repository.  Each file names its source PR and that PR's
-- author; see `../../_lean_shared/Vendor/README.md`.  Delete a vendored file
-- when its PR merges and the Mathlib pin is bumped.
-- Required here because `Shields...TotallyNonneg.Compound` imports it.
lean_lib Vendor where
  srcDir := "../../_lean_shared"
  globs := #[.submodules `Vendor]

-- Our own Mathlib candidates, extracted from these papers and shared across
-- them, written in the form a Mathlib pull request would take; see
-- `../../_lean_shared/Shields/README.md`.  The namespace is `Shields` rather
-- than the upstream one so that nothing here can clash with Mathlib.
lean_lib Shields where
  srcDir := "../../_lean_shared"
  globs := #[.andSubmodules `Shields]

@[default_target]
lean_lib NewtonBoundary where
  globs := #[.andSubmodules `NewtonBoundary]
