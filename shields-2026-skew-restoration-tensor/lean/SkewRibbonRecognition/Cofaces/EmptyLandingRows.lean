-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyLandingRows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyLandingRows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyLandingRows.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingThetaOrd
import SkewRibbonRecognition.Cofaces.OrdinaryLandingRows
import SkewRibbonRecognition.Comparison.LandingFirstRespLists

/-!
# The native lists and phases of an empty landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:empty-chart`: at an
empty finer the phases are `s = t = 0`, the width is `0` and `N_J = r`.  The listings of the native
rows and columns satisfy the listing hypotheses, and the top row `r + s = N_J` is a row of the
finer while `s = 0` is not.

* `emptyPhases`, `landing_listingsE`, `phase_s_notMem_betaXE`, `rowSucc_mem_betaXE`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section Landing

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W = ∅)
include hc hW

omit hc in
/-- The phases of an empty finer. -/
theorem emptyPhases : L.μ.HasPhases ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) := Or.inl ⟨hW, rfl, rfl⟩

omit hc in
/-- The width of an empty finer. -/
theorem emptyWidth : L.μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW

/-- The span of an empty finer is its period. -/
theorem emptySpan : (span L.μ.E : ℤ) = L.μ.period := by
  have hl := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  have := emptyWidth hW
  omega

/-- The chart's listings of the native rows and columns of an empty finer. -/
theorem landing_listingsE :
    Function.Injective (listOf (landingRows L) (landingRows L).card) ∧
    Function.Injective (listOf (landingColsOrd L 0) (landingRows L).card) ∧
    (∀ x, x ∈ Finset.univ.image (listOf (landingRows L) (landingRows L).card) ↔
      x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period) ∧
    (∀ y, y ∈ Finset.univ.image (listOf (landingColsOrd L 0) (landingRows L).card) ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ 0) := by
  classical
  have hl := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hph := emptyPhases hW
  have hcols := Comparison.landingColsOrd_eq hc hph
  have hcnt := (landing_native_counts hc hph).1
  simp only [Nat.cast_zero] at hcols hcnt
  have hcard : (landingColsOrd L 0).card = (landingRows L).card := by
    rw [hcols, landingRows_eq L]
    exact hcnt
  refine ⟨listOf_injective _ rfl, listOf_injective _ hcard, fun x => ?_, fun y => ?_⟩
  · rw [mem_image_listOf _ rfl, landingRows_eq L]
    unfold nativeRows
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxr⟩
      exact ⟨hx, by have := ((mem_betaX_iff_Xw hJ x).1 hx).1; omega, hxr⟩
    · rintro ⟨hx, -, hxr⟩
      exact ⟨hx, hxr⟩
  · rw [mem_image_listOf _ hcard, hcols]
    unfold nativeCols
    rw [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hyt, hy, hyr⟩
      exact ⟨hy, ((mem_betaY_iff_Yw hJ y).1 hy).1, hyr, hyt⟩
    · rintro ⟨hy, -, hyr, hyt⟩
      exact ⟨hyt, hy, hyr⟩

omit hc hW in
/-- The returned phase `s = 0` is not a row of an empty finer. -/
theorem phase_s_notMem_betaXE : (0 : ℤ) ∉ betaX L.μ.E := fun h =>
  absurd ((mem_betaX_iff_Xw L.legal.1.1 0).1 h).1 (by omega)

/-- The top row `r + s = N_J` is a row of an empty finer. -/
theorem rowSucc_mem_betaXE : L.μ.period + 0 ∈ betaX L.μ.E := by
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  have := emptySpan hc hW
  rw [add_zero, ← this, span_eq_xi_zero hJ]
  exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩

end Landing

end SkewRibbonRecognition
