/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadSlotHeads

/-!
# The kinds of window between surviving grid boundaries

A window starting at an odd boundary `2k + 1` is the central window `[kp + w + 1, (k+1)p)`; one
starting at an even boundary `2j` of an occupied slot is the child window
`[jp, (j+1)p + w + 1)`; one starting past the span contains no row.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

open scoped Classical in
theorem slotNext_odd (occ : ℕ → Prop) [DecidablePred occ] (k : ℕ) :
    slotNext occ (2 * k + 1) = 2 * k + 2 := by
  unfold slotNext
  rw [if_neg (by omega)]

open scoped Classical in
theorem slotNext_occ (occ : ℕ → Prop) [DecidablePred occ] (j : ℕ) (h : occ j) :
    slotNext occ (2 * j) = 2 * j + 3 := by
  unfold slotNext
  rw [if_pos ⟨by omega, by simpa using h⟩]

open scoped Classical in
theorem slotNext_vacant (occ : ℕ → Prop) [DecidablePred occ] (j : ℕ) (h : ¬ occ j) :
    slotNext occ (2 * j) = 2 * j + 1 := by
  unfold slotNext
  rw [if_neg (by rintro ⟨-, h2⟩; apply h; simpa using h2)]

open scoped Classical in
/-- A window starting at an odd boundary is the central window. -/
theorem slotWindow_odd (G : Diagram) {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (p w₀ u k : ℕ)
    (hu : slotIdx (fun j => PlacedPositiveComponent (chartBeta G) (j * p) (j * p + (p + w₀))) u =
      2 * k + 1) :
    slotWindow G P hT p w₀ u =
      properWindowDet P hT (headCutSeq p w₀ (2 * k + 1)) (headCutSeq p w₀ (2 * k + 1 + 1)) := by
  unfold slotWindow
  have h1 : slotIdx (fun j => PlacedPositiveComponent (chartBeta G) (j * p) (j * p + (p + w₀)))
      (u + 1) = 2 * k + 2 := by
    show slotNext _ (slotIdx _ u) = _
    rw [hu, slotNext_odd]
  rw [hu, h1]

open scoped Classical in
/-- A window starting at an occupied even boundary is the child window. -/
theorem slotWindow_child (G : Diagram) {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (p w₀ u j : ℕ)
    (hu : slotIdx (fun j => PlacedPositiveComponent (chartBeta G) (j * p) (j * p + (p + w₀))) u =
      2 * j)
    (hj : PlacedPositiveComponent (chartBeta G) (j * p) (j * p + (p + w₀))) :
    slotWindow G P hT p w₀ u =
      properWindowDet P hT (j * p) ((j + 1) * p + w₀ + 1) := by
  unfold slotWindow
  have h1 : slotIdx (fun j => PlacedPositiveComponent (chartBeta G) (j * p) (j * p + (p + w₀)))
      (u + 1) = 2 * j + 3 := by
    show slotNext _ (slotIdx _ u) = _
    rw [hu, slotNext_occ _ j hj]
  rw [hu, h1, headCutSeq_even, show 2 * j + 3 = 2 * (j + 1) + 1 by ring, headCutSeq_odd]

open scoped Classical in
/-- A window starting past the span contains no row of the proper square. -/
theorem slotWindow_trailing (G : Diagram) {r n M : ℕ} (P : Profile r)
    (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w₀ u : ℕ) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (hu : 2 * M + 1 ≤ slotIdx
      (fun j => PlacedPositiveComponent (chartBeta G) (j * p) (j * p + (p + w₀))) u) :
    slotWindow G P hT p w₀ u = 1 := by
  unfold slotWindow
  apply properWindowDet_empty
  intro i ⟨h1, _⟩
  have h2 := headCutSeq_monotone p w₀ hw hu
  rw [headCutSeq_odd] at h2
  have := (wholeProperRows P hT i).isLt
  omega

end SkewRestorationBash
