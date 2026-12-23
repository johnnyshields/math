/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsHeadBlock
import SkewRestorationBash.Exit.StraightHeadNativeBoards

/-!
# The head flags of an occupied-grid receipt are the words of its component

The child of a `CentralOccupiedGridReceipt` is the beta diagram of an actual component `Y` of the
interior of the read (`central_actual_component_of_full_placement`).  The retained rows and columns
of its proper board inside `[1, w]` are exactly the positions where the closed words `X`, `Y` of `Y`
are one.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

theorem receipt_component {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (hD : IsConnectedSkew D) (A : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior D),
      cellProfile Y = ⟨A.rank, connectedBetaProfile A.child A.normalized A.connected⟩ ∧
      span Y = η.period.toNat + η.width := by
  obtain ⟨Y, hY, hProf, hspan, -, -⟩ := central_actual_component_of_full_placement hD A.child
    A.connected A.normalized A.childSpan A.before A.after A.seats A.rowsPlaced A.colsPlaced
  exact ⟨Y, hY, hProf, hspan⟩

/-- The retained head rows and columns of the receipt's proper board are the words of its
component. -/
theorem receipt_head_flags {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (hD : IsConnectedSkew D) (hp : 0 < η.period.toNat)
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior D), IsConnectedSkew Y ∧
      span Y = η.period.toNat + η.width ∧
      ∀ x : ℕ, 0 < x → x ≤ η.width →
        ((∃ i, (A.border.rows (Sum.inl i)).val = x) ↔ Xw Y (x : ℤ) = 1) ∧
        ((∃ i, (A.border.cols (Sum.inl i)).val = x) ↔ Yw Y (x : ℤ) = 1) := by
  obtain ⟨Y, hY, hProf, hspan⟩ := receipt_component hD A
  have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hY
  refine ⟨Y, hY, hy, hspan, fun x hx0 hxw => ?_⟩
  have hxs : x < span Y := by rw [hspan]; omega
  have hrows : Set.range (rowPos (chartBeta Y)) = Set.range (rowPos A.child) := by
    unfold chartBeta
    rw [hProf, placed_profile_beta_eq]
  have hcols : Set.range (colPos (chartBeta Y)) = Set.range (colPos A.child) := by
    unfold chartBeta
    rw [hProf, placed_profile_beta_eq]
  constructor
  · rw [← mem_range_rowPos_iff_Xw hy hx0 hxs, hrows]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [← A.border.rowCoord i]; exact hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [← hi, A.border.rowCoord i]⟩
  · rw [← mem_range_colPos_iff_Yw hy hx0 hxs, hcols]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [← A.border.colCoord i]; exact hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [← hi, A.border.colCoord i]⟩

end SkewRestorationBash
