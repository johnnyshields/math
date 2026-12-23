/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsTailBlock
import SkewRestorationBash.Exit.CellsReceiptFlags

/-!
# The terminal proper head of an occupied-grid receipt

The terminal block `[p, p + w]` of the proper inverse of the child of a `CentralOccupiedGridReceipt`
is determined by the retained rows and columns of the child inside `[p, p + w]`, which are the
positions where the closed words of its component are one.  Two receipts whose components have the
same words on `[p, p + w - 1]` have the same terminal proper block.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

/-- The retained rows and columns of the proper board at positions `0 < x < p + w` are the words of
the component. -/
theorem receipt_all_flags {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (hD : IsConnectedSkew D)
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior D), IsConnectedSkew Y ∧
      span Y = η.period.toNat + η.width ∧
      ∀ x : ℕ, 0 < x → x < η.period.toNat + η.width →
        ((∃ i, (A.border.rows (Sum.inl i)).val = x) ↔ Xw Y (x : ℤ) = 1) ∧
        ((∃ i, (A.border.cols (Sum.inl i)).val = x) ↔ Yw Y (x : ℤ) = 1) := by
  obtain ⟨Y, hY, hProf, hspan⟩ := receipt_component hD A
  have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hY
  refine ⟨Y, hY, hy, hspan, fun x hx0 hxS => ?_⟩
  have hxs : x < span Y := by rw [hspan]; exact hxS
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

/-- No retained row or column of the proper board sits at the position `p + w`. -/
theorem receipt_no_flag_top {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw) :
    (¬ ∃ i, (A.border.rows (Sum.inl i)).val = η.period.toNat + η.width) ∧
      ¬ ∃ i, (A.border.cols (Sum.inl i)).val = η.period.toNat + η.width := by
  have hsp := A.childSpan
  constructor
  · rintro ⟨i, hi⟩
    have h := SkewCoframeRigidity.Coframe.rowPos_lt_span A.child i
    rw [← A.border.rowCoord i, hi] at h
    omega
  · rintro ⟨i, hi⟩
    have h := SkewCoframeRigidity.Coframe.colPos_lt_span A.child i
    rw [← A.border.colCoord i, hi] at h
    omega

/-- Two receipts whose retained rows and columns agree on `[p, p + w]` have the same terminal block
of the proper inverse. -/
theorem receipt_terminal_block_eq {η : MarkedInner} {D D' : Diagram} {n n' c c' l l' : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hTop' : (cellProfile D').2.xi 0 = ((n' + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    {hw' : c' + ((η.period.toNat + η.width) + 1) ≤ n' + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw)
    (A' : CentralOccupiedGridReceipt η (c := c') (l := l') hTop' hw')
    (hr : ∀ x : Fin (η.width + 1), (∃ i, (A.border.rows (Sum.inl i)).val = η.period.toNat + x.val) ↔
      (∃ i, (A'.border.rows (Sum.inl i)).val = η.period.toNat + x.val))
    (hc : ∀ x : Fin (η.width + 1), (∃ i, (A.border.cols (Sum.inl i)).val = η.period.toNat + x.val) ↔
      (∃ i, (A'.border.cols (Sum.inl i)).val = η.period.toNat + x.val)) :
    A.cell.window.proper.submatrix
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1))
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1)) =
      A'.cell.window.proper.submatrix
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1))
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1)) := by
  have p1 : A.cell.window.proper = _ := A.readout.2.2.2
  have p2 : A'.cell.window.proper = _ := A'.readout.2.2.2
  rw [p1, p2]
  have cutA : HasSquareCutBefore (fun i => (A.border.rows (Sum.inl i)).val)
      (fun i => (A.border.cols (Sum.inl i)).val) η.period.toNat := by
    have e1 : (fun i => (A.border.rows (Sum.inl i)).val) = rowPos A.child :=
      funext fun i => A.border.rowCoord i
    have e2 : (fun i => (A.border.cols (Sum.inl i)).val) = colPos A.child :=
      funext fun i => A.border.colCoord i
    rw [e1, e2]
    exact A.upperCut
  have cutA' : HasSquareCutBefore (fun i => (A'.border.rows (Sum.inl i)).val)
      (fun i => (A'.border.cols (Sum.inl i)).val) η.period.toNat := by
    have e1 : (fun i => (A'.border.rows (Sum.inl i)).val) = rowPos A'.child :=
      funext fun i => A'.border.rowCoord i
    have e2 : (fun i => (A'.border.cols (Sum.inl i)).val) = colPos A'.child :=
      funext fun i => A'.border.colCoord i
    rw [e1, e2]
    exact A'.upperCut
  exact tail_block_eq (w := η.width) (p := η.period.toNat) rfl
    (Function.Embedding.inl.trans A.border.rows) (Function.Embedding.inl.trans A.border.cols)
    A.border.inverse A.border.raw_mul A.border.mul_raw cutA
    (Function.Embedding.inl.trans A'.border.rows) (Function.Embedding.inl.trans A'.border.cols)
    A'.border.inverse A'.border.raw_mul A'.border.mul_raw cutA' hr hc

/-- The terminal proper blocks of two receipts agree when the words of their components agree on the
last `w` positions below the top. -/
theorem receipt_terminal_block_eq_of_words {η : MarkedInner} {D D' : Diagram} {n n' c c' l l' : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hTop' : (cellProfile D').2.xi 0 = ((n' + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    {hw' : c' + ((η.period.toNat + η.width) + 1) ≤ n' + 1}
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') (hp : 0 < η.period.toNat)
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw)
    (A' : CentralOccupiedGridReceipt η (c := c') (l := l') hTop' hw')
    (hwords : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D),
      ∀ Y' ∈ edgeComponents (SkewRibbonPeriod.interior D'),
      span Y = η.period.toNat + η.width → span Y' = η.period.toNat + η.width →
      ∀ x : ℕ, η.period.toNat ≤ x → x < η.period.toNat + η.width →
        Xw Y (x : ℤ) = Xw Y' (x : ℤ) ∧ Yw Y (x : ℤ) = Yw Y' (x : ℤ)) :
    A.cell.window.proper.submatrix
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1))
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1)) =
      A'.cell.window.proper.submatrix
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1))
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1)) := by
  obtain ⟨Y, hY, hYc, hYs, hfl⟩ := receipt_all_flags hD A
  obtain ⟨Y', hY', hYc', hYs', hfl'⟩ := receipt_all_flags hD' A'
  obtain ⟨t1, t2⟩ := receipt_no_flag_top A
  obtain ⟨t1', t2'⟩ := receipt_no_flag_top A'
  refine receipt_terminal_block_eq A A' (fun x => ?_) (fun x => ?_)
  · by_cases hx : x.val < η.width
    · have hlt : η.period.toNat + x.val < η.period.toNat + η.width := by omega
      rw [(hfl _ (by omega) hlt).1, (hfl' _ (by omega) hlt).1,
        (hwords Y hY Y' hY' hYs hYs' _ (by omega) hlt).1]
    · have : x.val = η.width := by have := x.isLt; omega
      rw [this]
      exact ⟨fun h => absurd h t1, fun h => absurd h t1'⟩
  · by_cases hx : x.val < η.width
    · have hlt : η.period.toNat + x.val < η.period.toNat + η.width := by omega
      rw [(hfl _ (by omega) hlt).2, (hfl' _ (by omega) hlt).2,
        (hwords Y hY Y' hY' hYs hYs' _ (by omega) hlt).2]
    · have : x.val = η.width := by have := x.isLt; omega
      rw [this]
      exact ⟨fun h => absurd h t2, fun h => absurd h t2'⟩

end SkewRestorationBash
