/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsHeadFlags
import SkewRestorationBash.Exit.CellsWholeCapBoard

/-!
# The creation column of the child's head board

The head board `Ib` of a receipt's child is the head board of the whole proper board of the
component, so a gauge agreeing with the creation coefficients of that component on `[0, w]` has its
gauge column equal to the creation column of `Ib`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

theorem whole_proper_row_val {D : Diagram} {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (i) :
    (wholeProperRows (cellProfile D).2 hN i).val = rowPos (chartBeta D) i := by
  let P := (cellProfile D).2
  let E := profileBetaDiagram P
  have hr := SkewCoframeRigidity.Coframe.rowPos_cast E i
  change (rowPos E i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  rw [P.zeta_last, sub_zero] at hr
  exact Int.ofNat_inj.mp ((whole_proper_row_int P hN i).trans hr.symm)

theorem whole_proper_col_val {D : Diagram} {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (i) :
    (wholeProperCols (cellProfile D).2 hN i).val = colPos (chartBeta D) i := by
  let P := (cellProfile D).2
  let E := profileBetaDiagram P
  have hc := SkewCoframeRigidity.Coframe.colPos_cast E i
  change (colPos E i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hc
  exact Int.ofNat_inj.mp ((whole_proper_col_int P hN i).trans hc.symm)

theorem child_head_creation {η : MarkedInner} {D : Diagram} {n : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hPlaced : PlacedPositiveComponent (chartBeta D) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (A : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hTop hw)
    (N : H8NativeRead η.width)
    (hInit : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      A.cell.window.proper.submatrix f f = N.initial)
    {Y : Diagram}
    (hProf : cellProfile Y = ⟨A.rank, connectedBetaProfile A.child A.normalized A.connected⟩)
    {m : ℕ} (hm : m + 1 = η.period.toNat + η.width)
    (hY : (cellProfile Y).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (g : (PowerSeries CohField)ˣ)
    (hg : ∀ k ≤ η.width, PowerSeries.coeff k (g : PowerSeries CohField) =
      wholeCreationCoefficients (cellProfile Y).2 hY k) :
    ∃ Ib : OrdinaryGapBoard (physicalRawMatrix (η.width + 1)),
      Ib.physicalInverse = N.initial ∧
      (capSeriesGauge η.width g : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ
        Pi.single 0 1 = creationColumn Ib.physicalInverse (physicalRawMatrix (η.width + 1))
          (Pi.single 0 1) := by
  obtain ⟨B, hBr, hBc⟩ := firstH8Start_of_receipt_flags hTop hp hw hPlaced A N hInit
  obtain ⟨Ib, hIb, hr, hc⟩ := firstStart_initial_board B
  have hrows : Set.range (rowPos (chartBeta Y)) = Set.range (rowPos A.child) := by
    unfold chartBeta
    rw [hProf, placed_profile_beta_eq]
  have hcols : Set.range (colPos (chartBeta Y)) = Set.range (colPos A.child) := by
    unfold chartBeta
    rw [hProf, placed_profile_beta_eq]
  have hrowsY : ∀ x : ℕ, (∃ iw, ((wholeProperRows (cellProfile Y).2 hY) iw).val = x) ↔
      ∃ i, (A.border.rows (Sum.inl i)).val = x := by
    intro x
    have hv (iw) : ((wholeProperRows (cellProfile Y).2 hY) iw).val = rowPos (chartBeta Y) iw :=
      whole_proper_row_val hY iw
    constructor
    · rintro ⟨iw, hiw⟩
      have : x ∈ Set.range (rowPos A.child) := by rw [← hrows]; exact ⟨iw, by rw [← hiw, hv]⟩
      obtain ⟨i, hi⟩ := this
      exact ⟨i, by rw [A.border.rowCoord, hi]⟩
    · rintro ⟨i, hi⟩
      have : x ∈ Set.range (rowPos (chartBeta Y)) := by
        rw [hrows]; exact ⟨i, by rw [← hi, A.border.rowCoord]⟩
      obtain ⟨iw, hiw⟩ := this
      exact ⟨iw, by rw [hv, hiw]⟩
  have hcolsY : ∀ x : ℕ, (∃ iw, ((wholeProperCols (cellProfile Y).2 hY) iw).val = x) ↔
      ∃ i, (A.border.cols (Sum.inl i)).val = x := by
    intro x
    have hv (iw) : ((wholeProperCols (cellProfile Y).2 hY) iw).val = colPos (chartBeta Y) iw :=
      whole_proper_col_val hY iw
    constructor
    · rintro ⟨iw, hiw⟩
      have : x ∈ Set.range (colPos A.child) := by rw [← hcols]; exact ⟨iw, by rw [← hiw, hv]⟩
      obtain ⟨i, hi⟩ := this
      exact ⟨i, by rw [A.border.colCoord, hi]⟩
    · rintro ⟨i, hi⟩
      have : x ∈ Set.range (colPos (chartBeta Y)) := by
        rw [hcols]; exact ⟨i, by rw [← hi, A.border.colCoord]⟩
      obtain ⟨iw, hiw⟩ := this
      exact ⟨iw, by rw [hv, hiw]⟩
  have hwn : η.width + 1 ≤ m + 1 := by omega
  have h0 : (0 : Fin (η.width + 1)) ∉ Ib.cols := by
    intro h
    obtain ⟨j, hj⟩ := (hc 0).mp h
    have := (hBc 0).mp ⟨j, hj⟩
    obtain ⟨i, hi⟩ := this
    rw [A.border.colCoord] at hi
    exact absurd hi (Nat.pos_iff_ne_zero.mp (SkewCoframeRigidity.Coframe.colPos_pos _ i))
  refine ⟨Ib, hIb, ?_⟩
  exact whole_cap_gauge_creation Y hY hwn Ib
    (fun x hx => (hrowsY x.val).mpr ((hBr x.val).mp ((hr x).mp hx)))
    (fun x _ hx => (hc x).mpr ((hBc x.val).mpr ((hcolsY x.val).mp hx))) h0 g hg

end SkewRestorationBash
