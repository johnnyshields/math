/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedShapeBalanced
import SkewRestorationBash.Exit.MixedCapReaderStart
import SkewRestorationBash.Exit.MixedPrivateExcludedCovered

/-!
# Caps that end in a unit, and the unit cut of the zero board at \(t=0\)

At phases \(t=0<s<w\) the zero board of a case-(c) source carries the unit at \(0\) (a row and a
column), so the turned first cap, whose terminal row is the column \(0\) and whose terminal column
is the row \(0\), has a row and a column at \(w\): its last square component is a unit and it has
no `ReaderStart` (`UnitEnd`).  Its normalized inverse then has last column zero below \(w\)
(`unit_end_column`), the place of the vanishing below the start \(c_t\) of a reader, and the
interior zero board is cut after the unit at \(0\) (`mixed_c_unit_cut`), the place of the turned
cut \(L=w+1-c_t\).  Both read as the covered chain does at the formal value \(c_t=w\).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

local notation "inc" => positiveRawEmbedding

/-- A cap has a unit as its last square component: a row and a column at \(w\). -/
structure UnitEnd {D : Diagram} {w : ℕ} (A : OneTailActualCap D w) : Prop where
  row : Fin.last w ∈ A.rows
  col : Fin.last w ∈ A.cols

/-- A column at \(w\) of the diagram is a column of its cap. -/
theorem OneTailActualCap.ofCut_last_mem_cols {D : Diagram} {w : ℕ}
    (hc : HasPhysicalSquareCutBefore D (w + 1))
    (hcol : ∃ j : Fin (cellProfile D).1, (cellProfile D).2.zeta j.castSucc = w) :
    Fin.last w ∈ (OneTailActualCap.ofCut D w hc).cols := by
  have hz : (cellProfile D).2.zeta (Fin.last _) = 0 := (cellProfile D).2.zeta_last
  obtain ⟨j, hj⟩ := hcol
  have hpos : colPos (profileBetaDiagram (cellProfile D).2) j = w := by
    change ((cellProfile D).2.zeta j.castSucc - (cellProfile D).2.zeta (Fin.last _)).toNat = w
    rw [hz, hj]; simp
  have hlt : rowPos (profileBetaDiagram (cellProfile D).2) j < w + 1 := (hc j).mpr (by omega)
  let e := (OneTailActualCap.ofCut D w hc).colEquiv ⟨j, hlt⟩
  have he : e.val.val = w := ((OneTailActualCap.ofCut D w hc).col_position ⟨j, hlt⟩).trans hpos
  have : e.val = Fin.last w := Fin.ext he
  change Fin.last w ∈ (OneTailActualCap.ofCut D w hc).cols
  exact this ▸ e.property


namespace LastComponent

/-- A row and a column at the top position \(w\) balance on \([w,\infty)\). -/
theorem bal_unit {S T : Finset ℕ} {w : ℕ} (hw : w ∈ S) (hwT : w ∈ T) (hS : ∀ x ∈ S, x ≤ w)
    (hT : ∀ x ∈ T, x ≤ w) : bal S T w = 0 := by
  unfold bal
  have h1 : S.filter (fun x => w ≤ x) = {w} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hk⟩; have := hS x hx; omega
    · rintro rfl; exact ⟨hw, le_rfl⟩
  have h2 : T.filter (fun x => w ≤ x) = {w} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hk⟩; have := hT x hx; omega
    · rintro rfl; exact ⟨hwT, le_rfl⟩
  rw [h1, h2]; simp

end LastComponent

namespace BlockCorner

variable {D : Diagram} {w : ℕ}

local notation "Kphys" => PhysicalCoframeField

theorem UnitEnd.bal_zero' {A : OneTailActualCap D w} (hu : UnitEnd A) :
    LastComponent.bal (A.rows.map Fin.valEmbedding) (A.cols.map Fin.valEmbedding) w = 0 := by
  refine LastComponent.bal_unit (w := w) ?_ ?_ ?_ ?_
  · exact Finset.mem_map.mpr ⟨Fin.last w, hu.row, rfl⟩
  · exact Finset.mem_map.mpr ⟨Fin.last w, hu.col, rfl⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact Nat.lt_succ_iff.mp y.isLt
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact Nat.lt_succ_iff.mp y.isLt

/-- **A cap ending in a unit has no output below \(w\) at the input \(w\).** -/
theorem unit_end_inverse_zero (A : OneTailActualCap D w) (hw : 0 < w) (hu : UnitEnd A) :
    ∀ (a : ↥A.cols) (r : ↥A.rows), a.val.val < w → w ≤ r.val.val → A.lowerInverse a r = 0 := by
  classical
  let N := (markedCapLowerMatrix D w)⁻¹
  have hU := (Matrix.isUnit_iff_isUnit_det _).mp (retained_lower_matrix_isUnit D w)
  have h1 : capMat w (rowZ D w) (colZ D w) * N = 1 := by
    rw [capMat_eq]; exact Matrix.mul_nonsing_inv _ hU
  have h2 : N * capMat w (rowZ D w) (colZ D w) = 1 := by
    rw [capMat_eq]; exact Matrix.nonsing_inv_mul _ hU
  have hb0 := UnitEnd.bal_zero' hu
  have hsq : ((Finset.univ.image (rowZ D w)).filter (fun x : ℤ => (w : ℤ) ≤ x)).card =
      ((Finset.univ.image (colZ D w)).filter (fun x : ℤ => (w : ℤ) ≤ x)).card := by
    rw [image_rowZ A, image_colZ A, card_filter_map_cast, card_filter_map_cast]
    unfold LastComponent.bal at hb0
    omega
  intro a r har hcr
  have key := BlockInverse.inverse_zero_block (capMat w (rowZ D w) (colZ D w)) N h1 h2
    (fun i => rowZ D w i < w) (fun j => colZ D w j < w)
    (zero_block hw _ _ _) (lower_card_eq rowZ_injective colZ_injective hsq)
    (A.colEquiv.symm a) (A.rowEquiv.symm r)
    (by rw [colZ_eq A, A.colEquiv.apply_symm_apply]; exact_mod_cast har)
    (by rw [rowZ_eq A, A.rowEquiv.apply_symm_apply]; simp only [not_lt]; exact_mod_cast hcr)
  exact key

/-- **The last column of the normalized inverse of a cap ending in a unit** vanishes below \(w\). -/
theorem unit_end_column (A : OneTailActualCap D w) (hw : 0 < w) (hu : UnitEnd A) :
    ∀ a : Fin (w + 1), a.val < w →
      liveCapNormalized A.physicalBoard.inverse A.no_zero a (Fin.last w) = 0 := by
  classical
  have hzero := unit_end_inverse_zero A hw hu
  have hrow := hu.row
  have hP : ∀ b : Fin (w + 1), b.val < w →
      embeddedNegativeInverse (capFlag A.physicalBoard.rows) (capFlag A.physicalBoard.cols)
        A.physicalBoard.inverse b (Fin.last w) = 0 := by
    intro b hb
    by_cases hbc : b ∈ A.cols
    · have e1 : embeddedNegativeInverse (capFlag A.physicalBoard.rows)
          (capFlag A.physicalBoard.cols) A.physicalBoard.inverse b (Fin.last w) =
          -(A.physicalBoard.inverse ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩) :=
        embeddedNegativeInverse_apply_flags (capFlag A.physicalBoard.rows)
          (capFlag A.physicalBoard.cols) A.physicalBoard.inverse ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩
      have e2 : A.physicalBoard.inverse ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩ = 0 := by
        change algebraMap (markedCapLowerField w) Kphys
          (A.lowerInverse ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩) = 0
        rw [hzero ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩ hb (by simp), map_zero]
      rw [e1, e2, neg_zero]
    · exact embeddedNegativeInverse_apply_of_notMem_cols _ _ _
        (fun ⟨x, hx⟩ => hbc (hx ▸ x.property)) _
  intro i hi
  unfold liveCapNormalized physicalCapGauge
  rw [normalizedInverse_toeplitzGaugeUnit_last _ _ i (fun b hb => hP b (by
    have : b.val < i.val := hb
    omega))]
  exact hP i hi

end BlockCorner


/-- A column at \(w\) of the words of a connected diagram is a column flag. -/
theorem exists_col_of_Yw {D : Diagram} (hD : IsConnectedSkew D) {w : ℕ} (hw : 0 < w)
    (hwD : w < span D) (hY : Yw D (w : ℤ) = 1) :
    ∃ j : Fin (cellProfile D).1, (cellProfile D).2.zeta j.castSucc = w := by
  have hm : (w : ℤ) ∈ betaY D :=
    (SkewRibbonPeriod.mem_betaY_iff_Yw hD (w : ℤ)).mpr
      ⟨by exact_mod_cast hw.le, by exact_mod_cast hwD, hY⟩
  change (w : ℤ) ∈ Finset.univ.image (cellProfile D).2.zeta at hm
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
  have hk0 : k ≠ Fin.last _ := by
    intro h
    subst h
    have : (cellProfile D).2.zeta (Fin.last _) = 0 := (cellProfile D).2.zeta_last
    omega
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk0
  exact ⟨j, hk⟩

/-- A row at \(w\) of the words of a connected diagram is a row flag. -/
theorem exists_row_of_Xw {D : Diagram} (hD : IsConnectedSkew D) {w : ℕ} (hw : 0 < w)
    (hwD : w < span D) (hX : Xw D (w : ℤ) = 1) :
    ∃ i : Fin (cellProfile D).1, (cellProfile D).2.xi i.succ = w := by
  let P := (cellProfile D).2
  have hm : (w : ℤ) ∈ betaX D :=
    (SkewRibbonPeriod.mem_betaX_iff_Xw hD (w : ℤ)).mpr
      ⟨by exact_mod_cast hw, by exact_mod_cast hwD.le, hX⟩
  change (w : ℤ) ∈ Finset.univ.image P.xi at hm
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
  have hk0 : k ≠ 0 := by
    intro h
    subst h
    have : P.xi 0 = (span D : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hD).symm
    omega
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk0
  exact ⟨i, hk⟩

/-- **The turned first cap of a mixed (c) source with \(t=0\) ends in a unit.**  Its terminal row
\(w\) is the column \(0\) of the mark and its terminal column is the row \(0\), which is present
exactly when \(t=0\); the cap has no `ReaderStart`. -/
theorem mixed_t0a_turned_unit_end {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (ht : t = 0) (hF : IsConnectedSkew F)
    (hSpan : span F = span χ.D * χ.ω.period.toNat + χ.ω.width) (hM : 0 < span χ.D)
    (hcut : HasPhysicalSquareCutBefore (rotate F) (χ.ω.width + 1)) :
    UnitEnd (OneTailActualCap.ofCut (rotate F) χ.ω.width hcut) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hw : 0 < χ.ω.width := hω.1.width_pos_of_nonempty hW
  have hT := mixed_c_source_turned_words hF hSpan (j := 0) (Nat.zero_le _) (k := χ.ω.width) le_rfl
  have hP := mixed_c_source_pin_words hχ hW hc hph (j := span χ.D) le_rfl (k := 0) (Nat.zero_le _)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.sub_self, Nat.add_zero] at hT hP
  have hs0 : ¬ ((0 : ℕ) : ℤ) = s := by have := hph.1; omega
  have ht0' : ((0 : ℕ) : ℤ) = t := by omega
  rw [ite_eq_right hs0, ite_eq_left ht0'] at hP
  have hYD : Yw χ.D (span χ.D : ℤ) = 0 := Yw_span (by exact_mod_cast hM)
  have hX : Xw (rotate F) (χ.ω.width : ℤ) = 1 := by
    rw [hT.1, hP.2]
    have : Yw χ.ω.W ((0 : ℕ) : ℤ) = 1 := Yw_zero _
    exact this
  have hY : Yw (rotate F) (χ.ω.width : ℤ) = 1 := by
    rw [hT.2, hP.1, hYD]
    norm_num
  have hwF : χ.ω.width < span (rotate F) := by
    rw [span_rotate, hSpan]
    have hp2 : 2 ≤ χ.ω.period.toNat := hχ.1.two_le_period
    have hwp := hω.width_lt_period
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
    have : χ.ω.width < χ.ω.period.toNat := by
      have h' : (χ.ω.width : ℤ) < χ.ω.period := hwp
      omega
    nlinarith
  have hFr := isConnectedSkew_rotate hF
  exact ⟨(OneTailActualCap.ofCut (rotate F) χ.ω.width hcut).last_mem_rows
      (exists_row_of_Xw hFr hw hwF hX),
    OneTailActualCap.ofCut_last_mem_cols hcut (exists_col_of_Yw hFr hw hwF hY)⟩


/-- **The unit at 0 of the interior zero board is a cut.**  At \(t=0\) the interior window words at
pin one have equal prefix counts before 1 (one row and one column at 0): the form of the turned
cut \(L=w+1-c_t\) at the formal value \(c_t=w\). -/
theorem mixed_c_unit_cut {χ : Chart} {F : Diagram} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM : 2 ≤ span χ.D) {ct : Fin (χ.ω.width + 1)} (hct : ct.val = χ.ω.width) :
    (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - ct.val ∧
          Xw F ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - ct.val ∧
          Yw F ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card := by
  classical
  have hp1 := mixed_c_source_pin_flags hχ hW hc hI hph (j := 1) (by omega) (by omega)
    (hAE 1 (by omega) (by omega)) (k := 0) (Nat.zero_le _)
  have hs0 : ((0 : ℕ) : ℤ) ≠ s := by have := hph.1; omega
  have hX : Xw F ((1 * χ.ω.period.toNat + 0 : ℕ) : ℤ) = 1 :=
    hp1.1.mpr ⟨hs0, Or.inl (by omega)⟩
  have hY : Yw F ((1 * χ.ω.period.toNat + 0 : ℕ) : ℤ) = 1 := hp1.2.mpr (Yw_zero _)
  congr 1
  apply Finset.filter_congr
  intro x _
  have hx : x.val < χ.ω.width + 1 - ct.val ↔ x.val = 0 := by omega
  constructor
  · rintro ⟨h1, -⟩
    have : x.val = 0 := hx.mp h1
    exact ⟨h1, by rw [this]; exact hY⟩
  · rintro ⟨h1, -⟩
    have : x.val = 0 := hx.mp h1
    exact ⟨h1, by rw [this]; exact hX⟩

end SkewRestorationBash
