/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsPairData
import SkewRestorationBash.Exit.CellsPairDataExit

/-!
# The mate's pair laws from the source's

A read of the mate that has the source's gauge, zero table and one table, and its own initial block,
has the source's gap laws, scalars and omissions; only the two initial laws are new.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The mate's pair laws from the source's: the mate's read takes the source's gauge, zero table and
one table, so the only new mate facts are its two initial laws. -/
theorem mate_pair_laws_of_source {S w : ℕ} {L' R' : H8NativeRead w} {T : PowerSeries CohField}
    {cL cR : CohField} (hS : H8NativePairLaws S L' R' T cL cR)
    (IL IR : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hLi : normalizedInverse (capSeriesGauge w L'.gauge) IL = L'.zeroModel -
      Matrix.vecMulVec (Pi.single 0 1) (((R'.zeroModel *ᵥ Pi.single (Fin.last w) 1) ∘ Fin.rev) ᵥ*
        powerSeriesToeplitz w T))
    (hRi : normalizedInverse (capSeriesGauge w R'.gauge) IR = R'.zeroModel -
      Matrix.vecMulVec (Pi.single 0 1) (((L'.zeroModel *ᵥ Pi.single (Fin.last w) 1) ∘ Fin.rev) ᵥ*
        powerSeriesToeplitz w T)) :
    H8NativePairLaws S { L' with initial := IL } { R' with initial := IR } T cL cR :=
  ⟨hS.left_gap, hS.right_gap, hS.left_scalar_omits, hS.right_scalar_omits, hS.zero_omits,
    hS.gap_omits, hLi, hRi, hS.left_drive_omits, hS.right_drive_omits⟩

/-- The gauge column of a receipt's read is the creation column of its initial block. -/
theorem receipt_gauge_column {η : MarkedInner} {D : Diagram} (hD : IsConnectedSkew D) {nn : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((nn + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw' : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ nn + 1)
    (pP : PlacedPositiveComponent (chartBeta D) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (AP : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hTop hw')
    (N : H8NativeRead η.width)
    (hI : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1);
      AP.cell.window.proper.submatrix f f = N.initial)
    (hDY : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width, (cellPhysicalCoframe D).coeff k = (cellPhysicalCoframe Y).coeff k)
    (g : (PowerSeries CohField)ˣ)
    (hg : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 hTop).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField)) :
    (capSeriesGauge η.width g : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ
      Pi.single 0 1 = creationColumn N.initial (physicalRawMatrix (η.width + 1))
        (Pi.single 0 1) := by
  obtain ⟨Y, hYm, hProf, hspan⟩ := receipt_component hD AP
  have hYc : IsConnectedSkew Y :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hYm
  have hm : (η.period.toNat + η.width - 1) + 1 = η.period.toNat + η.width := by omega
  have hTopY : (cellProfile Y).2.xi 0 = (((η.period.toNat + η.width - 1) + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hYc, hspan, hm]
  have hgY := gauge_matches_component hD hYc hTop hTopY (by omega) (by omega) g hg
    (hDY Y hYm hYc (by omega))
  obtain ⟨Ib, hIb, hcol⟩ := child_head_creation hTop hp hw' pP AP N hI hProf hm hTopY g hgY
  rw [← hIb]
  exact hcol

/-- The pair laws of the mate's reads, which take the source's gauge, zero table and one table and
their own initial blocks, from the source's pair data and the mate's interior components. -/
theorem mate_pair_laws_of_exit {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) {N' O' : H8NativeRead η.width} {T : PowerSeries CohField}
    (DN' : PairBoardDataCorner (η.period.toNat + η.width) η.width N' O' T)
    (tN' : NativeZeroTable η s t N')
    (tO' : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) O')
    {H : Diagram} (hH : IsConnectedSkew H) {n : ℕ}
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (pH : PlacedPositiveComponent (chartBeta H) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pHr : PlacedPositiveComponent (chartBeta (rotate H)) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (AH : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hHT hw)
    (AHr : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hHrT hw)
    (gH : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N'.gauge : PowerSeries CohField))
    (gHr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
      PowerSeries.coeff k (O'.gauge : PowerSeries CohField))
    (hYEH : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.widthZ → Xw Y x = Xw η.E x ∧ Yw Y x = Yw η.E x)
    (hYEHr : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.rotate.widthZ → Xw Y x = Xw η.rotate.E x ∧ Yw Y x = Yw η.rotate.E x)
    (hYDH : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width, (cellPhysicalCoframe H).coeff k = (cellPhysicalCoframe Y).coeff k)
    (hYDHr : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width, (cellPhysicalCoframe (rotate H)).coeff k = (cellPhysicalCoframe Y).coeff k) :
    ∃ IL IR : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField,
      (let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
          strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1);
        AH.cell.window.proper.submatrix f f = IL) ∧
      (let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
          strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1);
        AHr.cell.window.proper.submatrix f f = IR) ∧
      H8NativePairLaws (η.period.toNat + η.width) { N' with initial := IL } { O' with initial := IR }
        T (-DN'.χ⁻¹ - DN'.z) (-DN'.χ⁻¹ - DN'.z) := by
  have hstL := phases_ne_of_mixed hη hph
  have hηr : η.rotate.IsLegalNonempty := hη.rotate
  have hphr : η.rotate.IsPhases (η.widthZ - t) (η.widthZ - s) := hη.isPhases_rotate hph
  have hwr : η.rotate.width = η.width := MarkedInner.width_rotate η
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hrev := zero_flags_rev_of_native hη hstL rfl N' O' tN' tO'
  have hrevR : (∀ i : Fin (η.width + 1), i ∈ N'.zero.rows ↔ i.rev ∈ O'.zero.cols) ∧
      (∀ i : Fin (η.width + 1), i ∈ N'.zero.cols ↔ i.rev ∈ O'.zero.rows) := by
    constructor
    · intro i
      have := (hrev.2 i.rev)
      rw [Fin.rev_rev] at this
      exact this.symm
    · intro i
      have := (hrev.1 i.rev)
      rw [Fin.rev_rev] at this
      exact this.symm
  obtain ⟨IL, hIL⟩ : ∃ IL : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField,
      AH.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)) = IL :=
    ⟨_, rfl⟩
  obtain ⟨IR, hIR⟩ : ∃ IR : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField,
      AHr.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)) = IR :=
    ⟨_, rfl⟩
  refine ⟨IL, IR, hIL, hIR, ?_⟩
  have hTcomm : (↑(O'.gauge * N'.gauge) : PowerSeries CohField) = T := by
    rw [Units.val_mul, mul_comm]; exact DN'.hT
  have hTdir : (↑(N'.gauge * O'.gauge) : PowerSeries CohField) = T := by
    rw [Units.val_mul]; exact DN'.hT
  apply mate_pair_laws_of_source DN'.laws
  · obtain ⟨Tb, hIT, hr, hc⟩ := d1_of_receipt hη hph rfl hHT hp hw pH hH AH
      ({ N' with initial := IL }) O' hIL tN'
      hrev hYEH
    have hg := receipt_gauge_column hH hHT hp hw pH AH
      ({ N' with initial := IL }) hIL hYDH
      N'.gauge gH
    have := pair_left_initial_of_boards
      ({ N' with initial := IL }) O' Tb
      DN'.hH hIT DN'.hturnZ (by rw [hIT]; exact hg) DN'.hhL hr hc
    rw [hTcomm] at this
    exact this
  · obtain ⟨Tb, hIT, hr, hc⟩ := d1_of_receipt hηr hphr hwr hHrT hp hw pHr hHr AHr
      ({ O' with initial := IR }) N' hIR tO'
      hrevR hYEHr
    have hg := receipt_gauge_column hHr hHrT hp hw pHr AHr
      ({ O' with initial := IR }) hIR hYDHr
      O'.gauge gHr
    have := pair_left_initial_of_boards
      ({ O' with initial := IR }) N' Tb
      DN'.hH hIT DN'.hNNR (by rw [hIT]; exact hg) DN'.hhR hr hc
    rw [hTdir] at this
    exact this

end SkewRestorationBash
