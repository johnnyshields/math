/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsReadDispatch
import SkewRestorationBash.Exit.CellsRunWords
import SkewRestorationBash.PureCellSinglyFreeWords
import SkewRestorationBash.Exit.CellsCarriedFrames

/-!
# The singly-free head and seam words of a frame

`ReadNative` and `CellsFrameNative` state the native data of the four reads of a frame as hypotheses
(the interface the setting-level supply is to inhabit): the pair laws in both orientations, the native
tables, the gauge prefixes, the initial-block laws of the start receipts, the reflection of the
terminal block of the ending receipts, and the first grid's vector of each direction.
`singly_free_frame` assembles the three calibrations of the reads at a grid free in the mate
(`source_read_calibration`, `rotate_source_read_calibration`, `occupied_read_calibration`) into the
singly-free head words and the seam words for the mark of the frame.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterField)

noncomputable section

/-- **The native data of one read of the setting** (interface of the dispatch).  The read `X` is
against the native read `A` of the pair `(A, B)` with gap scalars `cA`, `cB`, and `PD` is the pair data
whose reflected initial board is the terminal proper block of an ending child of `X`.

* `gauge`: the gauge prefix of the whole of `X` is that of `A`, and its low coefficients are letters;
* `law`: the initial block of the receipt of a child starting at `g p` in `X` satisfies the native
  initial law of the pair with `A`'s initial block replaced;
* `tail`: the terminal proper block of the receipt of an ending child of `X` is the reflected initial
  board of `PD`;
* `first`: the first grid's vector of the direction (`FirstGridVector`). -/
structure ReadNative (η : MarkedInner) (X : Diagram) (A B : H8NativeRead η.width)
    (cA cB : CohField)
    (PD : PairBoardDataCorner (η.period.toNat + η.width) η.width A B (centralNativeCellProduct η)) :
    Prop where
  gauge : ∀ {n : ℕ} (ht : (cellProfile X).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
    (∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile X).2 ht).coefficients k =
      PowerSeries.coeff k (A.gauge : PowerSeries CohField)) ∧
    (∀ k < η.period.toNat, (wholePhysicalCoframeCap (cellProfile X).2 ht).coefficients k ∈
      letterField η.period.toNat)
  law : ∀ {n g : ℕ} (ht : (cellProfile X).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {hw : g * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (R : CentralOccupiedGridReceipt η (c := g * η.period.toNat) (l := η.width + 1) ht hw),
    H8NativePairLaws (η.period.toNat + η.width)
      (nativeWithInitial A (R.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) B
      (centralNativeCellProduct η) cA cB
  tail : ∀ {n g : ℕ} (ht : (cellProfile X).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {hw : (g - 1) * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (R : CentralOccupiedGridReceipt η (c := (g - 1) * η.period.toNat)
      (l := η.period.toNat) ht hw),
    R.cell.window.proper.submatrix
      (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1))
      (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1)) =
    PD.TbR.physicalInverse
  first : ∀ {n : ℕ} (ht : (cellProfile X).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
    ∃ b₁ : Fin (η.width + 1) → CohField, FirstGridVector η ht A b₁

/-- **The native data of a frame of the setting**: a mark `η` with phases `(s, t)`, its native pair
`(N, O)` with the pair laws in both orientations, the native tables of `η` and of `η.rotate`, and the
data of the four reads `η.compose C`, `H`, `rotate (η.compose C)`, `rotate H`, and the absence of a bad
grid (`noBad`).  This is the interface that the setting-level supply is to inhabit. -/
structure CellsFrameNative (η : MarkedInner) (s t : ℤ) (C H : Diagram) where
  N : H8NativeRead η.width
  O : H8NativeRead η.width
  cN : CohField
  cO : CohField
  cN_ne : cN ≠ 0
  laws : H8NativePairLaws (η.period.toNat + η.width) N O (centralNativeCellProduct η) cN cO
  tableZ : NativeZeroTable η s t N
  tableO : NativeOneTable η s t N
  tableZR : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) O
  tableOR : NativeOneTable η.rotate (η.widthZ - t) (η.widthZ - s) O
  pd : PairBoardDataCorner (η.period.toNat + η.width) η.width N O (centralNativeCellProduct η)
  pdR : PairBoardDataCorner (η.period.toNat + η.width) η.width O N (centralNativeCellProduct η)
  readF : ReadNative η (η.compose C) N O cN cO pd
  readH : ReadNative η H N O cN cO pd
  readFr : ReadNative η (rotate (η.compose C)) O N cO cN pdR
  readHr : ReadNative η (rotate H) O N cO cN pdR
  /-- No bad grid: at a grid free in the four reads, the mate's head window is the frame source's.
  This is the conclusion of the run theorem for the maximal runs of bad grids. -/
  noBad : ∀ {n g : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)), 1 ≤ g → g < span C →
    FreeAt (η.compose C) η.period.toNat η.width g →
    FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
    FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
    headWin hHT η.period.toNat η.width g = headWin hFT η.period.toNat η.width g


/-- The closed words of `H` at the head of the grid `g` are the rows and columns of the zero table or
of the one table of a native read. -/
def HeadFlagsAt (H : Diagram) {w : ℕ} (L : H8NativeRead w) (g p : ℕ) : Prop :=
  (∀ i : Fin (w + 1), (i ∈ L.zero.rows ↔ Xw H ((g * p + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ L.zero.cols ↔ Yw H ((g * p + 0 + i.val : ℕ) : ℤ) = 1)) ∨
    (∀ i : Fin (w + 1), (i ∈ L.one.rows ↔ Xw H ((g * p + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ L.one.cols ↔ Yw H ((g * p + 0 + i.val : ℕ) : ℤ) = 1))

set_option maxHeartbeats 1600000 in
/-- **The singly-free head flags of a frame.**  The mate `H` is free at the grid `g`
(no placed child at `(g - 1) p` or `g p`) and a child of its half-turn starts at `g p` or started at
`(g - 1) p`.  With the native data of the frame, the closed words of `H` at the head of `g` are the
rows and columns of one of the two native tables of `η`, hence the words of `η.E` off the holes, and
the seam word at `g p` is the one of `η.E`. -/
theorem singly_free_frame_flags {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameNative η s t C H)
    {n g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfit : g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (h1 : ¬ PlacedPositiveComponent (chartBeta H) ((g - 1) * η.period.toNat)
      ((g - 1) * η.period.toNat + (η.period.toNat + η.width)))
    (h2 : ¬ PlacedPositiveComponent (chartBeta H) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width)))
    (hopp : PlacedPositiveComponent (chartBeta (rotate H)) (g * η.period.toNat)
        (g * η.period.toNat + (η.period.toNat + η.width)) ∨
      PlacedPositiveComponent (chartBeta (rotate H)) ((g - 1) * η.period.toNat)
        ((g - 1) * η.period.toNat + (η.period.toNat + η.width))) :
    g * η.period.toNat + η.width ≤ span H ∧ HeadFlagsAt H D.N g η.period.toNat := by
  classical
  have hF := hη.1.isConnectedSkew_compose hC
  have hFr := isConnectedSkew_rotate hF
  have hHr := isConnectedSkew_rotate hH
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  have hwp : η.width < η.period.toNat := by
    have h : (η.width : ℤ) < η.period := hη.1.2.2.1.2
    have := Int.toNat_of_nonneg hη.1.period_pos.le
    omega
  have hfH : FreeAt H η.period.toNat η.width g :=
    freeAt_of_no_start hη.1 hq hC hC₂ hdis hne hH hwhole hg1 hgC (Or.inr (Or.inr (Or.inl rfl))) h1 h2
  have hFSpan : span (η.compose C) = span C * η.period.toNat + η.width := by
    have hpc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.1.period_pos.le
    have h := MarkedInner.span_compose hC hη.1
    rw [← hpc] at h
    exact_mod_cast h
  have hqF : g * η.period.toNat < span (η.compose C) := by
    have : g * η.period.toNat < span C * η.period.toNat := Nat.mul_lt_mul_of_pos_right hgC hp0
    rw [hFSpan]; omega
  have hcount := original_pure_cell_mirror_count hη.1 hC hC₂ hdis hF hH rfl hwhole hqF
  have hwR : cellSchur (rotate H) = cellSchur (η.compose C) := by
    rw [cellSchur_rotate, hwhole]
  -- the three calibrations
  obtain ⟨b₁F, hvF⟩ := D.readF.first hFT
  obtain ⟨b₁Fr, hvFr⟩ := D.readFr.first hFrT
  obtain ⟨b₁Hr, hvHr⟩ := D.readHr.first hHrT
  have hModelF := source_read_calibration hη hph hq hC hC₂ hdis hne rfl hF hg1 hgC hFT hfit D.N D.O
    D.cN D.cO D.cN D.laws.left_scalar_omits D.laws.left_gap D.tableZ D.tableO
    (fun A => D.readF.law hFT A) D.pd (fun A => D.readF.tail hFT A) b₁F hvF
    (D.readF.gauge hFT).1 (D.readF.gauge hFT).2 (by
      by_cases hs : PlacedPositiveComponent (chartBeta (η.compose C)) (g * η.period.toNat)
          (g * η.period.toNat + (η.period.toNat + η.width))
      · exact Or.inr (Or.inl hs)
      by_cases he : PlacedPositiveComponent (chartBeta (η.compose C)) ((g - 1) * η.period.toNat)
          ((g - 1) * η.period.toNat + (η.period.toNat + η.width))
      · exact Or.inr (Or.inr ⟨he, hs⟩)
      · exact Or.inl (freeAt_of_no_start hη.1 hq hC hC₂ hdis hne hH hwhole hg1 hgC
          (Or.inl rfl) he hs))
  have hModelFr := rotate_source_read_calibration hη hph hq hC hC₂ hdis hne hFr hg1 hgC hFrT hfit
    D.N D.O D.cN D.cO D.laws D.tableZR D.tableOR (fun A => D.readFr.law hFrT A) D.pdR
    (fun A => D.readFr.tail hFrT A) b₁Fr hvFr (D.readFr.gauge hFrT).1 (D.readFr.gauge hFrT).2
  have hModelOpp := occupied_read_calibration hη.1 hq hC hC₂ hdis hne hHr hwR hg1 hHrT D.O D.N D.cO
    D.cN (fun A => D.readHr.law hHrT A) D.pdR (fun A => D.readHr.tail hHrT A) b₁Hr hvHr
    (D.readHr.gauge hHrT).1 (D.readHr.gauge hHrT).2 (by
      by_cases hs : PlacedPositiveComponent (chartBeta (rotate H)) (g * η.period.toNat)
          (g * η.period.toNat + (η.period.toNat + η.width))
      · exact Or.inl hs
      · exact Or.inr ⟨hopp.resolve_left hs, hs⟩)
  obtain ⟨hfit', hOpp⟩ := hModelOpp
  rw [h8CommonStart_swap'] at hOpp
  have hfl := single_free_head_words_of_laws (F := η.compose C) (H := H) (n := n) (g := g)
    (p := η.period.toNat) (w := η.width) hF hH hwhole hg1 hp0 hwp hfit hFT hFrT hHT hHrT hfH
    hcount D.N D.O (centralNativeCellProduct η) D.cN D.cO D.cN_ne D.laws
    (D.readH.gauge hHT).1 (D.readH.gauge hHT).2 hOpp hModelF hModelFr
  have hHS := SkewRibbonPeriod.span_eq_xi_zero hH
  have hspan : g * η.period.toNat + η.width ≤ span H := by
    have : (span H : ℤ) = ((n + 1 : ℕ) : ℤ) := by rw [hHS, hHT]
    have h2' : span H = n + 1 := by exact_mod_cast this
    omega
  exact ⟨hspan, hfl⟩

/-- **The singly-free head words and seam words of a frame**, for the mark of the frame. -/
theorem singly_free_frame {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameNative η s t C H)
    {n g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfit : g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (h1 : ¬ PlacedPositiveComponent (chartBeta H) ((g - 1) * η.period.toNat)
      ((g - 1) * η.period.toNat + (η.period.toNat + η.width)))
    (h2 : ¬ PlacedPositiveComponent (chartBeta H) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width)))
    (hopp : PlacedPositiveComponent (chartBeta (rotate H)) (g * η.period.toNat)
        (g * η.period.toNat + (η.period.toNat + η.width)) ∨
      PlacedPositiveComponent (chartBeta (rotate H)) ((g - 1) * η.period.toNat)
        ((g - 1) * η.period.toNat + (η.period.toNat + η.width))) :
    CellsHeadWordsAt H η s t g ∧
      ((0 ∉ holesB η.case s t → Xw H ((g : ℤ) * η.period) = Xw η.E η.period) ∧
       (0 ∉ holesA η.case s t → Yw H ((g : ℤ) * η.period) = Yw η.E η.period)) := by
  obtain ⟨hspan, hfl⟩ := singly_free_frame_flags hη hph hq hC hC₂ hdis hne hH hwhole D hg1 hgC hFT
    hFrT hHT hHrT hfit h1 h2 hopp
  exact ⟨cellsHeadWordsAt_of_tables_w hH hη hph hq rfl D.tableZ D.tableO hspan hfl,
    cellsSeamWordsAt_of_tables hH hη hph hq rfl D.tableZ D.tableO hspan hfl⟩

end
end SkewRestorationBash
