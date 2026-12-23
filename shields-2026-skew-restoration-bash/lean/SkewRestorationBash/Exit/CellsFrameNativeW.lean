/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsSinglyFreeCore
import SkewRestorationBash.Exit.CellsDoubleFreeCore2

/-!
# The two-part absence of bad grids

At a grid free in the four reads the run argument proves window equality when the source bits are zero.
When they are one the mate pair has only the source's unordered bit inventory, so the mate's head
window can differ from the source's; what the exit consumes is only that the head's flags are those of a
native table.  `CellsFrameNativeW` is `CellsFrameNative` with `noBad` replaced by these two statements
(`noBadZero`, `noBadOne`); `double_free_core2_flags_W` shows the double-free head flags need nothing
more, and `head_flags_of_window_eq` is the window-equality step.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

set_option maxHeartbeats 1600000 in
/-- **The flags of a free mate head whose window is the source's.**  If the mate and the source are
free at the grid `g` and their head windows agree, the closed words of the mate at the grid are those of
the source, which are the rows and columns of one of the two native tables. -/
theorem head_flags_of_window_eq {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    (D : CellsFrameNativeCore2 η s t C H) {n g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfit : g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hfF : FreeAt (η.compose C) η.period.toNat η.width g)
    (hfH : FreeAt H η.period.toNat η.width g)
    (hwin : headWin hHT η.period.toNat η.width g = headWin hFT η.period.toNat η.width g) :
    g * η.period.toNat + η.width ≤ span H ∧ HeadFlagsAt H D.N g η.period.toNat := by
  classical
  have hF := hη.1.isConnectedSkew_compose hC
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  have hup : ∀ x y : Fin (η.width + 1), x.val ≤ y.val →
      (headWin hHT η.period.toNat η.width g - headWin hFT η.period.toNat η.width g) x y = 0 := by
    intro x y _
    rw [hwin]; simp
  obtain ⟨-, hwords⟩ := node_words_eq_of_upper hF hH hFT hHT hp0 hg1 hfit hfH hfF D.N.gauge
    (D.readH.gauge hHT).1 (D.readF.gauge hFT).1 hup
  have hbit := source_bit_of_free hη hph hq hC hg1 hgC hF hfF
  obtain ⟨bit, hb⟩ := h8_native_words_at_of_compiler hη hph hq hC hgC.le hbit D.N (fun bit => by
    cases bit
    · exact D.tableZ
    · exact D.tableO)
  have hHS := SkewRibbonPeriod.span_eq_xi_zero hH
  have hspan : g * η.period.toNat + η.width ≤ span H := by
    have : (span H : ℤ) = ((n + 1 : ℕ) : ℤ) := by rw [hHS, hHT]
    have h2' : span H = n + 1 := by exact_mod_cast this
    omega
  refine ⟨hspan, ?_⟩
  cases bit
  · exact Or.inl (fun i => ⟨by rw [(hwords i).1]; exact (hb i).1,
      by rw [(hwords i).2]; exact (hb i).2⟩)
  · exact Or.inr (fun i => ⟨by rw [(hwords i).1]; exact (hb i).1,
      by rw [(hwords i).2]; exact (hb i).2⟩)

/-- **No bad grid, in two parts.**  At a grid free in the four reads, (zero) when the source bits are
zero the mate's head window is the source's, and (one) when they are one the mate's head carries the
flags of a native table.  Window equality can fail at a one grid: the mate pair has only the unordered
bit inventory of the source there. -/
structure CellsFrameNativeW (η : MarkedInner) (s t : ℤ) (C H : Diagram) where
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
  noBadZero : ∀ {n g : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)), 1 ≤ g → g < span C →
    FreeAt (η.compose C) η.period.toNat η.width g →
    FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
    FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
    Xw C (g : ℤ) = 0 →
    headWin hHT η.period.toNat η.width g = headWin hFT η.period.toNat η.width g
  noBadOne : ∀ {n g : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)), 1 ≤ g → g < span C →
    FreeAt (η.compose C) η.period.toNat η.width g →
    FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
    FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
    Xw C (g : ℤ) = 1 → HeadFlagsAt H N g η.period.toNat

/-- The core of a frame with the two-part absence of bad grids. -/
def CellsFrameNativeW.toCore {η : MarkedInner} {s t : ℤ} {C H : Diagram}
    (D : CellsFrameNativeW η s t C H) : CellsFrameNativeCore η s t C H :=
  { N := D.N, O := D.O, cN := D.cN, cO := D.cO, cN_ne := D.cN_ne, laws := D.laws,
    tableZ := D.tableZ, tableO := D.tableO, tableZR := D.tableZR, tableOR := D.tableOR,
    pd := D.pd, pdR := D.pdR, readF := D.readF, readH := ⟨D.readH.gauge⟩,
    readFr := D.readFr, readHr := D.readHr }

set_option maxHeartbeats 1600000 in
/-- **The double-free head flags with the two-part absence of bad grids.**  A grid free in the mate and
in its half-turn is free in the source reads.  At a zero grid the mate's window is the source's
(`head_flags_of_window_eq`); at a one grid the flags are the hypothesis. -/
theorem double_free_core2_flags_W {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameNativeCore2 η s t C H)
    {n g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfit : g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (h1 : ¬ PlacedPositiveComponent (chartBeta H) ((g - 1) * η.period.toNat)
      ((g - 1) * η.period.toNat + (η.period.toNat + η.width)))
    (h2 : ¬ PlacedPositiveComponent (chartBeta H) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width)))
    (h3 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) ((g - 1) * η.period.toNat)
      ((g - 1) * η.period.toNat + (η.period.toNat + η.width)))
    (h4 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width)))
    (hZero : FreeAt (η.compose C) η.period.toNat η.width g →
      FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
      FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
      Xw C (g : ℤ) = 0 →
      headWin hHT η.period.toNat η.width g = headWin hFT η.period.toNat η.width g)
    (hOne : FreeAt (η.compose C) η.period.toNat η.width g →
      FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
      FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
      Xw C (g : ℤ) = 1 → HeadFlagsAt H D.N g η.period.toNat) :
    g * η.period.toNat + η.width ≤ span H ∧ HeadFlagsAt H D.N g η.period.toNat := by
  classical
  obtain ⟨hfF, hfFr⟩ := four_free_of_double_free hη.1 hq hC hC₂ hdis hne hH hwhole hg1 hgC h1 h2 h3 h4
  have hfH : FreeAt H η.period.toNat η.width g :=
    freeAt_of_no_start hη.1 hq hC hC₂ hdis hne hH hwhole hg1 hgC (Or.inr (Or.inr (Or.inl rfl))) h1 h2
  have hfHr : FreeAt (rotate H) η.period.toNat η.width g :=
    freeAt_of_no_start hη.1 hq hC hC₂ hdis hne hH hwhole hg1 hgC (Or.inr (Or.inr (Or.inr rfl))) h3 h4
  have hF := hη.1.isConnectedSkew_compose hC
  have hbit := Xw_bit hC (k := (g : ℤ)) (by positivity) (by exact_mod_cast hgC.le)
  rcases hbit with h0 | h1'
  · exact head_flags_of_window_eq hη hph hq hC hH hwhole D hg1 hgC hFT hHT hfit hfF hfH
      (hZero hfF hfFr hfH hfHr h0)
  · have hHS := SkewRibbonPeriod.span_eq_xi_zero hH
    have hspan : g * η.period.toNat + η.width ≤ span H := by
      have : (span H : ℤ) = ((n + 1 : ℕ) : ℤ) := by rw [hHS, hHT]
      have h2' : span H = n + 1 := by exact_mod_cast this
      omega
    exact ⟨hspan, hOne hfF hfFr hfH hfHr h1'⟩

end
end SkewRestorationBash
