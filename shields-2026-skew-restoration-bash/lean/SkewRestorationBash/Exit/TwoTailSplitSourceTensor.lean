/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitSourceCorner
import SkewRestorationBash.Exit.TwoTailSplitHeadRead
import SkewRestorationBash.OrdinaryBalancedMarkedWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpHeadSchur
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceRho
import SkewRestorationBash.Exit.StraightHeadBoardDet

/-!
# The residue of a source window that is a connected board

A window of an original read whose flag words are those of a connected diagram `U` of span `w`
is occupied at the root of `U`: its corner is minus the reciprocal of the monic of `U`
(`tts_window_corner`), so the window head at that root is not regular.  Its connected pole then
has the source cap's own gauge at the root, and when the cap rows lie among the rows of the
board and the board's columns among the cap columns, the cap creation column at the root is the
coframe of the board, so the residue is `-coframeTensor w 1 S` for `S` the product of the board's
two coframes.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet topQuotientOf)
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters connectedBetaProfile
  cellPhysicalCoframe physicalCoframe)

section SourceTensor

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "inc" => positiveRawEmbedding

/-- **A source window with the words of a connected board has the board's tensor as residue.** -/
theorem tts_source_window_tensor {N M p : ℕ} (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (cuts : TtsPinCuts D.diagram p w j)
    (cap : OneTailActualCap D.diagram w) {U : Diagram} (hU : IsConnectedSkew U)
    (hspan : span U = w)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((j * p + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((j * p + k : ℕ) : ℤ) = Yw U k)
    (hcapX : ∀ x : ℕ, 1 ≤ x → x ≤ w → Xw D.diagram (x : ℤ) = 1 →
      Xw D.diagram ((j * p + x : ℕ) : ℤ) = 1)
    (hcapY : ∀ y : ℕ, 1 ≤ y → y ≤ w → Yw D.diagram ((j * p + y : ℕ) : ℤ) = 1 →
      Yw D.diagram (y : ℤ) = 1) :
    ∃ (α : Low) (P : Matrix Seat Seat PhysicalCoframeField) (r l : PowerSeries Low),
      noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2 ∧
      P.map inc = oneTailBand D p w j ∧
      (∀ k ≤ w, algebraMap Low PhysicalCoframeField (PowerSeries.coeff k (r * l)) =
        (cellPhysicalCoframe U * cellPhysicalCoframe (rotate U)).coeff k) ∧
      HasClearedLiveMatrix (markedCapRawEval w) α P (-coframeTensor w 1 (r * l)) := by
  classical
  have hJ : j * p + (w + 1) ≤ N + 1 := tts_band_bound hN hp hjM
  have hQ : (cellProfile U).2.xi 0 = (w : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hspan]
  obtain ⟨α, hα⟩ : ∃ α : Low, noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2 :=
    ⟨_, (ordinary_no_tail_intrinsic_anchor (cellProfile U).2 hQ hw).2⟩
  have hcorner : oneTailBand D p w j 0 (Fin.last w) =
      -(noTailTopEval w (X - C α))⁻¹ := by
    rw [hα, tts_band_eq D hJ]
    have hc₁ : HasPhysicalSquareCutBefore D.diagram (j * p + (w + 1)) := by
      simpa only [Nat.add_assoc] using cuts.2.2
    exact tts_window_corner D hD (Nat.mul_pos hj (by omega)) hJ cuts.2.1 hc₁ hU hspan
      hword
  obtain ⟨P, V, hP, hV, hdich⟩ := tts_split_head_read D hN hw hp hj hjM cuts cap α hJ
  rcases hdich with ⟨-, hne⟩ | ⟨-, -, r, E, hE, ⟨Pole⟩, hmon, htop⟩
  · exact absurd hcorner hne
  have hmE := hmon Pole.normalized Pole.connected
  have hdet : (SkewCoframeRigidity.Coframe.properMatrixOf physicalCoframeLetters E).det ≠ 0 := by
    have h := (ordinary_spanning_source_root_data (connectedBetaProfile E Pole.normalized
      Pole.connected) α hmE).1
    rwa [placed_profile_beta_eq E Pole.normalized Pole.connected] at h
  have hcut0 : HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    exact cuts.1
  have h0 : 0 + (w + 1) ≤ N + 1 := by
    have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hA := one_tail_original_cap_flag_ranges D cap hcut0 h0
  have hspD : (span D.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
  have hwin : ∀ x : Seat, ((strideWindow hJ x).val : ℤ) = ((j * p + x.val : ℕ) : ℤ) := fun x => rfl
  have hcp : ∀ x : Seat, ((strideWindow h0 x).val : ℤ) = (x.val : ℤ) := fun x => by
    change (((0 + x.val : ℕ)) : ℤ) = _
    simp
  have hRows : cap.rows.map Fin.valEmbedding ⊆ insert w (rowSet E) := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hn
    have hxr := (hA x).1.mpr hx
    have hx0 : 0 < x.val := by
      obtain ⟨i, hi⟩ := hxr
      have h1 : (((wholeProperRows (cellProfile D.diagram).2 D.top i).val : ℕ) : ℤ) =
          (cellProfile D.diagram).2.xi i.succ :=
        whole_proper_row_int (cellProfile D.diagram).2 D.top i
      have h2 := (cellProfile D.diagram).2.xi_pos i.succ
      have h3 : (((wholeProperRows (cellProfile D.diagram).2 D.top i).val : ℕ) : ℤ) =
          (x.val : ℤ) := by rw [hi]; exact hcp x
      omega
    have hb1 := (driver_proper_flags D (strideWindow h0 x) (by
      change 0 < 0 + x.val; omega)).1.mp hxr
    rw [hcp] at hb1
    have hX1 := ((SkewRibbonPeriod.mem_betaX_iff_Xw hD _).mp hb1).2.2
    have hX2 := hcapX x.val hx0 (by have := x.isLt; omega) hX1
    have hb2 : ((j * p + x.val : ℕ) : ℤ) ∈ SkewRibbonPeriod.betaX D.diagram := by
      rw [SkewRibbonPeriod.mem_betaX_iff_Xw hD]
      refine ⟨by have := Nat.mul_pos hj (by omega : 0 < p); omega, ?_, hX2⟩
      rw [hspD]
      have := (strideWindow hJ x).isLt
      change j * p + x.val < N + 1 at this
      omega
    have hr := (driver_proper_flags D (strideWindow hJ x) (by
      change 0 < j * p + x.val
      have := Nat.mul_pos hj (by omega : 0 < p); omega)).1.mpr (by rw [hwin]; exact hb2)
    have hrE := ((hE x).1.mp hr)
    rw [SkewCoframeRigidity.Coframe.mem_range_row E Pole.normalized] at hrE
    rw [Finset.mem_insert]
    rcases hrE with h | ⟨i, hi, h⟩
    · left; have := Pole.width; simp only [Fin.valEmbedding_apply]; omega
    · right; simp only [Fin.valEmbedding_apply]
      have : x.val = i := by exact_mod_cast h
      rw [this]; exact hi
  have hCols : colSet E ⊆ cap.cols.map Fin.valEmbedding := by
    intro y hy
    obtain ⟨jj, -, rfl⟩ := Finset.mem_image.mp hy
    have hy0 : 0 < SkewCoframeRigidity.Coframe.colPos E jj :=
      SkewCoframeRigidity.Coframe.colPos_pos E jj
    have hyw : SkewCoframeRigidity.Coframe.colPos E jj < w + 1 := by
      have := SkewCoframeRigidity.Coframe.colPos_lt_span E jj
      have := Pole.width
      omega
    let y : Seat := ⟨SkewCoframeRigidity.Coframe.colPos E jj, hyw⟩
    have hyE : ((y.val : ℕ) : ℤ) ∈ Set.range E.col := by
      rw [SkewCoframeRigidity.Coframe.mem_range_col E Pole.normalized]
      exact Or.inr ⟨_, hy, rfl⟩
    have hc := ((hE y).2.mpr hyE)
    have hb1 := (driver_proper_flags D (strideWindow hJ y) (by
      change 0 < j * p + y.val
      have := Nat.mul_pos hj (by omega : 0 < p); omega)).2.mp hc
    rw [hwin] at hb1
    have hY1 := ((SkewRibbonPeriod.mem_betaY_iff_Yw hD _).mp hb1).2.2
    have hy1 : 1 ≤ y.val := hy0
    have hY2 := hcapY y.val hy1 (by have := y.isLt; omega) hY1
    have hb2 : (y.val : ℤ) ∈ SkewRibbonPeriod.betaY D.diagram := by
      rw [SkewRibbonPeriod.mem_betaY_iff_Yw hD]
      refine ⟨by omega, ?_, hY2⟩
      rw [hspD]
      have : y.val < w + 1 := y.isLt
      have : w + 1 ≤ N + 1 := by omega
      omega
    have hcy := (hA y).2.mp ((driver_proper_flags D (strideWindow h0 y) (by
      change 0 < 0 + y.val; omega)).2.mpr (by rw [hcp]; exact hb2))
    exact Finset.mem_map.mpr ⟨y, hcy, rfl⟩
  have hCreation := ordinary_source_creation_at_pole_of_flag_subsets E Pole.width α hdet htop
    cap.physicalBoard.inverse cap.no_zero cap.physicalBoard.raw_mul_inverse
    cap.physicalBoard.inverse_mul_raw hRows hCols
  have hT := ordinary_spanning_source_cleared_tensor cap α Pole hCreation
    (Pole.right * Pole.left) rfl
  refine ⟨α, P, Pole.right, Pole.left, hα, hP, fun k hk => ?_, hT⟩
  rw [tts_incl_coeff_mul Pole hk]
  exact tts_head_product_identity hw Pole.connected Pole.normalized Pole.width hmE hU hspan hα k hk

/-- **A source window with the words of a connected board has the board's tensor as residue, and
its cap has the rank of the board.**  This is `tts_source_window_tensor` with the extra
hypothesis `hcapXr` (every row of the window at the pin is a row of the cap) and the extra
conclusion that the cap has `rank + 1` columns.

`hcapXr` holds where the cap and the window agree on rows: the split-zero source, where the two
contacts lie outside the end components.  It does **not** hold at a live pin of a case-(c)
source: there the window is the whole mark, which has the row at the upper contact, and the first
cap omits it.  Use `tts_source_window_tensor` at live pins. -/
theorem tts_source_window_tensor_card {N M p : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram)
    (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (cuts : TtsPinCuts D.diagram p w j)
    (cap : OneTailActualCap D.diagram w) {U : Diagram} (hU : IsConnectedSkew U)
    (hspan : span U = w)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((j * p + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((j * p + k : ℕ) : ℤ) = Yw U k)
    (hcapX : ∀ x : ℕ, 1 ≤ x → x ≤ w → Xw D.diagram (x : ℤ) = 1 →
      Xw D.diagram ((j * p + x : ℕ) : ℤ) = 1)
    (hcapY : ∀ y : ℕ, 1 ≤ y → y ≤ w → Yw D.diagram ((j * p + y : ℕ) : ℤ) = 1 →
      Yw D.diagram (y : ℤ) = 1)
    (hcapXr : ∀ x : ℕ, 1 ≤ x → x ≤ w → Xw D.diagram ((j * p + x : ℕ) : ℤ) = 1 →
      Xw D.diagram (x : ℤ) = 1) :
    ∃ (α : Low) (P : Matrix Seat Seat PhysicalCoframeField) (r l : PowerSeries Low),
      noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2 ∧
      P.map inc = oneTailBand D p w j ∧
      (∀ k ≤ w, algebraMap Low PhysicalCoframeField (PowerSeries.coeff k (r * l)) =
        (cellPhysicalCoframe U * cellPhysicalCoframe (rotate U)).coeff k) ∧
      HasClearedLiveMatrix (markedCapRawEval w) α P (-coframeTensor w 1 (r * l)) ∧
      cap.cols.card = (cellProfile U).1 + 1 := by
  classical
  have hJ : j * p + (w + 1) ≤ N + 1 := tts_band_bound hN hp hjM
  have hQ : (cellProfile U).2.xi 0 = (w : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hspan]
  obtain ⟨α, hα⟩ : ∃ α : Low, noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2 :=
    ⟨_, (ordinary_no_tail_intrinsic_anchor (cellProfile U).2 hQ hw).2⟩
  have hcorner : oneTailBand D p w j 0 (Fin.last w) =
      -(noTailTopEval w (X - C α))⁻¹ := by
    rw [hα, tts_band_eq D hJ]
    have hc₁ : HasPhysicalSquareCutBefore D.diagram (j * p + (w + 1)) := by
      simpa only [Nat.add_assoc] using cuts.2.2
    exact tts_window_corner D hD (Nat.mul_pos hj (by omega)) hJ cuts.2.1 hc₁ hU hspan
      hword
  obtain ⟨P, V, hP, hV, hdich⟩ := tts_split_head_read D hN hw hp hj hjM cuts cap α hJ
  rcases hdich with ⟨-, hne⟩ | ⟨-, -, r, E, hE, ⟨Pole⟩, hmon, htop⟩
  · exact absurd hcorner hne
  have hmE := hmon Pole.normalized Pole.connected
  have hdet : (SkewCoframeRigidity.Coframe.properMatrixOf physicalCoframeLetters E).det ≠ 0 := by
    have h := (ordinary_spanning_source_root_data (connectedBetaProfile E Pole.normalized
      Pole.connected) α hmE).1
    rwa [placed_profile_beta_eq E Pole.normalized Pole.connected] at h
  have hcut0 : HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    exact cuts.1
  have h0 : 0 + (w + 1) ≤ N + 1 := by
    have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hA := one_tail_original_cap_flag_ranges D cap hcut0 h0
  have hspD : (span D.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
  have hwin : ∀ x : Seat, ((strideWindow hJ x).val : ℤ) = ((j * p + x.val : ℕ) : ℤ) := fun x => rfl
  have hcp : ∀ x : Seat, ((strideWindow h0 x).val : ℤ) = (x.val : ℤ) := fun x => by
    change (((0 + x.val : ℕ)) : ℤ) = _
    simp
  have hRows : cap.rows.map Fin.valEmbedding ⊆ insert w (rowSet E) := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hn
    have hxr := (hA x).1.mpr hx
    have hx0 : 0 < x.val := by
      obtain ⟨i, hi⟩ := hxr
      have h1 : (((wholeProperRows (cellProfile D.diagram).2 D.top i).val : ℕ) : ℤ) =
          (cellProfile D.diagram).2.xi i.succ :=
        whole_proper_row_int (cellProfile D.diagram).2 D.top i
      have h2 := (cellProfile D.diagram).2.xi_pos i.succ
      have h3 : (((wholeProperRows (cellProfile D.diagram).2 D.top i).val : ℕ) : ℤ) =
          (x.val : ℤ) := by rw [hi]; exact hcp x
      omega
    have hb1 := (driver_proper_flags D (strideWindow h0 x) (by
      change 0 < 0 + x.val; omega)).1.mp hxr
    rw [hcp] at hb1
    have hX1 := ((SkewRibbonPeriod.mem_betaX_iff_Xw hD _).mp hb1).2.2
    have hX2 := hcapX x.val hx0 (by have := x.isLt; omega) hX1
    have hb2 : ((j * p + x.val : ℕ) : ℤ) ∈ SkewRibbonPeriod.betaX D.diagram := by
      rw [SkewRibbonPeriod.mem_betaX_iff_Xw hD]
      refine ⟨by have := Nat.mul_pos hj (by omega : 0 < p); omega, ?_, hX2⟩
      rw [hspD]
      have := (strideWindow hJ x).isLt
      change j * p + x.val < N + 1 at this
      omega
    have hr := (driver_proper_flags D (strideWindow hJ x) (by
      change 0 < j * p + x.val
      have := Nat.mul_pos hj (by omega : 0 < p); omega)).1.mpr (by rw [hwin]; exact hb2)
    have hrE := ((hE x).1.mp hr)
    rw [SkewCoframeRigidity.Coframe.mem_range_row E Pole.normalized] at hrE
    rw [Finset.mem_insert]
    rcases hrE with h | ⟨i, hi, h⟩
    · left; have := Pole.width; simp only [Fin.valEmbedding_apply]; omega
    · right; simp only [Fin.valEmbedding_apply]
      have : x.val = i := by exact_mod_cast h
      rw [this]; exact hi
  have hCols : colSet E ⊆ cap.cols.map Fin.valEmbedding := by
    intro y hy
    obtain ⟨jj, -, rfl⟩ := Finset.mem_image.mp hy
    have hy0 : 0 < SkewCoframeRigidity.Coframe.colPos E jj :=
      SkewCoframeRigidity.Coframe.colPos_pos E jj
    have hyw : SkewCoframeRigidity.Coframe.colPos E jj < w + 1 := by
      have := SkewCoframeRigidity.Coframe.colPos_lt_span E jj
      have := Pole.width
      omega
    let y : Seat := ⟨SkewCoframeRigidity.Coframe.colPos E jj, hyw⟩
    have hyE : ((y.val : ℕ) : ℤ) ∈ Set.range E.col := by
      rw [SkewCoframeRigidity.Coframe.mem_range_col E Pole.normalized]
      exact Or.inr ⟨_, hy, rfl⟩
    have hc := ((hE y).2.mpr hyE)
    have hb1 := (driver_proper_flags D (strideWindow hJ y) (by
      change 0 < j * p + y.val
      have := Nat.mul_pos hj (by omega : 0 < p); omega)).2.mp hc
    rw [hwin] at hb1
    have hY1 := ((SkewRibbonPeriod.mem_betaY_iff_Yw hD _).mp hb1).2.2
    have hy1 : 1 ≤ y.val := hy0
    have hY2 := hcapY y.val hy1 (by have := y.isLt; omega) hY1
    have hb2 : (y.val : ℤ) ∈ SkewRibbonPeriod.betaY D.diagram := by
      rw [SkewRibbonPeriod.mem_betaY_iff_Yw hD]
      refine ⟨by omega, ?_, hY2⟩
      rw [hspD]
      have : y.val < w + 1 := y.isLt
      have : w + 1 ≤ N + 1 := by omega
      omega
    have hcy := (hA y).2.mp ((driver_proper_flags D (strideWindow h0 y) (by
      change 0 < 0 + y.val; omega)).2.mpr (by rw [hcp]; exact hb2))
    exact Finset.mem_map.mpr ⟨y, hcy, rfl⟩
  have hrowsEq : cap.rows.map Fin.valEmbedding = insert w (rowSet E) := by
    refine Finset.Subset.antisymm hRows (fun n hn => ?_)
    have hn' : (n : ℤ) ∈ Set.range E.row := by
      rw [SkewCoframeRigidity.Coframe.mem_range_row E Pole.normalized]
      rcases Finset.mem_insert.mp hn with h | h
      · exact Or.inl (by rw [Pole.width, h])
      · exact Or.inr ⟨n, h, rfl⟩
    have hn1 : 1 ≤ n := by
      rcases Finset.mem_insert.mp hn with h | h
      · omega
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
        have h1 := SkewCoframeRigidity.Coframe.colPos_pos E i
        have h2 := colPos_le_rowPos E Pole.connected i
        omega
    have hnw : n < w + 1 := by
      rcases Finset.mem_insert.mp hn with h | h
      · omega
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
        have := SkewCoframeRigidity.Coframe.rowPos_lt_span E i
        have := Pole.width
        omega
    let x : Seat := ⟨n, hnw⟩
    have hr := (hE x).1.mpr hn'
    have hb1 := (driver_proper_flags D (strideWindow hJ x) (by
      change 0 < j * p + n
      have := Nat.mul_pos hj (by omega : 0 < p); omega)).1.mp hr
    rw [hwin] at hb1
    have hX1 := ((SkewRibbonPeriod.mem_betaX_iff_Xw hD _).mp hb1).2.2
    have hX2 := hcapXr n hn1 (by omega) hX1
    have hb2 : (n : ℤ) ∈ SkewRibbonPeriod.betaX D.diagram := by
      rw [SkewRibbonPeriod.mem_betaX_iff_Xw hD]
      refine ⟨by omega, ?_, hX2⟩
      rw [hspD]
      have : w + 1 ≤ N + 1 := by omega
      omega
    have hcx := (hA x).1.mp ((driver_proper_flags D (strideWindow h0 x) (by
      change 0 < 0 + n; omega)).1.mpr (by rw [hcp]; exact hb2))
    exact Finset.mem_map.mpr ⟨x, hcx, rfl⟩
  have hmE' := hmon Pole.normalized Pole.connected
  have hrk : r = (cellProfile U).1 :=
    ordinary_rank_eq_of_same_connected_monic _ _ completeIntoCohField
      ordinary_native_complete_eval_injective (hmE'.trans hα)
  have hcard : cap.cols.card = (cellProfile U).1 + 1 := by
    have h1 : (cap.rows.map Fin.valEmbedding).card = r + 1 := by
      rw [hrowsEq, Finset.card_insert_of_notMem, SkewCoframeRigidity.Coframe.rowSet,
        Finset.card_image_of_injective _ (SkewCoframeRigidity.Coframe.rowPos_injective E),
        Finset.card_univ, Fintype.card_fin]
      intro h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      have := SkewCoframeRigidity.Coframe.rowPos_lt_span E i
      have := Pole.width
      omega
    have h2 : cap.rows.card = cap.cols.card := cap.physicalBoard.card_rows_eq_card_cols
    rw [Finset.card_map] at h1
    omega
  have hCreation := ordinary_source_creation_at_pole_of_flag_subsets E Pole.width α hdet htop
    cap.physicalBoard.inverse cap.no_zero cap.physicalBoard.raw_mul_inverse
    cap.physicalBoard.inverse_mul_raw hRows hCols
  have hT := ordinary_spanning_source_cleared_tensor cap α Pole hCreation
    (Pole.right * Pole.left) rfl
  refine ⟨α, P, Pole.right, Pole.left, hα, hP, fun k hk => ?_, hT, hcard⟩
  rw [tts_incl_coeff_mul Pole hk]
  exact tts_head_product_identity hw Pole.connected Pole.normalized Pole.width hmE hU hspan hα k hk

end SourceTensor

end SkewRestorationBash
