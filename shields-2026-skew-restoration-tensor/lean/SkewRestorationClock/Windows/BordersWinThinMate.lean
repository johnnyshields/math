/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinThinMate.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinThinLower
import SkewRestorationClock.Operators.HeadsSrcCorner
import SkewRestorationClock.Ribbon.HeadCutsLocal

/-!
# The corners of every Schur mate at the thin heads of `(rowFive, thinOuter)`

Formalizes `shields-2026-skew-restoration-clock.tex`, «An internal component spanning the head»
(`sec:heads`, `lem:span-head`): "Partial fractions in `h_w` determine the two corners at each index
as an unordered pair, including multiplicity."

`corner_pair_of_cuts`: the corners of the principal blocks at a window `a` of the source board, its
turn, the mate board and its turn form the same unordered pair, given the eight cuts of the four
boards at `a` and `a + (w + 1)`.  This is `source_mate_corner_data` with the cuts as hypotheses
instead of the ribbon hypothesis.

`thinParent_mate_corners`: for every profile `PH` with the Schur function of `thinParentProfile`,
the plain and the turned corners of the mate at the heads `1` and `4` are nonzero (the source
corners are nonzero in both readings).

`thinParent_thinLower_mate`: the two conclusions of `NonribbonThinLower` at the thin heads for every
such mate; `thinParent_nonribbonThinLower_chart` is the statement of `NonribbonThinLower` for the
chart `(rowFive, thinOuter)`, every connected `H` with the Schur function of the parent.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words Matrix PowerSeries

/-- **The corners of the two source heads and the two mate heads form the same unordered pair**,
from the eight cuts at the window. -/
theorem corner_pair_of_cuts {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {a w : ℕ} (hw0 : 0 < w)
    (hw : a + (w + 1) ≤ Prof.span PF + 1)
    (cF : IsCut (Prof.properPaddedInverse PF) a)
    (cF' : IsCut (Prof.properPaddedInverse PF) (a + (w + 1)))
    (cFa : IsCut (antiT (Prof.properPaddedInverse PF)) a)
    (cFa' : IsCut (antiT (Prof.properPaddedInverse PF)) (a + (w + 1)))
    (cH : IsCut (hm ▸ Prof.properPaddedInverse PH) a)
    (cH' : IsCut (hm ▸ Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (a + (w + 1))) :
    let x := blk (Prof.properPaddedInverse PF) a a (w + 1) 0 (Fin.last w)
    let y := blk (antiT (Prof.properPaddedInverse PF)) a a (w + 1) 0 (Fin.last w)
    let c := blk (hm ▸ Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w)
    let d := blk (antiT (hm ▸ Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w)
    (x = c ∧ y = d) ∨ (x = d ∧ y = c) := by
  intro x y c d
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF h0F hlF
  obtain ⟨hH2, h0H2, -⟩ := board_antiT hH h0H hlH
  obtain ⟨Dr, hDr⟩ := exists_letter_derivation w w hw0 le_rfl
  have hsum := head_common_sum hw hF hH h0F h0H hlF hlH hK cF cF' cFa cFa' cH cH' cHa cHa'
  have hUF : constantCoeff (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hF.row_eq_zero 0 h0F)
  have hUF' : constantCoeff (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF))
      jtSeries) = 1 := constantCoeff_unitU _ _ (hF2.row_eq_zero 0 h0F2)
  have hUH : constantCoeff (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)
  have hUH' : constantCoeff (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH))
      jtSeries) = 1 := constantCoeff_unitU _ _ (hH2.row_eq_zero 0 h0H2)
  have hcorner := congrFun (congrFun hsum 0) (Fin.last w)
  simp only [Matrix.add_apply] at hcorner
  rw [kOp_corner _ _ _ hUF hUF', kOp_corner _ _ _ hUF' hUF, kOp_corner _ _ _ hUH hUH',
    kOp_corner _ _ _ hUH' hUH] at hcorner
  have sqa := corner_sq hw0 (isPaddedInverse_blk hF hw cF cF') Dr hDr
  have sqb := corner_sq hw0 (isPaddedInverse_blk hF2 hw cFa cFa') Dr hDr
  have sqc := corner_sq hw0 (isPaddedInverse_blk hH hw cH cH') Dr hDr
  have sqd := corner_sq hw0 (isPaddedInverse_blk hH2 hw cHa cHa') Dr hDr
  exact corner_pair_eq Dr sqa sqb sqc sqd hcorner

/-- **A Schur mate has nonzero corners at a head whenever the source has both nonzero.**  With the
six heights of the source word at the head `t` (the hypotheses of `lem_span_head_incl_local`), the
corners of the mate board and of its turn at the window `t p` are nonzero if the corners of the
source board and of its turn are. -/
theorem mate_corners_ne_zero_of_source {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (hw0 : 0 < w) (htM : t < M)
    (hC : heightB PF.cells (t * p - 1) = 1) (hD : heightB PF.cells (t * p + w) = 1)
    (hE : heightB PF.cells ((M - t) * p + w) = 1)
    (hF : heightB PF.cells ((M - t) * p - 1) = 1)
    (hx : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0)
    (hy : blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0) :
    ∃ hm : Prof.span PH = Prof.span PF,
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0
        (Fin.last w) ≠ 0 := by
  obtain ⟨hm, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    head_cuts_of_local_heights PF PH hS hp hspan htM (fun _ => hC) hD (fun _ => hE) hF
  refine ⟨hm, ?_⟩
  have hw : t * p + (w + 1) ≤ Prof.span PF + 1 := by
    have : (t + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  rcases corner_pair_of_cuts PF PH hS hm (a := t * p) (w := w) hw0 hw cF cF' cFa cFa' cH cH'
      cHa cHa' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ hx, h2 ▸ hy⟩
  · exact ⟨h2 ▸ hy, h1 ▸ hx⟩

/-- **Every Schur mate of the thin composite has both corners nonzero at the heads `1` and `4`.** -/
theorem thinParent_mate_corners {PH : Profile 3} (hS : thinParentProfile.schur = PH.schur)
    {t : ℕ} (ht : t = 1 ∨ t = 4) :
    ∃ hm : Prof.span PH = Prof.span thinParentProfile,
      blk (hm ▸ Prof.properPaddedInverse PH) (t * 4) (t * 4) (1 + 1) 0 (Fin.last 1) ≠ 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * 4) (t * 4) (1 + 1) 0
        (Fin.last 1) ≠ 0 := by
  have hsp := thinParent_span
  have hw : t * 4 + (1 + 1) ≤ Prof.span thinParentProfile + 1 := by omega
  have key : (blk (Prof.properPaddedInverse thinParentProfile) (t * 4) (t * 4) (1 + 1) 0
        (Fin.last 1) ≠ 0 ∧
      blk (antiT (Prof.properPaddedInverse thinParentProfile)) (t * 4) (t * 4) (1 + 1) 0
        (Fin.last 1) ≠ 0) ∧
      ∃ hm : Prof.span PH = Prof.span thinParentProfile,
      (IsCut (Prof.properPaddedInverse thinParentProfile) (t * 4) ∧
        IsCut (Prof.properPaddedInverse thinParentProfile) (t * 4 + (1 + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse thinParentProfile)) (t * 4) ∧
        IsCut (antiT (Prof.properPaddedInverse thinParentProfile)) (t * 4 + (1 + 1))) ∧
      (IsCut (hm ▸ Prof.properPaddedInverse PH) (t * 4) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (t * 4 + (1 + 1)) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * 4) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * 4 + (1 + 1))) := by
    rcases ht with rfl | rfl
    · exact ⟨⟨thinParent_corner_one, thinParent_turned_corner_one⟩,
        head_cuts_of_local_heights thinParentProfile PH hS (M := 5) (p := 4) (w := 1)
          (by norm_num) hsp (i := 1) (by norm_num) (fun _ => thinComp_height_three)
          thinComp_height_five (fun _ => thinComp_height_seventeen) thinComp_height_fifteen⟩
    · exact ⟨⟨thinParent_corner_four, thinParent_turned_corner_four⟩,
        head_cuts_of_local_heights thinParentProfile PH hS (M := 5) (p := 4) (w := 1)
          (by norm_num) hsp (i := 4) (by norm_num) (fun _ => thinComp_height_fifteen)
          thinComp_height_seventeen (fun _ => thinComp_height_five) thinComp_height_three⟩
  obtain ⟨⟨hx, hy⟩, hm, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := key
  refine ⟨hm, ?_⟩
  rcases corner_pair_of_cuts thinParentProfile PH hS hm (a := t * 4) (w := 1) (by norm_num) hw
      cF cF' cFa cFa' cH cH' cHa cHa' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ hx, h2 ▸ hy⟩
  · exact ⟨h2 ▸ hy, h1 ▸ hx⟩

/-- Transport of `EnterDeviationLower` along an equality of spans. -/
theorem enterDeviationLower_cast {m m' w s : ℕ} (h : m = m')
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hL : EnterDeviationLower (m := m') (w := w) (s := s) (h ▸ L)) :
    EnterDeviationLower (m := m) (w := w) (s := s) L := by
  subst h; exact hL

theorem enterDeviationLower_cast_antiT {m m' w s : ℕ} (h : m = m')
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hL : EnterDeviationLower (m := m') (w := w) (s := s) (antiT (h ▸ L))) :
    EnterDeviationLower (m := m) (w := w) (s := s) (antiT L) := by
  subst h; exact hL

/-- **The two conclusions of `lem:span-head` at the heads `1` and `4` for every Schur mate.** -/
theorem thinParent_mate_span_head {PH : Profile 3} (hS : thinParentProfile.schur = PH.schur)
    (hm : Prof.span PH = Prof.span thinParentProfile) {t : ℕ} (ht : t = 1 ∨ t = 4) :
    blk (projOp (Prof.span thinParentProfile) (hm ▸ Prof.properPaddedInverse PH)
        jtSeries) (t * 4) (t * 4) (1 + 1) -
      blk (projOp (Prof.span thinParentProfile) (hm ▸ Prof.properPaddedInverse PH)
        jtSeries) 0 0 (1 + 1) =
      Matrix.vecMulVec (coeffVec 1 (1 : LambdaField⟦X⟧))
        (blk (projOp (Prof.span thinParentProfile) (hm ▸ Prof.properPaddedInverse PH)
          jtSeries) (t * 4) (t * 4) (1 + 1) 0) ∧
    blk (projOp (Prof.span thinParentProfile)
        (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (t * 4) (t * 4) (1 + 1) -
      blk (projOp (Prof.span thinParentProfile)
        (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 0 0 (1 + 1) =
      Matrix.vecMulVec (coeffVec 1 (1 : LambdaField⟦X⟧))
        (blk (projOp (Prof.span thinParentProfile)
          (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (t * 4) (t * 4)
          (1 + 1) 0) := by
  have hsp := thinParent_span
  obtain ⟨hm', hc', -⟩ := thinParent_mate_corners hS ht
  have hc : blk (hm ▸ Prof.properPaddedInverse PH) (t * 4) (t * 4) (1 + 1) 0 (Fin.last 1) ≠ 0 := hc'
  have ht1 : 1 ≤ t := by omega
  have ht5 : t < 5 := by omega
  have hw : t * 4 + (1 + 1) ≤ Prof.span thinParentProfile + 1 := by omega
  have hconj := conj_of_corner thinParentProfile PH hS hm (a := t * 4) (w := 1)
    (by norm_num) hw hc
  have key : ∀ (hC : heightB thinParentProfile.cells (t * 4 - 1) = 1)
      (hD : heightB thinParentProfile.cells (t * 4 + 1) = 1)
      (hE : heightB thinParentProfile.cells ((5 - t) * 4 + 1) = 1)
      (hF : heightB thinParentProfile.cells ((5 - t) * 4 - 1) = 1),
      _ := fun hC hD hE hF =>
    lem_span_head_incl_local thinParentProfile PH hS (M := 5) (p := 4) (w := 1)
      (t := t) (by norm_num) hsp thinComp_height_one
      (show heightB thinParentProfile.cells (5 * 4 - 1) = 1 from thinComp_height_nineteen)
      hC hD hE hF ht1 ht5 hm (by norm_num) hw hconj.1 hconj.2 hc
      (thinParent_hsrcIncl (j := t) ht1 ht5 hw)
  rcases ht with rfl | rfl
  · obtain ⟨CH, IH, -, -, -, e1, e2⟩ := key thinComp_height_three thinComp_height_five
      thinComp_height_seventeen thinComp_height_fifteen
    exact ⟨e1, e2⟩
  · obtain ⟨CH, IH, -, -, -, e1, e2⟩ := key thinComp_height_fifteen thinComp_height_seventeen
      thinComp_height_five thinComp_height_three
    exact ⟨e1, e2⟩

/-- **`NonribbonThinLower` at the chart `(rowFive, thinOuter)` for every Schur mate**: for every
profile `PH` of the Schur function of the composite and the thin heads `j = 1`, `j = 4`. -/
theorem thinParent_thinLower_mate {PH : Profile 3} (hS : thinParentProfile.schur = PH.schur)
    {j : ℕ} (hj : j = 1 ∨ j = 4) :
    Ribbon.EnterDeviationLower (m := Prof.span PH)
        (w := (Chart.mk thinOuter rowFive).ω.width) (s := j * 4)
        (Prof.properPaddedInverse PH) ∧
      Ribbon.EnterDeviationLower (m := Prof.span PH)
        (w := (Chart.mk thinOuter rowFive).ω.width) (s := (4 + 1 - j) * 4)
        (antiT (Prof.properPaddedInverse PH)) := by
  obtain ⟨hm, -, -⟩ := thinParent_mate_corners hS hj
  refine ⟨enterDeviationLower_cast hm _
    (Ribbon.enterDeviationLower_of_spanning (thinParent_mate_span_head hS hm hj).1),
    enterDeviationLower_cast_antiT hm _
      (Ribbon.enterDeviationLower_of_spanning
        (thinParent_mate_span_head hS hm (t := 4 + 1 - j) (by omega)).2)⟩

/-- The thin heads of `thinOuter` are `1` and `4`. -/
theorem thinOuter_thinAt_cases {j : ℕ} (hj1 : 1 ≤ j) (hj : j < 5) (hth : ThinAt thinOuter j) :
    j = 1 ∨ j = 4 := by
  have hs : span thinOuter = 5 := thinOuter_span
  obtain ⟨h1, h2, -, -⟩ := hth
  have h2' : heightB thinOuter 2 ≠ 1 := by decide +kernel
  by_contra hne
  have : j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl
  · exact h2' h2
  · exact h2' h1

/-- **`NonribbonThinLower` at the chart `(rowFive, thinOuter)`**: every connected diagram `H`
with the Schur function of the parent, every thin head. -/
theorem thinParent_nonribbonThinLower_chart :
    ∀ (H : Diagram), IsConnectedSkew H →
      cellSchur H = cellSchur (Chart.mk thinOuter rowFive).parent →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      ∀ {M' : ℕ}, span (Chart.mk thinOuter rowFive).D = M' + 1 →
      ∀ j, 1 ≤ j → j < M' + 1 → ThinAt (Chart.mk thinOuter rowFive).D j →
        Ribbon.EnterDeviationLower (m := Prof.span PH)
            (w := (Chart.mk thinOuter rowFive).ω.width) (s := j * 4)
            (Prof.properPaddedInverse PH) ∧
          Ribbon.EnterDeviationLower (m := Prof.span PH)
            (w := (Chart.mk thinOuter rowFive).ω.width) (s := (M' + 1 - j) * 4)
            (antiT (Prof.properPaddedInverse PH)) := by
  intro H hH hS r PH v hHeq M' hM' j hj1 hjM hth
  have hD : span thinOuter = 5 := thinOuter_span
  have hM'4 : M' = 4 := by
    have : span (Chart.mk thinOuter rowFive).D = 5 := hD
    omega
  subst hM'4
  have hFc : IsConnectedSkew (Chart.mk thinOuter rowFive).parent := thinParent_connected
  have hrows : numRows (Chart.mk thinOuter rowFive).parent = 3 + 1 := by
    rw [thinParent_eq]; exact numRows_translate_cells thinParentProfile _
  have hrowsH : numRows H = r + 1 + 1 := by rw [hHeq]; exact numRows_translate_cells PH v
  have hrowsEq := numRows_eq_of_cellSchur_eq hH hFc hS
  obtain rfl : r = 2 := by omega
  have hSch : thinParentProfile.schur = PH.schur := by
    have h1 : cellSchur (Chart.mk thinOuter rowFive).parent = thinParentProfile.schur := by
      rw [thinParent_eq, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  exact thinParent_thinLower_mate hSch
    (thinOuter_thinAt_cases hj1 hjM hth)

end SkewRestorationClock.Windows
