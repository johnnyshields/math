/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2RowsInit.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Init
import SkewRestorationClock.Operators.TiedMateCuts
import SkewRestorationClock.Operators.Tied2Rows
import SkewRestorationClock.Operators.Tied2Corner
import SkewRestorationClock.Operators.Tied2ConjWin
import SkewRestorationClock.Operators.Tied2ConjSrc
import SkewRestorationClock.Operators.SpanHeadColsAbs
import SkewRestorationClock.Operators.SpanHeadChart
import SkewRestorationClock.Operators.TiedFirst
import SkewRestorationClock.Operators.ConjBoards

/-!
# The rows of the initial window lie among the rows of a tied window

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "the literal flags ... are contained in the initial support pair", for the
rows.

`tied_rows_init`: for a window `[s p, s p + d]` (`d > 0`) of the mate that spans in both readings with
associate colors, with the cuts of the four boards at its ends and at `[0, d]`, the selected rows of the
window at `0` are selected rows of the window at `s p`, in the plus reading and in the turned reading.
The absent rows of a window are the columns of the conjugate board (`conj_win_head`), where
`win_cols_init_b` applies; the source residue comes from the first-row inclusions of `lem:include`
(`hsrcIncl`) passed to the conjugate selection (`incl_conj`).  No chart is involved.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **Heights of the source from the two cuts at one position.** -/
theorem heights_of_cut4 {r : ℕ} (PF : Profile (r + 1)) {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ Prof.span PF)
    (c1 : IsCut (Prof.properPaddedInverse PF) q) (c2 : IsCut (antiT (Prof.properPaddedInverse PF)) q) :
    heightB PF.cells (q - 1) = 1 ∧ heightB PF.cells (Prof.span PF - q) = 1 := by
  refine ⟨height_of_isCut PF hq1 hq c1, ?_⟩
  have t3 : IsCut (Prof.properPaddedInverse PF) (Prof.span PF + 1 - q) := by
    have := isCut_antiT_of (antiT (Prof.properPaddedInverse PF)) (d := Prof.span PF + 1 - q)
      (by omega) (by rw [show Prof.span PF + 1 - (Prof.span PF + 1 - q) = q by omega]; exact c2)
    rwa [antiT_antiT] at this
  have := height_of_isCut PF (q := Prof.span PF + 1 - q) (by omega) (by omega) t3
  rwa [show Prof.span PF + 1 - q - 1 = Prof.span PF - q by omega] at this

/-- **The rows of the initial window lie among the rows of a tied window.** -/
theorem tied_rows_init {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {p d s : ℕ} (hp : 1 ≤ p) (hd0 : 0 < d) (hs1 : 1 ≤ s)
    (hm : Prof.span PH = Prof.span PF)
    (hws : s * p + (d + 1) ≤ Prof.span PF + 1) (hbm : s * p + (d + 1) ≤ Prof.span PF)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (wcs : WinCuts PF PH hm (s * p) (s * p + (d + 1))) (wc0 : WinCuts PF PH hm (0 * p) (d + 1))
    (hcs : blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcsm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) 0
      (Fin.last d) ≠ 0)
    (hA1 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl d (s * p) (by omega) hws CF IF ∧
      Incl d (s * p) (by omega) hws (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding)) :
    ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      winSel 0 d (by omega) IH ⊆ winSel (s * p) d hws IH ∧
        winSel 0 d (by omega) (CH.map Fin.revPerm.toEmbedding) ⊆
          winSel (s * p) d hws (CH.map Fin.revPerm.toEmbedding) := by
  intro CH0 IH0 hH0
  have hs1p : 1 ≤ s * p := Nat.mul_pos hs1 hp
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hH0 hH
  rw [e1, e2]
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlF
  -- the leading components of the mate at the head `s`
  obtain ⟨n1, P1, hP1, hh1, hC1, hI1⟩ := window_profile_of_corner hd0 hws hH wcs.2.1 wcs.2.2.1 hcs
  obtain ⟨n1', P1', hP1', hh1', hC1', hI1'⟩ :=
    window_profile_of_corner hd0 hws hH' wcs.2.2.2.1 wcs.2.2.2.2 hcsm
  -- the conjugate profiles and boards
  obtain ⟨sF, hsF⟩ := hconjF
  obtain ⟨sH, hsH⟩ := hconjH
  obtain ⟨QF, hQF, hQFs⟩ := exists_conj_succ PF hsF
  obtain ⟨QH, hQH, hQHs⟩ := exists_conj_succ PH hsH
  have hSc : QF.schur = QH.schur := by rw [hQFs, hQHs, hS]
  have hspF : Prof.span QF = Prof.span PF := hQF.2.2
  have hspH : Prof.span QH = Prof.span PH := hQH.2.2
  have hmc : Prof.span QH = Prof.span QF := by omega
  obtain ⟨CFc, IFc, CHc, IHc, hFc, hHc, h0Fc, h0Hc, hlFc, hlHc, hKc⟩ :=
    span_head_boards QF QH hSc hmc
  obtain ⟨hFc', h0Fc', hlFc'⟩ := board_antiT hFc h0Fc hlFc
  obtain ⟨hHc', h0Hc', hlHc'⟩ := board_antiT hHc h0Hc hlHc
  -- heights of the source at the window ends and at `[0, d]`, and of the conjugate source
  obtain ⟨ha1, ha2⟩ := heights_of_cut4 PF hs1p (by omega) wcs.1.1 wcs.1.2.2.1
  obtain ⟨hb1, hb2⟩ := heights_of_cut4 PF (q := s * p + (d + 1)) (by omega) (by omega) wcs.1.2.1
    wcs.1.2.2.2
  obtain ⟨hc1, hc2⟩ := heights_of_cut4 PF (q := d + 1) (by omega) (by omega) (by simpa using wc0.1.2.1)
    (by simpa using wc0.1.2.2.2)
  have cj : ∀ q, q < Prof.span PF → (heightB QF.cells q = 1 ↔ heightB PF.cells q = 1) := fun q hq =>
    heightB_conj_iff hQF hq
  have hwcs : WinCuts QF QH hmc (s * p) (s * p + (d + 1)) := by
    refine winCuts_of_heights QF QH hSc hmc (Or.inr ⟨hs1p, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · exact (cj _ (by omega)).mpr ha1
    · rw [hspF]; exact (cj _ (by omega)).mpr ha2
    · exact (cj _ (by omega)).mpr hb1
    · rw [hspF]; exact (cj _ (by omega)).mpr hb2
  have hwc0 : WinCuts QF QH hmc 0 (d + 1) :=
    winCuts_of_heights QF QH hSc hmc (a := 0) (b := d + 1) (Or.inl rfl)
      ⟨by omega, by omega, (cj _ (by omega)).mpr (by simpa using hc1), by
        rw [hspF]; exact (cj _ (by omega)).mpr hc2⟩
  -- values of the selections
  have hFnat : natSet CF = natC PF ∧ natSet IF = natR PF := by
    obtain ⟨e1, e2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
    rw [e1, e2, natSet_image_properCol, natSet_image_properRow]; exact ⟨rfl, rfl⟩
  have hHnat : natSet CH = natC PH ∧ natSet IH = natR PH := by
    have := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
    rw [this.1, this.2, natSet_image_properCol, natSet_image_properRow]; exact ⟨rfl, rfl⟩
  have hFcnat : natSet CFc = natC QF ∧ natSet IFc = natR QF := by
    obtain ⟨e1, e2⟩ := padded_sel_unique hFc (Prof.isPaddedInverse_properPaddedInverse QF)
    rw [e1, e2, natSet_image_properCol, natSet_image_properRow]; exact ⟨rfl, rfl⟩
  have hHcnat : natSet CHc = natC QH ∧ natSet IHc = natR QH := by
    have := natSet_sel_cast hmc (Prof.isPaddedInverse_properPaddedInverse QH) hHc
    rw [this.1, this.2, natSet_image_properCol, natSet_image_properRow]; exact ⟨rfl, rfl⟩
  have hpH : pSpan PH = Prof.span PF := hm
  have hCC : ∀ y : ℕ, y ∈ natSet CFc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet IF := fun y => by
    rw [hFcnat.1, hFnat.2]; exact mem_natC_conj hQF y
  have hII : ∀ y : ℕ, y ∈ natSet IFc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet CF := fun y => by
    rw [hFcnat.2, hFnat.1]; exact mem_natR_conj hQF y
  have hCH : ∀ y : ℕ, y ∈ natSet CHc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet IH := fun y => by
    rw [hHcnat.1, hHnat.2, mem_natC_conj hQH y, hpH]
  have hIH : ∀ y : ℕ, y ∈ natSet IHc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet CH := fun y => by
    rw [hHcnat.2, hHnat.1, mem_natR_conj hQH y, hpH]
  have hCCr := conj_rel_turn (m := Prof.span PF) rfl hspF hII
  have hIIr := conj_rel_turn (m := Prof.span PF) rfl hspF hCC
  have hCHr := conj_rel_turn (m := Prof.span PF) rfl hspF hIH
  have hIHr := conj_rel_turn (m := Prof.span PF) rfl hspF hCH
  -- the source residue (conjugate boards) at the window `s p`
  have hwc : s * p + (d + 1) ≤ Prof.span QF + 1 := by omega
  obtain ⟨i1, i3⟩ := hsrcIncl CF IF hF
  have ic1 := incl_conj (by omega) hws (by omega) hwc hbm hCC hII i1
  have ic3 := incl_conj (by omega) hws (by omega) hwc hbm hCCr hIIr i3
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, -⟩ := id hwcs
  obtain ⟨⟨f0, f0', f0a, f0a'⟩, -⟩ := id hwc0
  have hZ1 : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨d, hd0⟩ c q) →
      SourceResidueRowB (Prof.properPaddedInverse QF) (s * p) d ι := fun c ι hι =>
    sourceResidueRow_of_first_b hd0 hwc hFc h0Fc hlFc cF cF' f0' cFa cFa' f0a' ic1 ic3 ι c hι
      (fun j => first_row_sum_simplePole hd0 hwc hFc hFc' h0Fc h0Fc' cF cF' f0' cFa cFa' f0a' ι c
        hι j)
  -- the window selections of the conjugate mate
  obtain ⟨hCs1c, hIs1c, hq1x, -⟩ := conj_win_head P1 hP1 hd0 hws hwc hs1p hbm hC1 hI1 hCH hIH hHc
    hwcs.2.1 hwcs.2.2.1
  obtain ⟨hCs1c', hIs1c', hq1y, -⟩ := conj_win_head P1' hP1' hd0 hws hwc hs1p hbm hC1' hI1' hCHr hIHr
    hHc' hwcs.2.2.2.1 hwcs.2.2.2.2
  have hχ1 := chi_conj_eq P1 P1' hd0 hq1x hq1y (hA1 P1 P1' hP1 hP1' hh1 hh1')
  have key := win_cols_init_b (a := s * p) (w := d) (LF := Prof.properPaddedInverse QF)
    (LH := hmc ▸ Prof.properPaddedInverse QH) hFc hHc h0Fc h0Hc hlFc hlHc hKc (conjProfile P1)
    (conjProfile P1') hq1x hq1y hd0 hwcs hwc0 hwc hCs1c hIs1c hCs1c' hIs1c' hχ1 hZ1
  obtain ⟨kc, kc'⟩ := key
  have hI1p : ∀ y ∈ natSet IH, 1 ≤ y := fun y hy => by
    rw [hHnat.2] at hy; exact (natR_lt PH hy).1
  have hI1t : ∀ y ∈ natSet (CH.map Fin.revPerm.toEmbedding), 1 ≤ y := fun y hy => by
    rw [mem_natSet_map_rev] at hy
    obtain ⟨hy1, hy2⟩ := hy
    rw [hHnat.1] at hy2
    have := (natC_lt PH hy2).2
    rw [hpH] at this
    omega
  refine ⟨?_, ?_⟩
  · refine rows_of_conj_cols (m := Prof.span PF) (a := s * p) (w := d) (by omega) hws (by omega) hwc
      hs1p hbm hI1p hCH ?_
    intro x hx0 hx
    rw [hCs1c] at hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact absurd h hx0
    · exact kc x h
  · refine rows_of_conj_cols (m := Prof.span PF) (a := s * p) (w := d) (by omega) hws (by omega) hwc
      hs1p hbm hI1t hCHr ?_
    intro x hx0 hx
    rw [hCs1c'] at hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact absurd h hx0
    · exact kc' x h

end SkewRestorationClock.Operators
