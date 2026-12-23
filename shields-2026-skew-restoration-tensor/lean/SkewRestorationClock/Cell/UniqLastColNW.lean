/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqLastColNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.UniqLastCol
import SkewRestorationClock.Cell.UniqFirstInputs
import SkewRestorationClock.Cell.UniqLastColFirst

/-!
# The last column of the first head against the terminal head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`prop:admission`):
"This column starts no earlier than `c` by the terminal extremes and the displacement bound", where the correction
of `eq:free-first` is `(B_1^σ e_w) ρ`.

`hlastCol_of_cell_first`: in the cell setting with the earliest start `k ≥ 2`, for the board data `D` of the first head
with the bare first rows of both source heads at the window `p` vanishing above `d < w`, the last column of
`B_1 - T` vanishes at every row `x` with `x + d < w` (`B_1`, `T` the blocks of the projection of the mate board at
`p` and `M p`).  Route:

* `T_+ = (A_-)^*` and the first row of `A_-` is zero, so the last column of `T_+` is zero (`lastCol_adj_zero`);
* `A_+ = (T_-)^*`, and the first row of `T_-` vanishes above `d`: the first row of the mate head at `M p` is that of the
  source (`mate_row0_vanish`), which vanishes above `d` because the source heads `1` and `M - 1` have the same blocks
  (`source_heads_eq_loc`, `blk_eq_of_winSel`) and no signature above `d` opens at the head `M p`
  (`source_terminal_rows_vanish`); hence `A_+ e_w` vanishes at the rows `x + d < w` (`lastCol_adj_below`);
* `B_1 - A_+` vanishes above the diagonal `d` (`gauged_vanishing_of_enter`).

No orientation (which reading owns the terminal occurrence) is assumed.

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

set_option maxHeartbeats 3200000 in
/-- **`hlastCol` in the cell setting.** -/
theorem hlastCol_of_cell_nw {r kk p w M k d : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hdw0 : d < w)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan)
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0) :
    ∀ x : Fin (w + 1), (x : ℕ) + d < w →
      (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (w + 1) -
        Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (M * p) (M * p) (w + 1)) x
        (Fin.last w) = 0 := by
  classical
  obtain ⟨hfc, cbM, hpE, hfreeP, hfreeM⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM
    hsK hini hterm hcells hKwin hearlyP hearlyT hattain
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hfr := free_before_start hearlyP hearlyT 1 le_rfl (by omega)
  subst hwid
  subst hM
  have hsp : Prof.span P₁ = span χ.D * p + χ.ω.width :=
    (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = span χ.D * p + χ.ω.width := hspan.trans hsp
  have hw0' : 0 < χ.ω.width := by omega
  have hdw : d < χ.ω.width := hdw0
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by have := D.hws; omega
  -- the heights of the outer
  have cR : IsCut (castBoard P₂ hspan) (p + (χ.ω.width + 1)) := by
    have := (hfc 1 (by omega) hfr.1).2
    rwa [one_mul] at this
  have cL : IsCut (castBoard P₂ hspan) ((span χ.D - 1) * p) :=
    (hfc (span χ.D - 1) (by omega) hfr.2).1
  obtain ⟨hh1, hh2⟩ := free_heads_heights ⟨hχ, hper⟩ hch P₁ P₂ 0
    (SkewGluing.translate_zero).symm hS hspan cR cL
  have hhM : heightB χ.D (span χ.D - 1) = 1 := heightB_pred hχ.1
  have hjh : heightB χ.D 0 = heightB χ.D 1 := by rw [heightB_zero, hh1]
  have hjhR : heightB χ.D (span χ.D - 1 - 1) = heightB χ.D (span χ.D - 1) := by
    rw [hhM, show span χ.D - 1 - 1 = span χ.D - 2 by omega, hh2]
  -- the cuts of the source at the windows `0, p, (M - 1) p, M p`
  have hfcD : FreeHeadCuts D.LH p χ.ω.width (span χ.D) (CoverHead P₂ p χ.ω.width) := by
    rw [hLH]; exact hfc
  have hnc0 : ¬ CoverHead P₂ p χ.ω.width 0 := not_cover_zero
  have hncM : ¬ CoverHead P₂ p χ.ω.width (span χ.D) := not_cover_top hsp₂
  have hnc1 := hfr.1
  have hncM1 := hfr.2
  obtain ⟨⟨a1, a2, -, a4, a5, -⟩, -⟩ := twelve_cuts_of_free D.hF D.hH D.h0F D.h0H D.hlastF
    D.hlastH D.hχ hsp hfcD (j := 1) (by omega) hnc0 hnc1 hncM1 hncM
  obtain ⟨⟨b1, b2, -, b4, b5, -⟩, -⟩ := twelve_cuts_of_free D.hF D.hH D.h0F D.h0H D.hlastF
    D.hlastH D.hχ hsp hfcD (j := span χ.D - 1) (by omega) hnc0 hncM1
    (by rw [show span χ.D - (span χ.D - 1) = 1 by omega]; exact hnc1) hncM
  obtain ⟨⟨d1, d2, -, d4, d5, -⟩, -⟩ := twelve_cuts_of_free D.hF D.hH D.h0F D.h0H D.hlastF
    D.hlastH D.hχ hsp hfcD (j := span χ.D) le_rfl hnc0 hncM
    (by rw [Nat.sub_self]; exact hnc0) hncM
  have cutsF : ∀ i, i ≤ span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1 ∨ i = span χ.D) →
      IsCut (Prof.properPaddedInverse P₁) (i * p) ∧
        IsCut (Prof.properPaddedInverse P₁) (i * p + (χ.ω.width + 1)) := by
    intro i hi hcase
    rw [← hLF]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨by rw [zero_mul]; exact Strip.isCut_zero' _, by rw [zero_mul, zero_add]; exact D.cF0⟩
    · exact ⟨a1, a2⟩
    · exact ⟨b1, b2⟩
    · exact ⟨d1, d2⟩
  have cutsG : ∀ i, i ≤ span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1 ∨ i = span χ.D) →
      IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p) ∧
        IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p + (χ.ω.width + 1)) := by
    intro i hi hcase
    rw [← hLF]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨by rw [zero_mul]; exact Strip.isCut_zero' _, by rw [zero_mul, zero_add]; exact D.cG0⟩
    · exact ⟨a4, a5⟩
    · exact ⟨b4, b5⟩
    · exact ⟨d4, d5⟩
  -- the plain corners of the source at the heads `1` and `M - 1`
  have hcP : Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := by
    have h := hrS (Fin.last χ.ω.width) (by simp; omega)
    rw [one_mul, ← hLF]
    exact h
  have hcM : Operators.blk (Prof.properPaddedInverse P₁) ((span χ.D - 1) * p)
      ((span χ.D - 1) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 := by
    have h := hrT (Fin.last χ.ω.width) (by simp; omega)
    have e1 : (span χ.D - 1) * p + (χ.ω.width + 1) + p = Prof.span P₁ + 1 := by
      have : span χ.D * p = (span χ.D - 1) * p + p := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    have hb := Operators.blk_antiT D.LF e1
    change Operators.blk (antiT D.LF) p p (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 at h
    rw [hb, antiT_apply, Fin.rev_last, Fin.rev_zero] at h
    rw [← hLF]
    exact h
  have hcorner : ∀ t, 1 ≤ t → t < span χ.D → (t = 1 ∨ t = span χ.D - 1) →
      Operators.blk (Prof.properPaddedInverse P₁) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 := by
    intro t ht1 htM hcase
    rcases hcase with rfl | rfl
    · exact hcP
    · exact hcM
  have hmaxP : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse P₁) (1 * p) d' := by
    intro d' h1 h2 hRS
    have h := hrS ⟨d', by omega⟩ h1
    apply hRS.2
    rw [one_mul, ← hLF]
    exact h
  have hmaxT : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (antiT (Prof.properPaddedInverse P₁)) (1 * p) d' := by
    intro d' h1 h2 hRS
    have h := hrT ⟨d', by omega⟩ h1
    apply hRS.2
    rw [one_mul, ← hLF]
    exact h
  have hFsrc : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) (Prof.properPaddedInverse P₁)
      D.CF D.IF := by rw [← hLF]; exact D.hF
  have hHmate : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) (castBoard P₂ hspan) D.CH D.IH := by
    rw [← hLH]; exact D.hH
  have cF : IsCut (Prof.properPaddedInverse P₁) (χ.ω.width + 1) := by rw [← hLF]; exact D.cF0
  have cFT : IsCut (antiT (Prof.properPaddedInverse P₁)) (χ.ω.width + 1) := by
    rw [← hLF]; exact D.cG0
  have cH : IsCut (castBoard P₂ hspan) (χ.ω.width + 1) := by rw [← hLH]; exact D.cH0
  have cHT : IsCut (antiT (castBoard P₂ hspan)) (χ.ω.width + 1) := by rw [← hLH]; exact D.cK0
  -- the cuts of the mate at the terminal window and at `0`
  have hwT : span χ.D * p + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by omega
  have cb : IsCut D.LH (span χ.D * p) := by rw [hLH]; exact cbM
  have cbw : IsCut D.LH (span χ.D * p + (χ.ω.width + 1)) := by
    rw [show span χ.D * p + (χ.ω.width + 1) = Prof.span P₁ + 1 by omega]; exact isCut_top _
  have hc1 : IsCut D.LH 0 := Strip.isCut_zero' D.LH
  have hc2 : IsCut D.LH (0 + (χ.ω.width + 1)) := by simpa using D.cH0
  have hc1T : IsCut (antiT D.LH) 0 := Strip.isCut_zero' (antiT D.LH)
  have hc2T : IsCut (antiT D.LH) (0 + (χ.ω.width + 1)) := by simpa using D.cK0
  obtain ⟨e, he, hweak⟩ := Windows.exists_sorted_weak_pairing D.hH
  obtain ⟨hL', h0', hlast'⟩ := board_antiT D.hH D.h0H D.hlastH
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span P₁ →
      ∃ Dk : DerL, IsVariation Dk (Prof.span P₁) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    fun k hk1 hkm => by
      obtain ⟨Dk, hD⟩ := Ribbon.exists_variation (Prof.span P₁) k hk1 hkm
      exact ⟨Dk, hD⟩
  -- the heads `M - 1` and `1` of the source have the same blocks
  have hF0 := Prof.isPaddedInverse_properPaddedInverse P₁
  obtain ⟨hF0', -, -⟩ := board_antiT hF0 (Prof.properPadded_zero_notMem P₁)
    (Prof.properPadded_last_notMem P₁)
  have hneq := source_heads_eq_loc ⟨hχ, hper⟩ hch P₁ 0 (SkewGluing.translate_zero).symm hw0'
    (J := span χ.D - 1)
    (fun i hi hc => ⟨(cutsF i hi.le (by omega)).1, (cutsF i hi.le (by omega)).2,
      (cutsG i hi.le (by omega)).1, (cutsG i hi.le (by omega)).2⟩) hcorner
  have hneutral : ∀ i, 1 ≤ i → i < span χ.D →
      (i = span χ.D - 1 ∨ i = 1 ∨ i = span χ.D - (span χ.D - 1) ∨ i = span χ.D - 1) →
      headLists (wordX P₁.cells) (wordY P₁.cells) p χ.ω.width i =
        headLists (wordX P₁.cells) (wordY P₁.cells) p χ.ω.width 1 := by
    intro i hi1 hiM hcase
    by_cases h : i = span χ.D - 1
    · exact hneq i hi1 hiM h
    · have : i = 1 := by omega
      rw [this]
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hwj : (span χ.D - 1) * p + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by
    have := hbd (span χ.D - 1) (by omega); omega
  have hw1 : 1 * p + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by
    have := hbd 1 (by omega); omega
  obtain ⟨s1, s2, s3, s4⟩ := head_sel_eq_loc P₁ (M := span χ.D) (p := p) (w := χ.ω.width)
    (j := span χ.D - 1) (j' := 1) hsp (by omega) (by omega) (by omega) le_rfl (by omega) hneutral
    hwj hw1
  have hbP := blk_eq_of_winSel hF0 hwj hw1 (cutsF (span χ.D - 1) (by omega) (by omega)).1
    (cutsF (span χ.D - 1) (by omega) (by omega)).2 (cutsF 1 (by omega) (by omega)).1
    (cutsF 1 (by omega) (by omega)).2 s1 s2
  have hbT := blk_eq_of_winSel hF0' hwj hw1 (cutsG (span χ.D - 1) (by omega) (by omega)).1
    (cutsG (span χ.D - 1) (by omega) (by omega)).2 (cutsG 1 (by omega) (by omega)).1
    (cutsG 1 (by omega) (by omega)).2 s4 s3
  have hrowT : ∀ y : Fin (χ.ω.width + 1), d < (y : ℕ) →
      Operators.blk (Prof.properPaddedInverse P₁) ((span χ.D - 1) * p) ((span χ.D - 1) * p)
        (χ.ω.width + 1) 0 y = 0 ∧
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) ((span χ.D - 1) * p)
        ((span χ.D - 1) * p) (χ.ω.width + 1) 0 y = 0 := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [congrFun (congrFun hbP 0) y, one_mul, ← hLF]; exact hrS y hy
    · rw [congrFun (congrFun hbT 0) y, one_mul, ← hLF]; exact hrT y hy
  -- the first rows of the terminal source heads
  have hterm := source_terminal_rows_vanish ⟨hχ, hper⟩ hch P₁ 0
    (SkewGluing.translate_zero).symm hFsrc eF heF hwF' (by omega) (by simpa using hjh) hjhR
    (fun t' ⟨j, hj, ht', hjs⟩ => by rw [ht']; exact cutsF j hj hjs)
    (fun t' ⟨j, hj, ht', hjs⟩ => by rw [ht']; exact cutsG j hj hjs) hrowT
    (fun d' h1 h2 => ⟨hmaxP d' h1 h2, hmaxT d' h1 h2⟩)
  -- the first rows of the terminal mate heads
  have hMw : span χ.D * p + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := hwT
  have hMtop : span χ.D * p + (χ.ω.width + 1) = Prof.span P₁ + 1 := by omega
  have ka : IsCut (antiT D.LH) (span χ.D * p) := isCut_antiT_of _
    (by rw [show Prof.span P₁ + 1 - span χ.D * p = χ.ω.width + 1 by omega]; exact D.cH0)
  have kaw : IsCut (antiT D.LH) (span χ.D * p + (χ.ω.width + 1)) := by
    rw [hMtop]; exact isCut_top _
  have fa : IsCut D.LF (span χ.D * p) := by
    rw [hLF]; exact (cutsF _ le_rfl (by omega)).1
  have faw : IsCut D.LF (span χ.D * p + (χ.ω.width + 1)) := by rw [hMtop]; exact isCut_top _
  have ga : IsCut (antiT D.LF) (span χ.D * p) := by
    rw [hLF]; exact (cutsG _ le_rfl (by omega)).1
  have gaw : IsCut (antiT D.LF) (span χ.D * p + (χ.ω.width + 1)) := by
    rw [hMtop]; exact isCut_top _
  obtain ⟨hrP', hrM'⟩ := mate_row0_vanish (a := span χ.D * p) (d := d) he hweak D.hH D.h0H
    D.hlastH heF hwF' D.hF D.h0F D.hlastF D.hχ hMw (Nat.mul_pos (by omega) (by omega)) cb cbw ka
    kaw fa faw ga gaw D.cH0 D.cK0 D.cF0 D.cG0 hvar
    (fun y hy => by have := (hterm y hy).1; rw [← hLF] at this; exact this)
    (fun y hy => by have := (hterm y hy).2; rw [← hLF] at this; exact this)
  have hTm : ∀ y : Fin (χ.ω.width + 1), d < (y : ℕ) →
      Operators.blk (projOp (Prof.span P₁) (antiT D.LH) jtSeries) (span χ.D * p) (span χ.D * p)
        (χ.ω.width + 1) 0 y = 0 := by
    intro y hy
    rw [blk_projOp_head (antiT D.LH) hMw ka kaw]
    exact gauged_row0_zero _ _ _ d (fun y' hy' => hrM' y' hy') y hy
  -- the adjoint relations
  have hU : constantCoeff (unitU (Prof.span P₁) D.LH jtSeries) = 1 :=
    Domino.constantCoeff_unitU D.hH D.h0H
  have hU' : constantCoeff (unitU (Prof.span P₁) (antiT D.LH) jtSeries) = 1 :=
    Domino.constantCoeff_unitU hL' h0'
  have hWc : constantCoeff (jtSeries * unitU (Prof.span P₁) (antiT D.LH) jtSeries *
      unitU (Prof.span P₁) D.LH jtSeries) ≠ 0 := by
    rw [map_mul, map_mul, constantCoeff_jtSeries, hU, hU']; simp
  have hWc' : constantCoeff (jtSeries * unitU (Prof.span P₁) D.LH jtSeries *
      unitU (Prof.span P₁) (antiT D.LH) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul, constantCoeff_jtSeries, hU, hU']; simp
  have hAT := blk_projOp_antiT_adj (w := χ.ω.width) (m := Prof.span P₁) (a := span χ.D * p) (a' := 0)
    (L := antiT D.LH) (by omega) ka kaw (by rw [antiT_antiT]; exact Strip.isCut_zero' _)
    (by rw [antiT_antiT]; simpa using D.cH0) (by rw [hU']; exact one_ne_zero)
    (by rw [antiT_antiT, hU]; exact one_ne_zero)
  simp only [antiT_antiT] at hAT
  have hA : ∀ x : Fin (χ.ω.width + 1), (x : ℕ) + d < χ.ω.width →
      Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) 0 0 (χ.ω.width + 1) x
        (Fin.last χ.ω.width) = 0 := fun x hx => lastCol_adj_below hWc _ _ hAT hTm x hx
  have hAm0 : ∀ j, Operators.blk (projOp (Prof.span P₁) (antiT D.LH) jtSeries) 0 0
      (χ.ω.width + 1) 0 j = 0 := fun j => proj_blk_first_row_zero hL' h0' hw0 D.cK0 j
  have hTP := blk_projOp_adj_antiT (w := χ.ω.width) (m := Prof.span P₁) (a := 0)
    (a' := span χ.D * p) (L := D.LH) (by omega) cb cbw ka kaw (Strip.isCut_zero' _)
    (by simpa using D.cK0) (by rw [hU]; exact one_ne_zero) (by rw [hU']; exact one_ne_zero)
  have hT : ∀ x : Fin (χ.ω.width + 1),
      Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (span χ.D * p) (span χ.D * p)
        (χ.ω.width + 1) x (Fin.last χ.ω.width) = 0 := fun x =>
    lastCol_adj_zero hWc' _ _ hTP hAm0 x
  -- the deviation of the first head
  have hBp := blk_projOp_head D.LH D.hws D.cH1 D.cH2
  have hB0 := blk_projOp_head D.LH hw0 hc1 hc2
  have hBm := blk_projOp_head (antiT D.LH) D.hws D.cK1 D.cK2
  obtain ⟨Y, hY⟩ := enter_of_data D
  obtain ⟨hY0, hp, -, -, hpolar⟩ := hY
  simp only [hBp, hBm, hB0] at hp hpolar
  obtain ⟨hrowP, hrowM⟩ := mate_row0_vanish he hweak D.hH D.h0H D.hlastH heF hwF' D.hF D.h0F
    D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0 D.cF0
    D.cG0 hvar hrS hrT
  have hz := proj_blk_first_row_zero D.hH D.h0H hw0 D.cH0
  rw [hB0] at hz
  obtain ⟨hvanA, -⟩ := gauged_vanishing_of_enter
    (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2)
    (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' D.hws D.cK1 D.cK2)
    (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2)
    ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) (jtSeries * unitU (Prof.span P₁) D.LH jtSeries)
    ((unitU (Prof.span P₁) (antiT D.LH) jtSeries)⁻¹)
    (jtSeries * unitU (Prof.span P₁) (antiT D.LH) jtSeries) d (by omega) hrowP hrowM Y hY0 hp
    hpolar hz
  have hdiff : Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) -
      Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) 0 0 (χ.ω.width + 1) =
      mulMat χ.ω.width ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) *
        (Operators.blk D.LH p p (χ.ω.width + 1) - Operators.blk D.LH 0 0 (χ.ω.width + 1)) *
        mulMat χ.ω.width (jtSeries * unitU (Prof.span P₁) D.LH jtSeries) := by
    rw [hBp, hB0, Matrix.mul_sub, Matrix.sub_mul]
  intro x hx
  have e1 : (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) -
      Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) 0 0 (χ.ω.width + 1)) x
      (Fin.last χ.ω.width) = 0 := by
    rw [hdiff]
    exact hvanA x (Fin.last χ.ω.width) (by simpa using hx)
  have e2 := hA x hx
  have e3 := hT x
  simp only [Matrix.sub_apply] at e1 ⊢
  linear_combination e1 + e2 - e3


end SkewRestorationClock.Cell
