/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopB20Source.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopB20Stop
import SkewRestorationClock.Compensation.Comp2B20Inputs

/-!
# The source-side inputs of the `FirstRowStop` route at the `N = 20`b pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (the first-row signature calculation):
"there is either a single reciprocal monic there or the difference of two distinct reciprocal monics."

* `b20_source_hne`: the first-row entries at `d = 1` of the source heads at the window `3` differ in the
  two readings.  The plain entry is `L_{3,4} = 0` (the row `4` is not selected); the turned entry is
  `L_{16,17}`, which is nonzero because the row `L_{16,·}` has only the entries at `16` (not a row) and
  `17`, `18` (`18` is cut), so `L_{16,17} · h_1 = 1`.
* `b20_honce`: the counts of starts at the colors of span `1` between the mate heads at `3` and at `0`,
  from the equality of the start indicators at every position and every color (`b20_start_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Domino PowerSeries Matrix

theorem b20P_mem_col (x : Fin (Prof.span b20Partner + 1)) :
    x ∈ b20C ↔ (x : ℕ) ∈ profCols b20Partner := by
  rw [mem_profCols_iff]
  simp [Finset.mem_image, Fin.ext_iff]

theorem b20P_mem_row (x : Fin (Prof.span b20Partner + 1)) :
    x ∈ b20I ↔ (x : ℕ) ∈ profRows b20Partner := by
  rw [mem_profRows_iff]
  simp [Finset.mem_image, Fin.ext_iff]

/-- The plain entry `L_{3,4}` of the source board vanishes. -/
theorem b20P_L34 : b20L ⟨3, by rw [b20Partner_span]; norm_num⟩ ⟨4, by rw [b20Partner_span]; norm_num⟩
    = 0 := by
  refine (Prof.isPaddedInverse_properPaddedInverse b20Partner).col_eq_zero _ _ ?_
  rw [b20P_mem_row, b20Partner_rows]
  decide

/-- The entry `L_{16,17}` of the source board is nonzero. -/
theorem b20P_L1617 :
    b20L ⟨16, by rw [b20Partner_span]; norm_num⟩ ⟨17, by rw [b20Partner_span]; norm_num⟩ ≠ 0 := by
  intro h0
  have hsp : Prof.span b20Partner = 20 := b20Partner_span
  have h16 : (⟨16, by rw [hsp]; norm_num⟩ : Fin (Prof.span b20Partner + 1)) ∈ b20C := by
    rw [b20P_mem_col]
    show (16 : ℕ) ∈ profCols b20Partner
    rw [b20Partner_cols]; decide
  have key := (Prof.isPaddedInverse_properPaddedInverse b20Partner).left _ h16 _ h16
  rw [if_pos rfl] at key
  have hcut : IsCut b20L 18 := b20Partner_cuts.2.2.2.1
  have hz : ∑ i ∈ b20I, b20L ⟨16, by rw [hsp]; norm_num⟩ i *
      mulMat (Prof.span b20Partner) jtSeries i ⟨16, by rw [hsp]; norm_num⟩ = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiv : (i : ℕ) ≤ 20 := by
      have : (i : ℕ) < Prof.span b20Partner + 1 := i.2
      omega
    by_cases h1 : (i : ℕ) < 16
    · simp [mulMat_apply, show ¬ (16 ≤ (i : ℕ)) by omega]
    · by_cases h2 : (i : ℕ) = 16
      · exfalso
        rw [b20P_mem_row, b20Partner_rows] at hi
        have h2' : (i : ℕ) = 16 := h2
        rw [h2'] at hi
        revert hi; decide
      · by_cases h3 : (i : ℕ) = 17
        · have : i = ⟨17, by rw [hsp]; norm_num⟩ := Fin.ext h3
          rw [this, h0, zero_mul]
        · have h4 : 18 ≤ (i : ℕ) := by omega
          have hc := hcut 16 i (by norm_num) h4
          have e := ext_fin b20L ⟨16, by rw [hsp]; norm_num⟩ i
          rw [show b20L ⟨16, by rw [hsp]; norm_num⟩ i = 0 from e.symm.trans hc, zero_mul]
  rw [hz] at key
  exact zero_ne_one key

/-- **The first-row entries of the source heads at `d = 1` differ in the two readings.** -/
theorem b20_source_hne {eF : b20C ≃ b20I}
    (heF : ∀ c d : b20C, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
      (d : Fin (Prof.span b20Partner + 1)) →
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ) <
        ((eF d : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hwF : ∀ c : b20C, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ)) :
    (HeadBoard.ofWindow heF hwF (Prof.isPaddedInverse_properPaddedInverse b20Partner) b20_hws
        b20Partner_cuts.1 b20Partner_cuts.2.2.1).L 0 ⟨1, by omega⟩ ≠
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT (Prof.isPaddedInverse_properPaddedInverse b20Partner)
          (Prof.properPadded_zero_notMem b20Partner)
          (Prof.properPadded_last_notMem b20Partner)).1
        b20_hws b20Partner_cuts.2.2.2.2.1 b20Partner_cuts.2.2.2.2.2.2).L 0 ⟨1, by omega⟩ := by
  have hsp : Prof.span b20Partner = 20 := b20Partner_span
  have e1 : (HeadBoard.ofWindow heF hwF (Prof.isPaddedInverse_properPaddedInverse b20Partner)
        b20_hws b20Partner_cuts.1 b20Partner_cuts.2.2.1).L 0 ⟨1, by omega⟩ = 0 := by
    have := b20P_L34
    have e := ext_fin b20L ⟨3, by rw [hsp]; norm_num⟩ ⟨4, by rw [hsp]; norm_num⟩
    show Operators.blk b20L 3 3 (2 + 1) 0 ⟨1, by omega⟩ = 0
    simp only [Operators.blk, Matrix.of_apply, Fin.val_zero, Fin.val_mk, add_zero]
    rw [show (3 + 1 : ℕ) = 4 from rfl, e]; exact this
  rw [e1]
  symm
  have := b20P_L1617
  show Operators.blk (antiT b20L) 3 3 (2 + 1) 0 ⟨1, by omega⟩ ≠ 0
  simp only [Operators.blk, Matrix.of_apply, Fin.val_zero, Fin.val_mk, add_zero]
  rw [show (3 + 1 : ℕ) = 4 from rfl]
  intro hz
  apply this
  have e := ext_fin (antiT b20L) ⟨3, by rw [hsp]; norm_num⟩ ⟨4, by rw [hsp]; norm_num⟩
  have hz' : antiT b20L ⟨3, by rw [hsp]; norm_num⟩ ⟨4, by rw [hsp]; norm_num⟩ = 0 :=
    e.symm.trans hz
  rw [antiT_apply] at hz'
  have f1 : Fin.rev (⟨4, by rw [hsp]; norm_num⟩ : Fin (Prof.span b20Partner + 1)) =
      ⟨16, by rw [hsp]; norm_num⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
  have f2 : Fin.rev (⟨3, by rw [hsp]; norm_num⟩ : Fin (Prof.span b20Partner + 1)) =
      ⟨17, by rw [hsp]; norm_num⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
  rw [f1, f2] at hz'
  exact hz'

/-- **The source-side inputs of `firstRowStop_of_data` at the `N = 20`b pair**: a mate pairing, a source
pairing, the first-row vanishing above `d = 1` of the source heads, their distinctness at `1`, and the
counts of starts. -/
theorem b20_source_inputs (D : EnterBoardData (Prof.span b20Partner) 2 3)
    (hLF : D.LF = Prof.properPaddedInverse b20Partner) (hLH : D.LH = b20LH b20Mate_span_eq) :
    ∃ (e : D.CH ≃ D.IH)
      (he : ∀ c d : D.CH, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
        (d : Fin (Prof.span b20Partner + 1)) →
        ((e c : Fin (Prof.span b20Partner + 1)) : ℕ) < ((e d : Fin (Prof.span b20Partner + 1)) : ℕ))
      (hweak : ∀ c : D.CH, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
        ((e c : Fin (Prof.span b20Partner + 1)) : ℕ))
      (eF : D.CF ≃ D.IF)
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
        (d : Fin (Prof.span b20Partner + 1)) →
        ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ) <
          ((eF d : Fin (Prof.span b20Partner + 1)) : ℕ))
      (hwF : ∀ c : D.CF, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ)),
      (∀ y : Fin (2 + 1), 1 < (y : ℕ) →
        (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0) ∧
      (∀ y : Fin (2 + 1), 1 < (y : ℕ) →
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0) ∧
      ((HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 ⟨1, by omega⟩ ≠
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 ⟨1, by omega⟩) ∧
      (∀ E : PoleExp, (E.b : ℕ) = 1 →
        (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).start E.s 0 +
          (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
            (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).start E.s 0 = 1 →
        ∑ l ∈ Finset.range (2 + 1),
            (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s l =
          ∑ l ∈ Finset.range (2 + 1), (HeadBoard.ofWindow he hweak D.hH
            (by rw [b20Partner_span]; norm_num : 0 + (2 + 1) ≤ Prof.span b20Partner + 1)
            (Strip.isCut_zero' D.LH) (by simpa using D.cH0)).start E.s l ∧
          (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s 0 =
            (HeadBoard.ofWindow he hweak D.hH
              (by rw [b20Partner_span]; norm_num : 0 + (2 + 1) ≤ Prof.span b20Partner + 1)
              (Strip.isCut_zero' D.LH) (by simpa using D.cH0)).start E.s 0) := by
  have hm := b20Mate_span_eq
  have hw0 : 0 + (2 + 1) ≤ Prof.span b20Partner + 1 := by rw [b20Partner_span]; norm_num
  revert hLF hLH
  rcases D with ⟨LF, LH, CF, IF, CH, IH, hF, hH, h0F, h0H, hlastF, hlastH, hχ, hws, cF1, cF2, cF0,
    cG1, cG2, cG0, cH1, cH2, cH0, cK1, cK2, cK0, hIp, hCp, hIm, hCm, hs1⟩
  intro hLF hLH
  change LF = Prof.properPaddedInverse b20Partner at hLF
  change LH = b20LH hm at hLH
  subst hLF hLH
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse b20Partner)
  subst c1 c2
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwe := padded_col_le_row hH e he
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  refine ⟨e, he, hwe, eF, heF, hwF, b20_hrS heF hwF, b20_hrT heF hwF, b20_source_hne heF hwF, ?_⟩
  intro E _ _
  exact ⟨Finset.sum_congr rfl fun l _ => b20_start_eq hm hH he hwe hws hw0 cH1 cH2 _ _ E.hirr l,
    b20_start_eq hm hH he hwe hws hw0 cH1 cH2 _ _ E.hirr 0⟩

/-- **`firstRowStop_of_data` at the `N = 20`b pair**, every hypothesis discharged by a theorem. -/
theorem b20_firstRowStop_of_data (D : EnterBoardData (Prof.span b20Partner) 2 3)
    (hLF : D.LF = Prof.properPaddedInverse b20Partner) (hLH : D.LH = b20LH b20Mate_span_eq) :
    FirstRowStop D := by
  have hm := b20Mate_span_eq
  have hsp : Prof.span b20Partner = 20 := b20Partner_span
  have e : ∀ a l, Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) a a l =
      Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
        a a l := by
    intro a l; rw [hLH]; exact blk_projOp_cast b20Mate hm a l
  have eM : ∀ a l, Operators.blk (projOp (Prof.span b20Partner) (antiT D.LH) jtSeries) a a l =
      Operators.blk (projOp (Prof.span b20Mate)
        (antiT (Prof.properPaddedInverse b20Mate)) jtSeries) a a l := by
    intro a l; rw [hLH]; exact blk_projOp_cast_turn b20Mate hm a l
  have hb : boardW (Prof.span b20Partner) D.LH jtSeries = b20W := by
    rw [hLH]; exact boardW_castBoard b20Mate hm
  obtain ⟨O₂, -⟩ := b20Mate_profileOcc
  obtain ⟨K, CY, IY, hK⟩ := b20G_childBoard_exists O₂ O₂.r_pos
  obtain ⟨hp, -⟩ := b20_endHeadsOfData D hLH hK
  have cb : IsCut D.LH 18 := by
    obtain ⟨-, -, -, c18, -⟩ := b20Mate_cuts
    rw [hLH]; exact n17_cast_cut b20Mate hm c18
  obtain ⟨tc3, tc18⟩ := b20Mate_turn_corners
  obtain ⟨-, -, hcornerP⟩ := b20Mate_terminal_enter.choose_spec
  have hcP : Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
      jtSeries) 3 3 (2 + 1) 0 2 = 0 := by
    have := b20Mate_terminal_corner
    rw [show Fin.last 2 = 2 from rfl] at this hcornerP
    rw [hcornerP, this]
  have hcP18 := b20Mate_terminal_corner
  rw [show Fin.last 2 = 2 from rfl] at hcP18
  have hw0 : 0 + (2 + 1) ≤ Prof.span b20Partner + 1 := by rw [hsp]; norm_num
  obtain ⟨ee, he', hwe, eF, heF, hwF, hrS, hrT, hne, honce⟩ := b20_source_inputs D hLF hLH
  have hstop : StopAt D 1 := by
    obtain ⟨Y, hY⟩ := enter_of_data D
    have hYd := enterOut_eq_devOf D hY
    have hY0 : Y = 0 := by
      ext i j
      obtain ⟨hY0, hp', -⟩ := hY
      simp only [e] at hp'
      exact b20Mate_Y_zero Y hY0 hp' i j
    unfold StopAt
    rw [← hYd]; exact hY0
  refine firstRowStop_of_data D hw0 (b := 18) (d := 1) (c := 1) (by rw [hsp]) rfl le_rfl
    (by norm_num) (by norm_num) cb hp he' hwe heF hwF hrS hrT hne
    (fun x hx => by rw [e, e]; rw [hb] at hx; exact b20_hfree x hx)
    (fun x hx => by rw [eM, eM]; rw [hb] at hx; exact b20Mate_hfree_minus x hx)
    (by rw [e, e, show Fin.last 2 = 2 from rfl, hcP, hcP18])
    (by rw [eM, eM, show Fin.last 2 = 2 from rfl, tc3, tc18]) honce
    (hrun_of_stop_one D (by norm_num) hstop) ⟨1, le_rfl, hstop⟩

end SkewRestorationClock.Cell
