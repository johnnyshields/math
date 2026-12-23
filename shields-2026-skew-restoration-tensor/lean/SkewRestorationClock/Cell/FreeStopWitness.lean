/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopWitness.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopProfiles
import SkewRestorationClock.Cell.FreeStopPairInst
import SkewRestorationClock.Compensation.Comp2DiffGen
import SkewRestorationClock.Cell.N20bUnique

/-!
# The mirror first rows from the pivot, and `incl_mate_single` at the `N = 20`b mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): at the first internal head the first-row difference at `M - i` and the exact
order of `D e_w` for `D = B^+ - B^-` at `i` determine each other by adjunction.

* `mirror_cuts_of_data`: the cuts of the two boards at the mirror window follow from the cuts of
  `EnterBoardData` at `s` and `s + w + 1`.
* `mirror_rows_of_pivot`: if `D e_w` has order `c = w - d`, the first rows of `B^+_{s'}` and
  `B^-_{s'}` agree beyond `d`, and their entries at `d` differ by `-[z^c] D e_w`.
* `b20_enterBoardData`: `EnterBoardData` at the pair `(b20Partner, b20Mate)` (`w = 2`, `s = 3`).
* `b20Mate_incl_mate_single`: `incl_mate_single` at that pair, with the mirror first rows at the
  window `15` obtained from the pivot by `mirror_rows_of_pivot`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino PowerSeries Matrix

section Mirror

variable {m w s s' : ℕ}

/-- The cuts of both readings of the mate board at the mirror window. -/
theorem mirror_cuts_of_data (D : EnterBoardData m w s) (hmws : s + (w + 1) + s' = m + 1) :
    IsCut D.LH s' ∧ IsCut D.LH (s' + (w + 1)) ∧ IsCut (antiT D.LH) s' ∧
      IsCut (antiT D.LH) (s' + (w + 1)) := by
  have e1 : m + 1 - s' = s + (w + 1) := by omega
  have e2 : m + 1 - (s' + (w + 1)) = s := by omega
  refine ⟨?_, ?_, isCut_antiT_of D.LH (by rw [e1]; exact D.cH2),
    isCut_antiT_of D.LH (by rw [e2]; exact D.cH1)⟩
  · have := isCut_antiT_of (antiT D.LH) (d := s') (by rw [e1]; exact D.cK2)
    rwa [Operators.antiT_antiT] at this
  · have := isCut_antiT_of (antiT D.LH) (d := s' + (w + 1)) (by rw [e2]; exact D.cK1)
    rwa [Operators.antiT_antiT] at this

/-- **The mirror first rows from the pivot at `s`.** -/
theorem mirror_rows_of_pivot (D : EnterBoardData m w s) {d c : ℕ}
    (hmws : s + (w + 1) + s' = m + 1) (hcd : c + d = w)
    (hv : Vz ((Operators.blk (projOp m D.LH jtSeries) s s (w + 1) -
      Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1)) *ᵥ mono w w) c) :
    (∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m D.LH jtSeries) s' s' (w + 1) 0 k =
        Operators.blk (projOp m (antiT D.LH) jtSeries) s' s' (w + 1) 0 k) ∧
      Operators.blk (projOp m D.LH jtSeries) s' s' (w + 1) 0 ⟨d, by omega⟩ -
        Operators.blk (projOp m (antiT D.LH) jtSeries) s' s' (w + 1) 0 ⟨d, by omega⟩ =
      -((Operators.blk (projOp m D.LH jtSeries) s s (w + 1) -
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ := by
  obtain ⟨d1, d2, e1, e2⟩ := mirror_cuts_of_data D hmws
  have hmir := mirror_adj hmws D.hH D.h0H D.hlastH D.cH1 D.cH2 D.cK1 D.cK2 d1 d2 e1 e2
  have hW := constantCoeff_boardW_ne_zero D.hH D.h0H D.hlastH
  obtain ⟨hn, hd⟩ := adj_first_row_of_pivot hW
    (Operators.blk (projOp m D.LH jtSeries) s s (w + 1) -
      Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1)) hcd hv
  rw [hmir] at hn hd
  refine ⟨fun k hk => ?_, ?_⟩
  · have := hn k hk
    rw [Matrix.sub_apply] at this
    exact (sub_eq_zero.mp this).symm
  · rw [Matrix.sub_apply] at hd
    rw [← hd]; ring

end Mirror

local notation "PB" => Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
  jtSeries)
local notation "PM" => Operators.blk (projOp (Prof.span b20Mate)
  (antiT (Prof.properPaddedInverse b20Mate)) jtSeries)

/-- **`EnterBoardData` at the pair `(b20Partner, b20Mate)`** (`w = 2`, `s = 3`): source board the
proper board of the partner, mate board the proper board of the mate transported to the span of
the partner. -/
theorem b20_enterBoardData :
    ∃ D : EnterBoardData (Prof.span b20Partner) 2 3,
      D.LF = Prof.properPaddedInverse b20Partner ∧ D.LH = b20LH b20Mate_span_eq := by
  have hm := b20Mate_span_eq
  obtain ⟨c3, c4, c6, c18, t3, t5, t6⟩ := b20Partner_cuts
  obtain ⟨h3, h6, k3, k6⟩ := b20LH_cuts hm
  exact exists_enterBoardData_of_profiles b20Partner b20Mate b20Schur.symm hm b20_hws (by norm_num)
    c3 c6 c3 t3 t6 t3 h3 h6 h3 k3 k6 k3 (fun CF IF hF => b20Partner_incl CF IF hF 3
      ⟨1, by norm_num, by decide +kernel, by norm_num⟩ b20_hws)

/-- The corner of the plus head at `3` and of the minus head at `3` vanish, and the positive rows
of the minus head are the initial ones. -/
theorem b20Mate_D_pivot :
    Vz ((PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) *ᵥ mono 2 2) 1 ∧
      (PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ 0 := by
  obtain ⟨Y, hY0, hp, hmm, hcomm, hpolar⟩ := b20Mate_enter
  have hY := b20Mate_Y_zero Y hY0 hp
  obtain ⟨tc3, -⟩ := b20Mate_turn_corners
  have hcP : PB 3 3 (2 + 1) 0 2 = 0 := by
    obtain ⟨-, -, hcornerP⟩ := b20Mate_terminal_enter.choose_spec
    have := b20Mate_terminal_corner
    rw [show Fin.last 2 = 2 from rfl] at this hcornerP
    rw [hcornerP, this]
  have hrowM : ∀ i : Fin (2 + 1), i ≠ 0 → ∀ j, PM 3 3 (2 + 1) i j = PM 0 0 (2 + 1) i j := by
    intro i hi j
    have h := congrFun (congrFun hmm i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
      smul_eq_mul, coeffVec_one_eq_single, Pi.single_apply, hi, if_false, zero_mul, hY i j,
      mul_zero, add_zero] at h
    exact sub_eq_zero.mp h
  refine ⟨?_, ?_⟩
  · intro i hi
    have : i = 0 := by ext; simp; omega
    subst this
    rw [mulVec_mono _ le_rfl]
    show PB 3 3 (2 + 1) 0 2 - PM 3 3 (2 + 1) 0 2 = 0
    rw [hcP, tc3, sub_zero]
  · obtain ⟨-, hv⟩ := b20Mate_pivot
    have e1 : PB 3 3 (2 + 1) ⟨1, by omega⟩ ⟨2, by omega⟩ =
        PB 0 0 (2 + 1) ⟨1, by omega⟩ ⟨2, by omega⟩ :=
      b20Mate_row_eq _ (by simp [Fin.ext_iff]) _
    have e2 : PM 3 3 (2 + 1) ⟨1, by omega⟩ ⟨2, by omega⟩ =
        PM 0 0 (2 + 1) ⟨1, by omega⟩ ⟨2, by omega⟩ :=
      hrowM _ (by simp [Fin.ext_iff]) _
    have hne := b20Mate_hrd
    rw [mulVec_mono _ le_rfl, Matrix.sub_apply] at hv
    rw [Matrix.sub_apply, e1, e2]
    intro h
    apply hne
    have : PB 0 0 (2 + 1) ⟨1, by omega⟩ ⟨2, by omega⟩ -
        PM 0 0 (2 + 1) ⟨1, by omega⟩ ⟨2, by omega⟩ = 0 := h
    rw [this] at hv
    exact (neg_eq_zero.mp hv.symm)

/-- **`incl_mate_single` at the mate of the `N = 20`b pair**: `d = c = 1`, the mirror window is
`15`; the first rows of the heads at `15` are obtained from the pivot at `3`
(`mirror_rows_of_pivot`). -/
theorem b20Mate_incl_mate_single :
    ∃ D : EnterBoardData (Prof.span b20Partner) 2 3, D.LH = b20LH b20Mate_span_eq ∧
      Incl 2 3 (by rw [b20Partner_span]; norm_num) D.hws D.CH D.IH := by
  obtain ⟨D, -, hLH⟩ := b20_enterBoardData
  have hm := b20Mate_span_eq
  have hsp : Prof.span b20Partner = 20 := b20Partner_span
  have hP : ∀ a l, Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) a a l =
      Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries) a a l
      := by
    intro a l; rw [hLH]; exact blk_projOp_cast b20Mate hm a l
  have hM : ∀ a l, Operators.blk (projOp (Prof.span b20Partner) (antiT D.LH) jtSeries) a a l =
      Operators.blk (projOp (Prof.span b20Mate)
        (antiT (Prof.properPaddedInverse b20Mate)) jtSeries) a a l := by
    intro a l; rw [hLH]; exact blk_projOp_cast_turn b20Mate hm a l
  refine ⟨D, hLH, ?_⟩
  have hmws : 3 + (2 + 1) + 15 = Prof.span b20Partner + 1 := by rw [hsp]
  obtain ⟨hv0, hv1⟩ := b20Mate_D_pivot
  have hv0' : Vz ((Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) 3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span b20Partner) (antiT D.LH) jtSeries) 3 3 (2 + 1)) *ᵥ
      mono 2 2) 1 := by
    rw [hP, hM]; exact hv0
  have hv1' : ((Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) 3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span b20Partner) (antiT D.LH) jtSeries) 3 3 (2 + 1)) *ᵥ
      mono 2 2) ⟨1, by omega⟩ ≠ 0 := by
    rw [mulVec_mono _ le_rfl, hP, hM]; exact hv1
  obtain ⟨hrzM, hrdM⟩ := mirror_rows_of_pivot (s' := 15) (d := 1) (c := 1) D hmws (by norm_num) hv0'
  obtain ⟨tc3, -⟩ := b20Mate_turn_corners
  have hcP : PB 3 3 (2 + 1) 0 2 = 0 := by
    obtain ⟨-, -, hcornerP⟩ := b20Mate_terminal_enter.choose_spec
    have := b20Mate_terminal_corner
    rw [show Fin.last 2 = 2 from rfl] at this hcornerP
    rw [hcornerP, this]
  refine incl_mate_single (s' := 15) (d := 1) (c := 1) D _ hmws (by norm_num) (by norm_num) ?_ ?_
    (fun k hk => hrzM k hk) ?_ ?_
  · intro k hk
    have : k = 2 := by ext; simp; omega
    subst this
    rw [hP, hM]
    show PB 3 3 (2 + 1) 0 2 = PM 3 3 (2 + 1) 0 2
    rw [hcP, tc3]
  · rw [hP, hM]; exact sub_ne_zero.mp (by simpa using b20Mate_hrd)
  · intro h
    rw [h, sub_self] at hrdM
    exact hv1' (neg_eq_zero.mp hrdM.symm)
  · intro Y hY i j _
    obtain ⟨hY0, hp, -⟩ := hY
    simp only [hP] at hp
    exact b20Mate_Y_zero Y hY0 hp i j

end SkewRestorationClock.Cell
