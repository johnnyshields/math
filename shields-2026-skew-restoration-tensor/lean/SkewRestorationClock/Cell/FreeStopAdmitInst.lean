/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopAdmitInst.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopAdmit
import SkewRestorationClock.Cell.FreeStopWitness
import SkewRestorationClock.Cell.AdmissionWindows
import SkewRestorationClock.Cell.B20E

/-!
# `admission_of_profiles_none` at the `N = 20`b pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).  The cell `[9, 14]` of the mate of the `N = 20`b pair (`p = 3`, `w = 2`,
`b = 18`) admits a legal mark through `admission_of_profiles_none`: `EnterBoardData` for
`(b20Partner, b20Mate)` (`b20_enterBoardData`), the single-signature case `d = 1` with the mirror
window `15` (`b20_firstRowSingle`), `eq:free-first` for the first head (`b20_hfree`), the cuts of
the cell and the windows of the cell (`b20_windows`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino PowerSeries Matrix

local notation "PB" => Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
  jtSeries)
local notation "PM" => Operators.blk (projOp (Prof.span b20Mate)
  (antiT (Prof.properPaddedInverse b20Mate)) jtSeries)

/-- The series `W` of a transported board is that of the board. -/
theorem boardW_castBoard {n : ℕ} (P : Profile n) {m' : ℕ} (h : Prof.span P = m') :
    boardW m' (castBoard P h) jtSeries =
      boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries := by
  subst h; rfl

/-- **The single-signature case at the mate of the `N = 20`b pair**: `d = c = 1`, mirror window
`15`. -/
theorem b20_firstRowSingle (D : EnterBoardData (Prof.span b20Partner) 2 3)
    (hLH : D.LH = b20LH b20Mate_span_eq) : FirstRowSingle D := by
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
  refine ⟨15, 1, 1, hmws, by norm_num, by norm_num, ?_, ?_, fun k hk => hrzM k hk, ?_, ?_⟩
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

/-- **The cell of the `N = 20`b mate admits a legal mark, through `admission_of_profiles_none`.** -/
theorem b20Cell_admits_of_enter : AdmitsLegalMark 3 2 b20Cell.cells := by
  have hm := b20Mate_span_eq
  have hsp : Prof.span b20Partner = 20 := b20Partner_span
  obtain ⟨D, -, hLH⟩ := b20_enterBoardData
  obtain ⟨S, hW⟩ := b20_windows
  have hr := S.O₂.r_pos
  have hWA := hW 1 hr
  have hcell : S.cellOf 1 = (compProfile (S.O₂.flags.comp 0 hr)).cells := by
    simp [Windows.Setting.cellOf, hr]
  rw [hcell] at hWA
  have h9 : S.O₂.a 1 = 9 := by
    have hc := S.O₂.flags.comp 0 hr
    rw [S.O₂.e_eq 0 hr] at hc
    exact b20Mate_span5 _ hc
  have key : ∀ (a e : ℕ) (h : Ribbon.IsPosComp (profRows b20Mate, profCols b20Mate) a e), a = 9 →
      e = 14 → WindowsAgree 3 (compProfile h).cells b20Mate.cells →
      WindowsAgree 3 b20Cell.cells b20Mate.cells := by
    intro a e h ha he hw
    subst ha; subst he
    exact hw
  have he14 : S.O₂.e 0 = 14 := by rw [S.O₂.e_eq 0 hr, h9]
  have hWA' := key _ _ (S.O₂.flags.comp 0 hr) h9 he14 hWA
  have c3 : IsCut (Prof.properPaddedInverse b20Cell) 3 :=
    Strip.isCut_properPadded_generic b20Cell (by norm_num) (by rw [b20Cell_span]; norm_num)
      (by simpa using b20Cell_heights)
  have cb : IsCut D.LH 18 := by
    obtain ⟨-, -, -, c18, -⟩ := b20Mate_cuts
    rw [hLH]; exact n17_cast_cut b20Mate hm c18
  have hfree : ∀ x, rhoRow 2 (boardW (Prof.span b20Partner) D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) 3 3 (2 + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) 18 18 (2 + 1) *ᵥ x := by
    intro x hx
    have e : ∀ a l, Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) a a l =
        Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
          a a l := by
      intro a l; rw [hLH]; exact blk_projOp_cast b20Mate hm a l
    rw [e, e]
    refine b20_hfree x ?_
    have hb : boardW (Prof.span b20Partner) D.LH jtSeries = b20W := by
      rw [hLH]; exact boardW_castBoard b20Mate hm
    rwa [hb] at hx
  exact admission_of_profiles_none b20Partner b20Mate b20Cell (by rw [b20Mate_cols]; decide +kernel)
    hm (w := 2) (p := 3) (b := 18) (by norm_num) (by norm_num) (by norm_num) (by rw [hsp])
    (by rw [hsp]; norm_num) D hLH (Or.inr (Or.inr (Or.inl (b20_firstRowSingle D hLH)))) cb hfree
    b20Cell.isConnectedSkew_cells b20Cell_span c3 c3 hWA'

end SkewRestorationClock.Cell
