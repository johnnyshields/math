/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopPairInst.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopPair
import SkewRestorationClock.Cell.B20Y
import SkewRestorationClock.Cell.B20Pivot
import SkewRestorationClock.Cell.N20bEnter
import SkewRestorationClock.Compensation.Comp2B20Regular

/-!
# `incl_of_enterOut_pivot` at the mate of the `N = 20`b pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, a single greatest signature `d = 1 < w = 2`).  Every hypothesis of
`incl_of_enterOut_pivot` is discharged at `b20Mate` (`p = 3`, `w = 2`, window `s = 3`,
`c = d = 1`): the output of `lem:enter` (`b20Mate_enter`), the first rows of `B^+ - B^-` (the two
corners vanish, `r_1 != 0`), the exact order of `D e_w` for `D = B^+ - B^-` from `eq:pivot`
(`b20Mate_pivot`) and `Y = 0`, and the `d`-diagonal (`Y = 0`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino PowerSeries Matrix

local notation "PB" => Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
  jtSeries)
local notation "PM" => Operators.blk (projOp (Prof.span b20Mate)
  (antiT (Prof.properPaddedInverse b20Mate)) jtSeries)

/-- **The initial inclusion at the first internal head of `b20Mate`**, through the single-signature
branch of the first-row argument. -/
theorem b20Mate_incl_of_pivot :
    Incl 2 3 b20F_hw0 b20F_hws (Finset.univ.image (Prof.properCol b20Mate))
      (Finset.univ.image (Prof.properRow b20Mate)) := by
  obtain ⟨Y, hY0, hp, hmm, hcomm, hpolar⟩ := b20Mate_enter
  have hY := b20Mate_Y_zero Y hY0 hp
  have hY' : EnterOut (Prof.span b20Mate) 2 3 (Prof.properPaddedInverse b20Mate) Y :=
    ⟨hY0, hp, hmm, hcomm, hpolar⟩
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
  refine incl_of_enterOut_pivot (Prof.isPaddedInverse_properPaddedInverse b20Mate)
    (Prof.properPadded_zero_notMem b20Mate) b20F_hw0 b20F_hws (by simpa using b20F_cuts.1)
    b20F_cuts.1 b20F_cuts.2.1 hY' (d := 1) (c := 1) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    (fun i j _ => hY i j)
  · intro k hk
    have : k = 2 := by ext; simp; omega
    subst this
    show PB 3 3 (2 + 1) 0 2 = PM 3 3 (2 + 1) 0 2
    rw [hcP, tc3]
  · exact sub_ne_zero.mp (by simpa using b20Mate_hrd)
  · intro i hi
    have : i = 0 := by ext; simp; omega
    subst this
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
    show (PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ 0
    rw [Matrix.sub_apply, e1, e2]
    intro h
    apply hne
    have : PB 0 0 (2 + 1) ⟨1, by omega⟩ ⟨2, by omega⟩ -
        PM 0 0 (2 + 1) ⟨1, by omega⟩ ⟨2, by omega⟩ = 0 := h
    rw [show (⟨2, by omega⟩ : Fin 3) = ⟨2, by omega⟩ from rfl] at hv
    rw [this] at hv
    exact (neg_eq_zero.mp hv.symm)

/-- **Star duality for the difference of the readings at `b20Mate`**: the windows `3` and
`15 = 20 + 1 - 3 - (2 + 1)`. -/
theorem b20Mate_mirror_adj :
    adj (Operators.gram 2 (boardW (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries))
        (PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) = PM 15 15 (2 + 1) - PB 15 15 (2 + 1) := by
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  have c3 := b20F_cuts.1
  have c6 := b20F_cuts.2.1
  have k3 := b20F_cuts.2.2.2.1
  have k6 := b20F_cuts.2.2.2.2
  have c15 := b20Mate_cut15
  have c18 := b20F_cuts.2.2.1
  have q15 : Prof.span b20Mate + 1 - 15 = 6 := by rw [hsp]
  have q18 : Prof.span b20Mate + 1 - (15 + (2 + 1)) = 3 := by rw [hsp]
  have e15 : IsCut (antiT (Prof.properPaddedInverse b20Mate)) 15 :=
    isCut_antiT_of _ (by rw [q15]; exact c6)
  have e18 : IsCut (antiT (Prof.properPaddedInverse b20Mate)) (15 + (2 + 1)) :=
    isCut_antiT_of _ (by rw [q18]; exact c3)
  exact mirror_adj (s := 3) (s' := 15) (by rw [hsp])
    (Prof.isPaddedInverse_properPaddedInverse b20Mate)
    (Prof.properPadded_zero_notMem b20Mate) (Prof.properPadded_last_notMem b20Mate) c3 c6 k3 k6
    c15 (by simpa using c18) e15 e18

end SkewRestorationClock.Cell
