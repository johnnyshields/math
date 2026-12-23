/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/N17Unique.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.PairN17Incl
import SkewRestorationClock.Cell.PairN17Cuts
import SkewRestorationClock.Cell.N17First
import SkewRestorationClock.Operators.Tied2UniqueInclSrc
import SkewRestorationClock.Operators.SpanHeadIncl
import SkewRestorationClock.Operators.WindowProfile

/-!
# The initial inclusions at the first internal head of the `N = 17` pair, from the unique-end chain

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`).

`n17_incl_unique` is `Operators.incl_of_unique_end_window_src` at the source `n17Mate` and the mate
`n17Partner` (`m = 17`, `s = p = 3`, `w = 2`, `d = 1`): the two readings of the mate have the
initial inclusion at `s = 3`.  Produced here: the padded inverses of the two boards with `0 ∉ C`,
`last ∉ I`, `hχ` (`span_head_boards_chi` from `n17Schur`), the cuts of both boards and turns at `3`,
`6`, `3` (`PairN17Cuts`, transported along `span n17Partner = span n17Mate`), the source inclusions
(`PairN17Incl`), `hvar`, `hs1`, `0 < d ≤ w`.  Arguments: the first-row vanishing of the four heads
(`hrP`, `hrM`, `hrS`, `hrT`), the start indicators (`hst`), and the three entries of the projection
blocks (`hrd`, `hD0`, `hD1`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix Finset

theorem n17Partner_span_eq : Prof.span n17Partner = Prof.span n17Mate := by
  rw [n17Partner_span, n17Mate_span]

/-- The proper board of a profile, transported along `span P = m'`. -/
noncomputable def castBoard {n : ℕ} (P : Profile n) {m' : ℕ} (hm' : Prof.span P = m') :
    Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField :=
  hm' ▸ Prof.properPaddedInverse P

/-- The selection of a transported proper board has no column `0` and no row `last`. -/
theorem n17_cast_sel {n : ℕ} (P : Profile n) {m' : ℕ} (hm' : Prof.span P = m')
    {CH IH : Finset (Fin (m' + 1))}
    (h : IsPaddedInverse (mulMat m' jtSeries) (castBoard P hm') CH IH) :
    (0 : Fin (m' + 1)) ∉ CH ∧ Fin.last m' ∉ IH := by
  subst hm'
  obtain ⟨h1, h2⟩ := padded_sel_unique h (Prof.isPaddedInverse_properPaddedInverse P)
  subst h1 h2
  exact ⟨Prof.properPadded_zero_notMem P, Prof.properPadded_last_notMem P⟩

theorem n17_cast_cut {n : ℕ} (P : Profile n) {m' : ℕ} (hm' : Prof.span P = m') {d : ℕ}
    (h : IsCut (Prof.properPaddedInverse P) d) : IsCut (castBoard P hm') d := by
  subst hm'; exact h

theorem n17_cast_cutT {n : ℕ} (P : Profile n) {m' : ℕ} (hm' : Prof.span P = m') {d : ℕ}
    (h : IsCut (antiT (Prof.properPaddedInverse P)) d) : IsCut (antiT (castBoard P hm')) d := by
  subst hm'; exact h

theorem chi_of_profiles {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) :
    coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (castBoard PH hm) jtSeries) := by
  obtain ⟨-, -, -, -, -, -, h⟩ := span_head_boards_chi PF PH hS hm
  exact h

/-- The proper board of the partner, transported to the span of the mate. -/
noncomputable abbrev n17LH (hm : Prof.span n17Partner = Prof.span n17Mate) :
    Matrix (Fin (Prof.span n17Mate + 1)) (Fin (Prof.span n17Mate + 1)) LambdaField :=
  castBoard n17Partner hm

theorem n17_chi (hm : Prof.span n17Partner = Prof.span n17Mate) :
    coeff (Prof.span n17Mate) (valueV (Prof.span n17Mate) n17L jtSeries) =
    coeff (Prof.span n17Mate) (valueV (Prof.span n17Mate) (n17LH hm) jtSeries) :=
  chi_of_profiles n17Mate n17Partner n17Schur hm

theorem n17LH_cuts (hm : Prof.span n17Partner = Prof.span n17Mate) :
    IsCut (n17LH hm) 3 ∧ IsCut (n17LH hm) 6 ∧ IsCut (antiT (n17LH hm)) 3 ∧
    IsCut (antiT (n17LH hm)) 6 := by
  obtain ⟨c3, c6, -, t3, t6⟩ := n17Partner_cuts
  exact ⟨n17_cast_cut n17Partner hm c3, n17_cast_cut n17Partner hm c6,
    n17_cast_cutT n17Partner hm t3, n17_cast_cutT n17Partner hm t6⟩

theorem n17LH_sel (hm : Prof.span n17Partner = Prof.span n17Mate)
    {CH IH : Finset (Fin (Prof.span n17Mate + 1))}
    (h : IsPaddedInverse (mulMat (Prof.span n17Mate) jtSeries) (n17LH hm) CH IH) :
    (0 : Fin (Prof.span n17Mate + 1)) ∉ CH ∧ Fin.last (Prof.span n17Mate) ∉ IH :=
  n17_cast_sel n17Partner hm h

/-- **The initial inclusions of both readings of the mate `n17Partner` at the first internal
window `s = 3`**, with the source `n17Mate`. -/
theorem n17_incl_unique (hm : Prof.span n17Partner = Prof.span n17Mate)
    {CH IH : Finset (Fin (Prof.span n17Mate + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span n17Mate) jtSeries) (n17LH hm) CH IH)
    {e : CH ≃ IH}
    (he : ∀ c d : CH, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) < (d : Fin (Prof.span n17Mate + 1)) →
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ) < ((e d : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hweak : ∀ c : CH, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ))
    {eF : n17C ≃ n17I}
    (heF : ∀ c d : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) < (d : Fin (Prof.span n17Mate + 1)) →
      ((eF c : Fin (Prof.span n17Mate + 1)) : ℕ) < ((eF d : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hwF : ∀ c : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hrP : ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hH n17_hws
        (n17LH_cuts hm).1 (n17LH_cuts hm).2.1).L 0 y = 0)
    (hrM : ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hH (n17LH_sel hm hH).1 (n17LH_sel hm hH).2).1 n17_hws
        (n17LH_cuts hm).2.2.1 (n17LH_cuts hm).2.2.2).L 0 y = 0)
    (hrS : ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF (Prof.isPaddedInverse_properPaddedInverse n17Mate) n17_hws
        n17Mate_cuts.1 n17Mate_cuts.2.1).L 0 y = 0)
    (hrT : ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT (Prof.isPaddedInverse_properPaddedInverse n17Mate)
          (Prof.properPadded_zero_notMem n17Mate) (Prof.properPadded_last_notMem n17Mate)).1
        n17_hws n17Mate_cuts.2.2.2.1 n17Mate_cuts.2.2.2.2).L 0 y = 0)
    (hst : ∀ E : PoleExp, (E.b : ℕ) = 1 →
      ((HeadBoard.ofWindow heF hwF (Prof.isPaddedInverse_properPaddedInverse n17Mate) n17_hws
          n17Mate_cuts.1 n17Mate_cuts.2.1).start E.s 0 = 1 ∨
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT (Prof.isPaddedInverse_properPaddedInverse n17Mate)
            (Prof.properPadded_zero_notMem n17Mate) (Prof.properPadded_last_notMem n17Mate)).1
          n17_hws n17Mate_cuts.2.2.2.1 n17Mate_cuts.2.2.2.2).start E.s 0 = 1) → ∀ l,
      (HeadBoard.ofWindow he hweak hH n17_hws
        (n17LH_cuts hm).1 (n17LH_cuts hm).2.1).start E.s l =
        (HeadBoard.ofWindow he hweak hH n17_hw0 (isCut_zero (n17LH hm))
          (by simpa using (n17LH_cuts hm).1)).start E.s l)
    (hrd : (Operators.blk (projOp (Prof.span n17Mate) (n17LH hm) jtSeries) 3 3 (2 + 1) 0 -
      Operators.blk (projOp (Prof.span n17Mate) (antiT (n17LH hm)) jtSeries) 3 3 (2 + 1) 0)
        ⟨1, by omega⟩ ≠ 0)
    (hD0 : ∀ i : Fin (2 + 1), (i : ℕ) < 2 - 1 →
      (Operators.blk (projOp (Prof.span n17Mate) (n17LH hm) jtSeries) 3 3 (2 + 1) -
        Operators.blk (projOp (Prof.span n17Mate) (antiT (n17LH hm)) jtSeries) 3 3 (2 + 1))
        i (Fin.last 2) = 0)
    (hD1 : (Operators.blk (projOp (Prof.span n17Mate) (n17LH hm) jtSeries) 3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span n17Mate) (antiT (n17LH hm)) jtSeries) 3 3 (2 + 1))
        ⟨2 - 1, by omega⟩ (Fin.last 2) ≠ 0) :
    Incl 2 3 n17_hw0 n17_hws CH IH ∧
      Incl 2 3 n17_hw0 n17_hws (IH.map Fin.revPerm.toEmbedding) (CH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨h0H, hlH⟩ := n17LH_sel hm hH
  have hF := Prof.isPaddedInverse_properPaddedInverse n17Mate
  obtain ⟨hI1, hI2, hI3, hI4⟩ := n17Mate_incl n17C n17I hF 3 ⟨1, by norm_num, by decide +kernel, by norm_num⟩
    n17_hws
  exact incl_of_unique_end_window_src he hweak hH h0H hlH hF (Prof.properPadded_zero_notMem n17Mate)
    (Prof.properPadded_last_notMem n17Mate) (n17_chi hm) n17_hws
    n17Mate_cuts.1 n17Mate_cuts.2.1 n17Mate_cuts.1
    n17Mate_cuts.2.2.2.1 n17Mate_cuts.2.2.2.2 n17Mate_cuts.2.2.2.1
    (n17LH_cuts hm).1 (n17LH_cuts hm).2.1 (n17LH_cuts hm).1 (n17LH_cuts hm).2.2.1 (n17LH_cuts hm).2.2.2 (n17LH_cuts hm).2.2.1
    hI1 hI2 hI3 hI4 (by norm_num) (Ribbon.exists_variation (Prof.span n17Mate)) (by norm_num)
    (by norm_num) hrP hrM heF hwF hrS hrT hst hrd hD0 hD1

end SkewRestorationClock.Cell
