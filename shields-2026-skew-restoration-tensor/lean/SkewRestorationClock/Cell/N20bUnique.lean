/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/N20bUnique.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.PairN20bOcc
import SkewRestorationClock.Cell.N17Unique

/-!
# The initial inclusions at the first internal head of the `N = 20` pair with a cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`).

`b20_incl_unique` is `Operators.incl_of_unique_end_window_src` at the source `b20Partner` and the mate
`b20Mate` (`m = 20`, `s = p = 3`, `w = 2`, `d = 1`), as `n17_incl_unique` is at the `N = 17` pair.
Produced here: the padded inverses with `0 ∉ C`, `last ∉ I`, `hχ` (`b20Schur`), the cuts of both
boards and their turns at `3`, `6`, `3` (`PairN20b`), the source inclusions (`chart_source_incl` for the
chart `(b20OuterP, pairMark)`), `hvar`, `hs1`, `0 < d ≤ w`.  Arguments: the first-row vanishing of the
four heads, the start indicators, and the three entries of the projection blocks.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Strip
  PowerSeries Matrix Finset

abbrev b20C : Finset (Fin (Prof.span b20Partner + 1)) := Finset.univ.image (Prof.properCol b20Partner)
abbrev b20I : Finset (Fin (Prof.span b20Partner + 1)) := Finset.univ.image (Prof.properRow b20Partner)
noncomputable abbrev b20L :
    Matrix (Fin (Prof.span b20Partner + 1)) (Fin (Prof.span b20Partner + 1)) LambdaField :=
  Prof.properPaddedInverse b20Partner

theorem b20_hws : 3 + (2 + 1) ≤ Prof.span b20Partner + 1 := by rw [b20Partner_span]; norm_num
theorem b20_hw0 : 0 + (2 + 1) ≤ Prof.span b20Partner + 1 := by rw [b20Partner_span]; norm_num

theorem b20Mate_span_eq : Prof.span b20Mate = Prof.span b20Partner := by
  rw [b20Mate_span, b20Partner_span]

/-- The chart of the partner. -/
def b20ChartP : Chart := ⟨b20OuterP, pairMark⟩

theorem b20ChartP_proper : IsProperLegalOfPitch b20ChartP 3 :=
  ⟨⟨b20OuterP_connected, by decide +kernel, by decide +kernel, pairMark_legal⟩, by
    show pairMark.period = ((3 : ℕ) : ℤ)
    exact pairMark_period⟩

theorem b20Partner_chartOf : b20ChartP.IsChartOf b20Partner.cells :=
  ⟨(5, 7), by unfold b20ChartP Chart.parent; decide +kernel⟩

/-- **The source inclusions at the internal windows of the partner.** -/
theorem b20Partner_incl :
    ∀ CF IF : Finset (Fin (Prof.span b20Partner + 1)),
      IsPaddedInverse (mulMat (Prof.span b20Partner) jtSeries)
        (Prof.properPaddedInverse b20Partner) CF IF →
      ∀ t, (∃ j, 1 ≤ j ∧ j < span b20OuterP ∧ t = j * 3) →
        ∀ hws : t + (2 + 1) ≤ Prof.span b20Partner + 1, InclAt CF IF t 2 hws :=
  chart_source_incl b20ChartP_proper b20Partner_chartOf b20Partner 0 (by rw [translate_zero])

/-- The proper board of the mate, transported to the span of the partner. -/
noncomputable abbrev b20LH (hm : Prof.span b20Mate = Prof.span b20Partner) :
    Matrix (Fin (Prof.span b20Partner + 1)) (Fin (Prof.span b20Partner + 1)) LambdaField :=
  castBoard b20Mate hm

theorem b20_chi (hm : Prof.span b20Mate = Prof.span b20Partner) :
    coeff (Prof.span b20Partner) (valueV (Prof.span b20Partner) b20L jtSeries) =
    coeff (Prof.span b20Partner) (valueV (Prof.span b20Partner) (b20LH hm) jtSeries) :=
  chi_of_profiles b20Partner b20Mate b20Schur.symm hm

theorem b20LH_cuts (hm : Prof.span b20Mate = Prof.span b20Partner) :
    IsCut (b20LH hm) 3 ∧ IsCut (b20LH hm) 6 ∧ IsCut (antiT (b20LH hm)) 3 ∧
    IsCut (antiT (b20LH hm)) 6 := by
  obtain ⟨c3, -, c6, -, t3, -, t6⟩ := b20Mate_cuts
  exact ⟨n17_cast_cut b20Mate hm c3, n17_cast_cut b20Mate hm c6,
    n17_cast_cutT b20Mate hm t3, n17_cast_cutT b20Mate hm t6⟩

theorem b20LH_sel (hm : Prof.span b20Mate = Prof.span b20Partner)
    {CH IH : Finset (Fin (Prof.span b20Partner + 1))}
    (h : IsPaddedInverse (mulMat (Prof.span b20Partner) jtSeries) (b20LH hm) CH IH) :
    (0 : Fin (Prof.span b20Partner + 1)) ∉ CH ∧ Fin.last (Prof.span b20Partner) ∉ IH :=
  n17_cast_sel b20Mate hm h

/-- **The initial inclusions of both readings of the mate `b20Mate` at the first internal
window `s = 3`**, with the source `b20Partner`. -/
theorem b20_incl_unique (hm : Prof.span b20Mate = Prof.span b20Partner)
    {CH IH : Finset (Fin (Prof.span b20Partner + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span b20Partner) jtSeries) (b20LH hm) CH IH)
    {e : CH ≃ IH}
    (he : ∀ c d : CH, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) < (d : Fin (Prof.span b20Partner + 1)) →
      ((e c : Fin (Prof.span b20Partner + 1)) : ℕ) < ((e d : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hweak : ∀ c : CH, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span b20Partner + 1)) : ℕ))
    {eF : b20C ≃ b20I}
    (heF : ∀ c d : b20C, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) < (d : Fin (Prof.span b20Partner + 1)) →
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ) < ((eF d : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hwF : ∀ c : b20C, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hrP : ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hH b20_hws
        (b20LH_cuts hm).1 (b20LH_cuts hm).2.1).L 0 y = 0)
    (hrM : ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hH (b20LH_sel hm hH).1 (b20LH_sel hm hH).2).1 b20_hws
        (b20LH_cuts hm).2.2.1 (b20LH_cuts hm).2.2.2).L 0 y = 0)
    (hrS : ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF (Prof.isPaddedInverse_properPaddedInverse b20Partner) b20_hws
        b20Partner_cuts.1 b20Partner_cuts.2.2.1).L 0 y = 0)
    (hrT : ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT (Prof.isPaddedInverse_properPaddedInverse b20Partner)
          (Prof.properPadded_zero_notMem b20Partner) (Prof.properPadded_last_notMem b20Partner)).1
        b20_hws b20Partner_cuts.2.2.2.2.1 b20Partner_cuts.2.2.2.2.2.2).L 0 y = 0)
    (hst : ∀ E : PoleExp, (E.b : ℕ) = 1 →
      ((HeadBoard.ofWindow heF hwF (Prof.isPaddedInverse_properPaddedInverse b20Partner) b20_hws
          b20Partner_cuts.1 b20Partner_cuts.2.2.1).start E.s 0 = 1 ∨
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT (Prof.isPaddedInverse_properPaddedInverse b20Partner)
            (Prof.properPadded_zero_notMem b20Partner) (Prof.properPadded_last_notMem b20Partner)).1
          b20_hws b20Partner_cuts.2.2.2.2.1 b20Partner_cuts.2.2.2.2.2.2).start E.s 0 = 1) → ∀ l,
      (HeadBoard.ofWindow he hweak hH b20_hws
        (b20LH_cuts hm).1 (b20LH_cuts hm).2.1).start E.s l =
        (HeadBoard.ofWindow he hweak hH b20_hw0 (isCut_zero (b20LH hm))
          (by simpa using (b20LH_cuts hm).1)).start E.s l)
    (hrd : (Operators.blk (projOp (Prof.span b20Partner) (b20LH hm) jtSeries) 3 3 (2 + 1) 0 -
      Operators.blk (projOp (Prof.span b20Partner) (antiT (b20LH hm)) jtSeries) 3 3 (2 + 1) 0)
        ⟨1, by omega⟩ ≠ 0)
    (hD0 : ∀ i : Fin (2 + 1), (i : ℕ) < 2 - 1 →
      (Operators.blk (projOp (Prof.span b20Partner) (b20LH hm) jtSeries) 3 3 (2 + 1) -
        Operators.blk (projOp (Prof.span b20Partner) (antiT (b20LH hm)) jtSeries) 3 3 (2 + 1))
        i (Fin.last 2) = 0)
    (hD1 : (Operators.blk (projOp (Prof.span b20Partner) (b20LH hm) jtSeries) 3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span b20Partner) (antiT (b20LH hm)) jtSeries) 3 3 (2 + 1))
        ⟨2 - 1, by omega⟩ (Fin.last 2) ≠ 0) :
    Incl 2 3 b20_hw0 b20_hws CH IH ∧
      Incl 2 3 b20_hw0 b20_hws (IH.map Fin.revPerm.toEmbedding) (CH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨h0H, hlH⟩ := b20LH_sel hm hH
  have hF := Prof.isPaddedInverse_properPaddedInverse b20Partner
  obtain ⟨hI1, hI2, hI3, hI4⟩ := b20Partner_incl b20C b20I hF 3 ⟨1, by norm_num, by decide +kernel, by norm_num⟩
    b20_hws
  exact incl_of_unique_end_window_src he hweak hH h0H hlH hF (Prof.properPadded_zero_notMem b20Partner)
    (Prof.properPadded_last_notMem b20Partner) (b20_chi hm) b20_hws
    b20Partner_cuts.1 b20Partner_cuts.2.2.1 b20Partner_cuts.1
    b20Partner_cuts.2.2.2.2.1 b20Partner_cuts.2.2.2.2.2.2 b20Partner_cuts.2.2.2.2.1
    (b20LH_cuts hm).1 (b20LH_cuts hm).2.1 (b20LH_cuts hm).1 (b20LH_cuts hm).2.2.1 (b20LH_cuts hm).2.2.2 (b20LH_cuts hm).2.2.1
    hI1 hI2 hI3 hI4 (by norm_num) (Ribbon.exists_variation (Prof.span b20Partner)) (by norm_num)
    (by norm_num) hrP hrM heF hwF hrS hrT hst hrd hD0 hD1

end SkewRestorationClock.Cell
