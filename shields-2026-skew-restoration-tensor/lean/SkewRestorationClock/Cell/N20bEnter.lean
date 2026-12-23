/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/N20bEnter.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.N20bFirst
import SkewRestorationClock.Compensation.Comp2B20Diff

/-!
# The output of `lem:enter` and the first-row facts at the first internal head of the `N = 20` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`) and «The whole cell and the first internal head» (`lem:enter`).

At the mate `b20Mate` (`p = 3`, `w = 2`, span `20`, window `s = 3`):

* `b20Mate_enter`: `Operators.lem_enter_mate` for the source `b20Partner` (inclusions of
  `b20Partner_incl`, `hχ` of `b20_chi`, the cuts of the four boards), stated for the heads of the
  mate board itself: the deviation `Y` with `Y_0 = 0`, `B^± - A^± = e f_± ± Y` (`hp`, `hm`),
  `eq:comm` and `eq:polar`;
* `b20Mate_hAp`, `b20Mate_hAm`: the initial heads of both readings have zero first row;
* `b20Mate_hrowP`, `b20Mate_hrowM`: the bare first rows of the heads at `3` vanish above `d = 1`
  (the corner `L[3, 5] = 0` of both readings);
* `b20Mate_hrd`: `r_1 ≠ 0`, the first row of `B^+ - B^-` at `3`.

`b20Mate_firstHeadBetween_of_enter` inherits the count hypotheses of `firstHeadBetween_single`,
which are asked over every `PoleExp` and are unsatisfiable (`Cell.hPc_unsat`,
`Cell.not_forall_start_one`); it is vacuous as stated.  The repaired form is
`Cell.firstHeadBetween_single_occ` (`Cell.b20Mate_firstHeadBetween_occ`).


It witnesses `lem:enter` at `s = 3` and the first-row facts at the pair. The conclusion of the
first-head argument at `b20Mate` is `b20Mate_firstHeadBetween_direct` (`N20bFirstDirect`), by
computation; the hypotheses of the consumers are what an instance tests.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino PowerSeries Matrix Finset

theorem b20_castPadded (hm : Prof.span b20Mate = Prof.span b20Partner) :
    ∃ CH IH : Finset (Fin (Prof.span b20Partner + 1)),
      IsPaddedInverse (mulMat (Prof.span b20Partner) jtSeries) (b20LH hm) CH IH := by
  have key : ∀ (m' : ℕ) (h : Prof.span b20Mate = m'), ∃ CH IH : Finset (Fin (m' + 1)),
      IsPaddedInverse (mulMat m' jtSeries) (castBoard b20Mate h) CH IH := by
    intro m' h
    subst h
    exact ⟨_, _, Prof.isPaddedInverse_properPaddedInverse b20Mate⟩
  exact key _ hm

local notation "PB" => Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
  jtSeries)
local notation "PM" => Operators.blk (projOp (Prof.span b20Mate)
  (antiT (Prof.properPaddedInverse b20Mate)) jtSeries)

/-- **`lem:enter` at the first internal window of the mate** (the heads of the mate board). -/
theorem b20Mate_enter :
    ∃ Y : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField, (∀ j, Y 0 j = 0) ∧
      PB 3 3 (2 + 1) - PB 0 0 (2 + 1) =
        Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 3 3 (2 + 1) 0) +
          (1 : LambdaField) • Y ∧
      PM 3 3 (2 + 1) - PM 0 0 (2 + 1) =
        Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PM 3 3 (2 + 1) 0) +
          (-1 : LambdaField) • Y ∧
      (∀ u x : LambdaField⟦X⟧,
        ((PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) * mulMat 2 (act Y x) -
            mulMat 2 (act Y x) * (PB 3 3 (2 + 1) - PM 3 3 (2 + 1))) *ᵥ coeffVec 2 u =
          ((PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) * mulMat 2 (act Y u) -
            mulMat 2 (act Y u) * (PB 3 3 (2 + 1) - PM 3 3 (2 + 1))) *ᵥ coeffVec 2 x) ∧
      ∀ u x : LambdaField⟦X⟧, 2 * Matrix.trace (mulMat 2 u * Y * mulMat 2 x * Y) =
        Matrix.trace ((mulMat 2 x * mulMat 2 (act (PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) u) +
            mulMat 2 u * mulMat 2 (act (PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) x)) * Y) -
          fapp (PB 3 3 (2 + 1) 0 - PM 3 3 (2 + 1) 0) (x * act Y u) := by
  have hm := b20Mate_span_eq
  obtain ⟨CH, IH, hH⟩ := b20_castPadded hm
  obtain ⟨h0H, hlH⟩ := b20LH_sel hm hH
  have hF := Prof.isPaddedInverse_properPaddedInverse b20Partner
  obtain ⟨hI1, hI2, hI3, hI4⟩ := b20Partner_incl b20C b20I hF 3
    ⟨1, by norm_num, by decide +kernel, by norm_num⟩ b20_hws
  obtain ⟨Y, hY0, hp, hmm, hcomm, hpolar⟩ := lem_enter_mate hF hH
    (Prof.properPadded_zero_notMem b20Partner) h0H (Prof.properPadded_last_notMem b20Partner) hlH
    (b20_chi hm) b20_hws b20Partner_cuts.1 b20Partner_cuts.2.2.1 b20Partner_cuts.1
    b20Partner_cuts.2.2.2.2.1 b20Partner_cuts.2.2.2.2.2.2 b20Partner_cuts.2.2.2.2.1
    (b20LH_cuts hm).1 (b20LH_cuts hm).2.1 (b20LH_cuts hm).1 (b20LH_cuts hm).2.2.1
    (b20LH_cuts hm).2.2.2 (b20LH_cuts hm).2.2.1 hI1 hI2 hI3 hI4 (by norm_num)
    (Ribbon.exists_variation (Prof.span b20Partner))
  refine ⟨Y, hY0, ?_, ?_, ?_, ?_⟩
  · simpa only [blk_projOp_cast b20Mate hm] using hp
  · simpa only [blk_projOp_cast b20Mate hm, blk_projOp_cast_turn b20Mate hm] using hmm
  · simpa only [blk_projOp_cast b20Mate hm, blk_projOp_cast_turn b20Mate hm] using hcomm
  · simpa only [blk_projOp_cast b20Mate hm, blk_projOp_cast_turn b20Mate hm] using hpolar

/-- The initial head of the plus reading has zero first row. -/
theorem b20Mate_hAp : ∀ j, PB 0 0 (2 + 1) 0 j = 0 := fun j =>
  proj_blk_first_row_zero (Prof.isPaddedInverse_properPaddedInverse b20Mate)
    (Prof.properPadded_zero_notMem b20Mate) b20F_hw0 (by simpa using b20F_cuts.1) j

/-- The initial head of the minus reading has zero first row. -/
theorem b20Mate_hAm : ∀ j, PM 0 0 (2 + 1) 0 j = 0 := fun j =>
  proj_blk_first_row_zero b20Mate_turn_inv b20Mate_turn_zero b20F_hw0
    (by simpa using b20F_cuts.2.2.2.1) j

/-- The bare first row of the head of the plus reading at `3` vanishes above `d = 1`. -/
theorem b20Mate_hrowP {e : b20C' ≃ b20I'}
    (he : ∀ c d : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) <
      (d : Fin (Prof.span b20Mate + 1)) →
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((e d : Fin (Prof.span b20Mate + 1)) : ℕ))
    (hweak : ∀ c : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ)) :
    ∀ y : Fin (2 + 1), 1 < (y : ℕ) → (b20HP he hweak).L 0 y = 0 := by
  intro y hy
  have : y = Fin.last 2 := by ext; simp; omega
  subst this
  exact b20Mate_corner_zero.1

/-- The bare first row of the head of the minus reading at `3` vanishes above `d = 1`. -/
theorem b20Mate_hrowM
    {eM : b20I'.map Fin.revPerm.toEmbedding ≃ b20C'.map Fin.revPerm.toEmbedding}
    (heM : ∀ c d : b20I'.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span b20Mate + 1)) : ℕ) < (d : Fin (Prof.span b20Mate + 1)) →
      ((eM c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((eM d : Fin (Prof.span b20Mate + 1)) : ℕ))
    (hweakM : ∀ c : b20I'.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span b20Mate + 1)) : ℕ) ≤ ((eM c : Fin (Prof.span b20Mate + 1)) : ℕ)) :
    ∀ y : Fin (2 + 1), 1 < (y : ℕ) → (b20HM heM hweakM).L 0 y = 0 := by
  intro y hy
  have : y = Fin.last 2 := by ext; simp; omega
  subst this
  exact b20Mate_corner_zero.2

/-- `r_1 ≠ 0`: the first row of `B^+ - B^-` at `3` has a nonzero entry at `d = 1`. -/
theorem b20Mate_hrd : PB 3 3 (2 + 1) 0 ⟨1, by omega⟩ - PM 3 3 (2 + 1) 0 ⟨1, by omega⟩ ≠ 0 := by
  have h := b20Mate_D.1
  simp only [Matrix.sub_apply] at h
  intro hz
  exact b20Mate_ext_1617_ne (neg_eq_zero.1 (h.symm.trans hz))

/-- **The first internal head of `b20Mate` lies between its caps**, with `eq:free-first`
(`b20_hfree`), the output of `lem:enter` at `s = 3`, the zero first rows of the initial heads and
the first-row facts at the head proved.  The terminal output of `lem:enter` (`hT`, `hYtup`,
`hcorner`), the pivot (`hpiv0`, `hpivc`), `lem:free-stop` (`hy1`, for the deviation `Y` of
`lem:enter` at `s = 3`) and the counts of starts are arguments. -/
theorem b20Mate_firstHeadBetween_of_enter
    {e : b20C' ≃ b20I'}
    (he : ∀ c d : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) <
      (d : Fin (Prof.span b20Mate + 1)) →
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((e d : Fin (Prof.span b20Mate + 1)) : ℕ))
    (hweak : ∀ c : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ))
    {eM : b20I'.map Fin.revPerm.toEmbedding ≃ b20C'.map Fin.revPerm.toEmbedding}
    (heM : ∀ c d : b20I'.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span b20Mate + 1)) : ℕ) < (d : Fin (Prof.span b20Mate + 1)) →
      ((eM c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((eM d : Fin (Prof.span b20Mate + 1)) : ℕ))
    (hweakM : ∀ c : b20I'.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span b20Mate + 1)) : ℕ) ≤ ((eM c : Fin (Prof.span b20Mate + 1)) : ℕ))
    (Yt : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (hT : PB 18 18 (2 + 1) = PB 0 0 (2 + 1) +
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 18 18 (2 + 1) 0) + Yt)
    (hYtup : ∀ x y : Fin (2 + 1), (x : ℕ) + 1 < (y : ℕ) → Yt x y = 0)
    (hcorner : PB 3 3 (2 + 1) 0 (Fin.last 2) = PB 18 18 (2 + 1) 0 (Fin.last 2))
    (hpiv0 : Vz ((PB 0 0 (2 + 1) - PM 0 0 (2 + 1)) *ᵥ mono 2 2) 1)
    (hpivc : ((PB 0 0 (2 + 1) - PM 0 0 (2 + 1)) *ᵥ mono 2 2) ⟨1, by omega⟩ =
      -(PB 3 3 (2 + 1) 0 ⟨1, by omega⟩ - PM 3 3 (2 + 1) 0 ⟨1, by omega⟩))
    (hy1 : ∀ Y : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField, (∀ j, Y 0 j = 0) →
      PB 3 3 (2 + 1) - PB 0 0 (2 + 1) =
        Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 3 3 (2 + 1) 0) +
          (1 : LambdaField) • Y →
      PM 3 3 (2 + 1) - PM 0 0 (2 + 1) =
        Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PM 3 3 (2 + 1) 0) +
          (-1 : LambdaField) • Y →
      (Y *ᵥ mono 2 2) ⟨1, by omega⟩ = 0)
    (hdrop : ∀ E : PoleExp, (E.b : ℕ) = 1 →
      ∑ x ∈ range (2 + 1), (b20HT he hweak).start E.s x + 1 =
        ∑ x ∈ range (2 + 1), (b20H0P he hweak).start E.s x)
    (hPc : ∀ E : PoleExp, (E.b : ℕ) = 1 → (b20HP he hweak).start E.s 1 = 1)
    (hTc : ∀ E : PoleExp, (E.b : ℕ) = 1 → (b20HT he hweak).start E.s 1 = 0)
    (hzero0 : ∀ E : PoleExp, (E.b : ℕ) = 1 →
      (b20HP he hweak).start E.s 0 = (b20H0P he hweak).start E.s 0) :
    FirstHeadBetween b20C' b20I' 3 18 2 b20F_hbm b20F_hw0 b20F_hws := by
  obtain ⟨Y, hY0, hp, hm, hcomm, hpolar⟩ := b20Mate_enter
  exact b20Mate_firstHeadBetween he hweak heM hweakM Y Yt b20Mate_hAp b20Mate_hAm hY0 hp hm hT
    hYtup hcorner hpolar hcomm (b20Mate_hrowP he hweak) (b20Mate_hrowM heM hweakM) b20Mate_hrd
    hpiv0 hpivc (hy1 Y hY0 hp hm) hdrop hPc hTc hzero0

end SkewRestorationClock.Cell
