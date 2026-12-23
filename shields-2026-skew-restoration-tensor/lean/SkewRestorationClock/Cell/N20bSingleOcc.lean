/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/N20bSingleOcc.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.N20bFirst
import SkewRestorationClock.Cell.FirstHeadSingleOcc

/-!
# The first internal head of the `N = 20` mate with a cell, with satisfiable count hypotheses

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).

`b20Mate_firstHeadBetween_occ` is `firstHeadBetween_single_occ` at `b20Mate` (`m = 20`, `a = 3`,
`b = 18`, `w = 2`, `d = c = 1`), with `hfree := b20_hfree`.  The count hypotheses are the owning color
`E₀` (start at `c = 1` in the first head, total drop) and the other colors (`∑ HT = ∑ H0P`); unlike
those of `b20Mate_firstHeadBetween` (`∀ E` with `start = 1`, unsatisfiable by `hPc_unsat`), they hold
for the actual heads.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino PowerSeries Matrix Finset

local notation "PB" => Operators.blk (projOp (Prof.span b20Mate) b20L' jtSeries)
local notation "PM" => Operators.blk (projOp (Prof.span b20Mate) (antiT b20L') jtSeries)

/-- **The first internal head of `b20Mate` lies between its caps**, with the counts of starts over
the owning color `E₀` and the other colors (`firstHeadBetween_single_occ`); `eq:free-first` is
`b20_hfree`. -/
theorem b20Mate_firstHeadBetween_occ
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
    (Y Yt : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (hAp : ∀ j, PB 0 0 (2 + 1) 0 j = 0) (hAm : ∀ j, PM 0 0 (2 + 1) 0 j = 0)
    (hY0 : ∀ j, Y 0 j = 0)
    (hp : PB 3 3 (2 + 1) - PB 0 0 (2 + 1) =
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 3 3 (2 + 1) 0) + (1 : LambdaField) • Y)
    (hm : PM 3 3 (2 + 1) - PM 0 0 (2 + 1) =
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PM 3 3 (2 + 1) 0) +
        (-1 : LambdaField) • Y)
    (hT : PB 18 18 (2 + 1) = PB 0 0 (2 + 1) +
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 18 18 (2 + 1) 0) + Yt)
    (hYtup : ∀ x y : Fin (2 + 1), (x : ℕ) + 1 < (y : ℕ) → Yt x y = 0)
    (hcorner : PB 3 3 (2 + 1) 0 (Fin.last 2) = PB 18 18 (2 + 1) 0 (Fin.last 2))
    (hpolar : ∀ u' x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat 2 u' * Y * mulMat 2 x * Y) =
        Matrix.trace ((mulMat 2 x * mulMat 2 (act (PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) u') +
            mulMat 2 u' * mulMat 2 (act (PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) x)) * Y) -
          fapp (PB 3 3 (2 + 1) 0 - PM 3 3 (2 + 1) 0) (x * act Y u'))
    (hcomm : ∀ u' x : LambdaField⟦X⟧,
      ((PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) * mulMat 2 (act Y x) -
          mulMat 2 (act Y x) * (PB 3 3 (2 + 1) - PM 3 3 (2 + 1))) *ᵥ coeffVec 2 u' =
        ((PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) * mulMat 2 (act Y u') -
          mulMat 2 (act Y u') * (PB 3 3 (2 + 1) - PM 3 3 (2 + 1))) *ᵥ coeffVec 2 x)
    (hrowP : ∀ y : Fin (2 + 1), 1 < (y : ℕ) → (b20HP he hweak).L 0 y = 0)
    (hrowM : ∀ y : Fin (2 + 1), 1 < (y : ℕ) → (b20HM heM hweakM).L 0 y = 0)
    (hrd : PB 3 3 (2 + 1) 0 ⟨1, by omega⟩ - PM 3 3 (2 + 1) 0 ⟨1, by omega⟩ ≠ 0)
    (hpiv0 : Vz ((PB 0 0 (2 + 1) - PM 0 0 (2 + 1)) *ᵥ mono 2 2) 1)
    (hpivc : ((PB 0 0 (2 + 1) - PM 0 0 (2 + 1)) *ᵥ mono 2 2) ⟨1, by omega⟩ =
      -(PB 3 3 (2 + 1) 0 ⟨1, by omega⟩ - PM 3 3 (2 + 1) 0 ⟨1, by omega⟩))
    (hy1 : (Y *ᵥ mono 2 2) ⟨1, by omega⟩ = 0)
    (E₀ : PoleExp) (hE₀ : (E₀.b : ℕ) = 1)
    (hPc : (b20HP he hweak).start E₀.s 1 = 1)
    (hdrop : ∑ x ∈ range (2 + 1), (b20HT he hweak).start E₀.s x + 1 =
      ∑ x ∈ range (2 + 1), (b20H0P he hweak).start E₀.s x)
    (hoth : ∀ E : PoleExp, (E.b : ℕ) = 1 → ¬ Associated E.s E₀.s →
      ∑ x ∈ range (2 + 1), (b20HT he hweak).start E.s x =
        ∑ x ∈ range (2 + 1), (b20H0P he hweak).start E.s x)
    (hTc : ∀ E : PoleExp, (E.b : ℕ) = 1 → (b20HT he hweak).start E.s 1 = 0)
    (hzero0 : ∀ E : PoleExp, (E.b : ℕ) = 1 →
      (b20HP he hweak).start E.s 0 = (b20H0P he hweak).start E.s 0) :
    FirstHeadBetween b20C' b20I' 3 18 2 b20F_hbm b20F_hw0 b20F_hws := by
  have hL := Prof.isPaddedInverse_properPaddedInverse b20Mate
  have h0 := Prof.properPadded_zero_notMem b20Mate
  have hlast := Prof.properPadded_last_notMem b20Mate
  obtain ⟨hu, hv⟩ := n17_gauge_consts hL h0
  obtain ⟨huM, hvM⟩ := n17_gauge_consts b20Mate_turn_inv b20Mate_turn_zero
  refine firstHeadBetween_single_occ (w := 2) (d := 1) (c := 1) b20F_hbm he hweak hL h0 hlast b20F_hw0
    b20F_hws b20F_cuts.1 b20F_cuts.2.1 b20F_cuts.2.2.1 b20F_cut0 b20F_cuts.1
    (b20HP he hweak) (b20HT he hweak) (b20H0P he hweak) (b20HM heM hweakM)
    (unitU (Prof.span b20Mate) b20L' jtSeries)⁻¹
    (jtSeries * unitU (Prof.span b20Mate) b20L' jtSeries)
    (unitU (Prof.span b20Mate) (antiT b20L') jtSeries)⁻¹
    (jtSeries * unitU (Prof.span b20Mate) (antiT b20L') jtSeries) hu hv huM hvM
    (n17_gauge hL h0 b20F_hws b20F_cuts.1 b20F_cuts.2.1)
    (n17_gauge hL h0 b20F_hws18 b20F_cuts.2.2.1 b20F_cut_top)
    (n17_gauge hL h0 b20F_hw0 b20F_cut0 b20F_cuts.1)
    (PM 3 3 (2 + 1)) (PM 0 0 (2 + 1)) Y Yt
    (n17_gauge b20Mate_turn_inv b20Mate_turn_zero b20F_hws b20F_cuts.2.2.2.1
      b20F_cuts.2.2.2.2)
    (by norm_num) (by norm_num) (by norm_num) b20F_hW b20_hfree hAp hAm hY0 hp hm hT hYtup hcorner
    hpolar
    hcomm hrowP hrowM hrd hpiv0 hpivc hy1 E₀ hE₀ hPc hdrop hoth hTc hzero0


end SkewRestorationClock.Cell
