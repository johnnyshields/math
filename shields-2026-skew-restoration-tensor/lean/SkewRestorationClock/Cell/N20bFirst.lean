/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/N20bFirst.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.B20E
import SkewRestorationClock.Cell.N17First

/-!
# The first internal head of the `N = 20` mate lies between its caps

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).

`b20Mate_firstHeadBetween` is `Cell.firstHeadBetween_single` at the proper board `L` of `b20Mate`
(`m = 20`, `a = p = 3`, `b = 18`, `w = 2`, `d = c = 1`).  Produced here: the sorted weak pairings
are arguments of the heads (`HeadBoard.ofWindow`), the cuts of `L` at `0`, `3`, `6`, `18` and of its
turn at `3`, `6`, `hW`, the gauges, and `hfree` from `b20_hfree` (`eq:free-first` at the pair).  The
remaining hypotheses (the output of `lem:enter` at `s = 3`, the first-row signature identities,
the counts of starts) are arguments.

The count hypotheses `hdrop`, `hPc` of `firstHeadBetween_single` are asked over every `PoleExp` of
span `d` and are unsatisfiable (`Cell.hPc_unsat`, `Cell.not_forall_start_one`): this theorem is
vacuous as stated.  The repaired form is `Cell.firstHeadBetween_single_occ`
(`Cell.b20Mate_firstHeadBetween_occ`).


It witnesses the structural hypotheses (cuts, gauges, heads, `hW`, `hfree`) of
`firstHeadBetween_single` at the pair. The conclusion of the first-head argument at `b20Mate` is
`b20Mate_firstHeadBetween_direct` (`N20bFirstDirect`), by computation; the hypotheses of the
consumers are what an instance tests.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino PowerSeries Matrix Finset

/-- The cuts of the mate at `3`, `6`, `18` and of its turn at `3`, `6`. -/
theorem b20F_cuts :
    IsCut (Prof.properPaddedInverse b20Mate) 3 ∧ IsCut (Prof.properPaddedInverse b20Mate) 6 ∧
    IsCut (Prof.properPaddedInverse b20Mate) 18 ∧
    IsCut (antiT (Prof.properPaddedInverse b20Mate)) 3 ∧
    IsCut (antiT (Prof.properPaddedInverse b20Mate)) 6 := by
  obtain ⟨c3, -, c6, c18, t3, -, t6⟩ := b20Mate_cuts
  exact ⟨c3, c6, c18, t3, t6⟩

/-- The turn of the proper board of the mate, as a padded inverse. -/
theorem b20Mate_turn_inv :
    IsPaddedInverse (mulMat (Prof.span b20Mate) jtSeries) (antiT (Prof.properPaddedInverse b20Mate))
      ((Finset.univ.image (Prof.properRow b20Mate)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol b20Mate)).map Fin.revPerm.toEmbedding) :=
  isPaddedInverse_antiT (Prof.isPaddedInverse_properPaddedInverse b20Mate)

theorem b20Mate_turn_zero :
    (0 : Fin (Prof.span b20Mate + 1)) ∉
      (Finset.univ.image (Prof.properRow b20Mate)).map Fin.revPerm.toEmbedding := by
  intro hm
  rw [mem_map_rev, Fin.rev_zero] at hm
  exact Prof.properPadded_last_notMem b20Mate hm

abbrev b20C' : Finset (Fin (Prof.span b20Mate + 1)) := Finset.univ.image (Prof.properCol b20Mate)
abbrev b20I' : Finset (Fin (Prof.span b20Mate + 1)) := Finset.univ.image (Prof.properRow b20Mate)
noncomputable abbrev b20L' :
    Matrix (Fin (Prof.span b20Mate + 1)) (Fin (Prof.span b20Mate + 1)) LambdaField :=
  Prof.properPaddedInverse b20Mate

theorem b20F_hws : 3 + (2 + 1) ≤ Prof.span b20Mate + 1 := by rw [b20Mate_span]; norm_num
theorem b20F_hws18 : 18 + (2 + 1) ≤ Prof.span b20Mate + 1 := by rw [b20Mate_span]
theorem b20F_hw0 : 0 + (2 + 1) ≤ Prof.span b20Mate + 1 := by rw [b20Mate_span]; norm_num
theorem b20F_hbm : 18 + 2 = Prof.span b20Mate := by rw [b20Mate_span]
theorem b20F_cut_top : IsCut b20L' (18 + (2 + 1)) := by
  have e : 18 + (2 + 1) = Prof.span b20Mate + 1 := by rw [b20Mate_span]
  rw [e]
  intro k l hk hl
  unfold Operators.ext
  rw [dite_eq_right_iff]
  intro h
  omega

theorem b20F_cut0 : IsCut b20L' 0 := fun _ _ hk _ => absurd hk (Nat.not_lt_zero _)

/-- The head of the plus reading at the first internal window `a = 3`. -/
noncomputable def b20HP {e : b20C' ≃ b20I'}
    (he : ∀ c d : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) <
      (d : Fin (Prof.span b20Mate + 1)) →
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((e d : Fin (Prof.span b20Mate + 1)) : ℕ))
    (hweak : ∀ c : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ)) : HeadBoard 2 :=
  HeadBoard.ofWindow he hweak (Prof.isPaddedInverse_properPaddedInverse b20Mate) b20F_hws
    b20F_cuts.1 b20F_cuts.2.1

/-- The head of the plus reading at the terminal window `b = 18`. -/
noncomputable def b20HT {e : b20C' ≃ b20I'}
    (he : ∀ c d : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) <
      (d : Fin (Prof.span b20Mate + 1)) →
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((e d : Fin (Prof.span b20Mate + 1)) : ℕ))
    (hweak : ∀ c : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ)) : HeadBoard 2 :=
  HeadBoard.ofWindow he hweak (Prof.isPaddedInverse_properPaddedInverse b20Mate) b20F_hws18
    b20F_cuts.2.2.1 b20F_cut_top

/-- The head of the plus reading at the initial window `0`. -/
noncomputable def b20H0P {e : b20C' ≃ b20I'}
    (he : ∀ c d : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) <
      (d : Fin (Prof.span b20Mate + 1)) →
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((e d : Fin (Prof.span b20Mate + 1)) : ℕ))
    (hweak : ∀ c : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ)) : HeadBoard 2 :=
  HeadBoard.ofWindow he hweak (Prof.isPaddedInverse_properPaddedInverse b20Mate) b20F_hw0
    b20F_cut0 b20F_cuts.1

/-- The head of the minus reading at the first internal window. -/
noncomputable def b20HM {eM : b20I'.map Fin.revPerm.toEmbedding ≃ b20C'.map Fin.revPerm.toEmbedding}
    (he : ∀ c d : b20I'.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span b20Mate + 1)) : ℕ) < (d : Fin (Prof.span b20Mate + 1)) →
      ((eM c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((eM d : Fin (Prof.span b20Mate + 1)) : ℕ))
    (hweak : ∀ c : b20I'.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span b20Mate + 1)) : ℕ) ≤ ((eM c : Fin (Prof.span b20Mate + 1)) : ℕ)) :
    HeadBoard 2 :=
  HeadBoard.ofWindow he hweak b20Mate_turn_inv b20F_hws b20F_cuts.2.2.2.1 b20F_cuts.2.2.2.2

/-- The `W` of the proper board of the mate has a nonzero constant coefficient. -/
theorem b20F_hW : constantCoeff (boardW (Prof.span b20Mate) b20L' jtSeries) ≠ 0 := by
  obtain ⟨h1, h2⟩ := n17_gauge_consts (Prof.isPaddedInverse_properPaddedInverse b20Mate)
    (Prof.properPadded_zero_notMem b20Mate)
  obtain ⟨h3, h4⟩ := n17_gauge_consts b20Mate_turn_inv b20Mate_turn_zero
  have hU : constantCoeff (unitU (Prof.span b20Mate) b20L' jtSeries) = 1 := by
    have := h2; rw [map_mul] at this; simpa [constantCoeff_jtSeries] using this
  have hU' : constantCoeff (unitU (Prof.span b20Mate) (antiT b20L') jtSeries) = 1 := by
    have := h4; rw [map_mul] at this; simpa [constantCoeff_jtSeries] using this
  unfold boardW wOf
  rw [map_mul, map_mul, constantCoeff_jtSeries, hU, hU']
  simp

local notation "PB" => Operators.blk (projOp (Prof.span b20Mate) b20L' jtSeries)
local notation "PM" => Operators.blk (projOp (Prof.span b20Mate) (antiT b20L') jtSeries)

/-- **The first internal head of `b20Mate` lies between its caps**, from the output of `lem:enter`
at `s = 3`, the first-row signature identities and the counts of starts; `eq:free-first` is
`b20_hfree`. -/
theorem b20Mate_firstHeadBetween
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
    (hdrop : ∀ E : PoleExp, (E.b : ℕ) = 1 →
      ∑ x ∈ range (2 + 1), (b20HT he hweak).start E.s x + 1 =
        ∑ x ∈ range (2 + 1), (b20H0P he hweak).start E.s x)
    (hPc : ∀ E : PoleExp, (E.b : ℕ) = 1 → (b20HP he hweak).start E.s 1 = 1)
    (hTc : ∀ E : PoleExp, (E.b : ℕ) = 1 → (b20HT he hweak).start E.s 1 = 0)
    (hzero0 : ∀ E : PoleExp, (E.b : ℕ) = 1 →
      (b20HP he hweak).start E.s 0 = (b20H0P he hweak).start E.s 0) :
    FirstHeadBetween b20C' b20I' 3 18 2 b20F_hbm b20F_hw0 b20F_hws := by
  have hL := Prof.isPaddedInverse_properPaddedInverse b20Mate
  have h0 := Prof.properPadded_zero_notMem b20Mate
  have hlast := Prof.properPadded_last_notMem b20Mate
  obtain ⟨hu, hv⟩ := n17_gauge_consts hL h0
  obtain ⟨huM, hvM⟩ := n17_gauge_consts b20Mate_turn_inv b20Mate_turn_zero
  refine firstHeadBetween_single (w := 2) (d := 1) (c := 1) b20F_hbm he hweak hL h0 hlast b20F_hw0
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
    hcomm hrowP hrowM hrd hpiv0 hpivc hy1 hdrop hPc hTc hzero0

end SkewRestorationClock.Cell
