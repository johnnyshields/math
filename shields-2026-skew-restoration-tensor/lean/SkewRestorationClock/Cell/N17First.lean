/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/N17First.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.PairN17Cuts
import SkewRestorationClock.Cell.FirstHeadAssembly
import SkewRestorationClock.Cell.CountsGlue
import SkewRestorationClock.Windows.BordersWinWeak

/-!
# The first internal head of the `N = 17` mate lies between its caps, from named inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).

`n17Mate_firstHeadBetween` is `Cell.firstHeadBetween_single` at the board `L` of `n17Mate`
(`m = 17`, `a = p = 3`, `b = 15`, `w = 2`, `d = c = 1`).  Produced here as Lean theorems: the sorted
weak pairings (`exists_sorted_weak_pairing`), `hbm`, `hw0`, `hws`, the cuts of `L` at `0`, `3`, `6`,
`15` and of its turn at `3`, `6` (`PairN17Cuts`), `hW`, the heads `HP`, `HT`, `H0P`, `HM`
(`HeadBoard.ofWindow`), the gauges `u = U⁻¹`, `v = H U`, and the four gauge identities.  The
remaining hypotheses (`hfree`, the output of `lem:enter` at `s = 3`, the first-row signature
identities, the counts of starts) are arguments.  `hfree` has no producer at this instance: `n17Mate`
has no positive component of span `p + w = 5` and no `ProfileOcc` of span `5` (the composites of
`pairMark` with ribbon outers have outer heights `1`), so the border data of `eq:free-first` cannot
be built; its truth here is numerical (generic point) only.  The theorem is conditional on it.  The count
hypotheses `hdrop`, `hPc` are asked over every `PoleExp` of pole coordinate `1`, which is
unsatisfiable (`Cell.hPc_unsat`), so the theorem is vacuous as stated; the repaired form is
`firstHeadBetween_single_occ`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Domino PowerSeries Matrix Finset

/-- **The block of the projection at a cut window is a gauged padded inverse of the window.** -/
theorem n17_gauge {m w a : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a)
    (hc2 : IsCut L (a + (w + 1))) :
    Operators.blk (projOp m L jtSeries) a a (w + 1) =
      mulMat w (unitU m L jtSeries)⁻¹ * Operators.blk L a a (w + 1) *
        mulMat w (jtSeries * unitU m L jtSeries) := by
  have hU0 : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hL h0]; exact one_ne_zero
  exact (head_gauged hL hw hc1 hc2 (unitU m L jtSeries) (unitU m L jtSeries) (fun _ _ => rfl)
    hU0).1

theorem n17_gauge_consts {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) :
    constantCoeff (unitU m L jtSeries)⁻¹ = 1 ∧
      constantCoeff (jtSeries * unitU m L jtSeries) = 1 := by
  have hU : constantCoeff (unitU m L jtSeries) = 1 := Domino.constantCoeff_unitU hL h0
  have hjt : constantCoeff (jtSeries : LambdaField⟦X⟧) = 1 := constantCoeff_jtSeries
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.constantCoeff_inv, hU, inv_one]
  · rw [map_mul, hU, hjt, one_mul]

/-- The turn of the proper board of the mate, as a padded inverse. -/
theorem n17Mate_turn_inv :
    IsPaddedInverse (mulMat (Prof.span n17Mate) jtSeries) (antiT (Prof.properPaddedInverse n17Mate))
      ((Finset.univ.image (Prof.properRow n17Mate)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol n17Mate)).map Fin.revPerm.toEmbedding) :=
  isPaddedInverse_antiT (Prof.isPaddedInverse_properPaddedInverse n17Mate)

theorem n17Mate_turn_zero :
    (0 : Fin (Prof.span n17Mate + 1)) ∉
      (Finset.univ.image (Prof.properRow n17Mate)).map Fin.revPerm.toEmbedding := by
  intro hm
  rw [mem_map_rev, Fin.rev_zero] at hm
  exact Prof.properPadded_last_notMem n17Mate hm

abbrev n17C : Finset (Fin (Prof.span n17Mate + 1)) := Finset.univ.image (Prof.properCol n17Mate)
abbrev n17I : Finset (Fin (Prof.span n17Mate + 1)) := Finset.univ.image (Prof.properRow n17Mate)
noncomputable abbrev n17L : Matrix (Fin (Prof.span n17Mate + 1)) (Fin (Prof.span n17Mate + 1)) LambdaField :=
  Prof.properPaddedInverse n17Mate

theorem n17_hws : 3 + (2 + 1) ≤ Prof.span n17Mate + 1 := by rw [n17Mate_span]; norm_num
theorem n17_hws15 : 15 + (2 + 1) ≤ Prof.span n17Mate + 1 := by rw [n17Mate_span]
theorem n17_hw0 : 0 + (2 + 1) ≤ Prof.span n17Mate + 1 := by rw [n17Mate_span]; norm_num
theorem n17_hbm : 15 + 2 = Prof.span n17Mate := by rw [n17Mate_span]
theorem n17_cut_top : IsCut n17L (15 + (2 + 1)) := by
  have e : 15 + (2 + 1) = Prof.span n17Mate + 1 := by rw [n17Mate_span]
  rw [e]
  intro k l hk hl
  unfold Operators.ext
  rw [dite_eq_right_iff]
  intro h
  omega

theorem n17_cut0 : IsCut n17L 0 := fun _ _ hk _ => absurd hk (Nat.not_lt_zero _)

/-- The head of the plus reading at the first internal window `a = 3`. -/
noncomputable def n17HP {e : n17C ≃ n17I}
    (he : ∀ c d : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) < (d : Fin (Prof.span n17Mate + 1)) →
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ) < ((e d : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hweak : ∀ c : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ)) : HeadBoard 2 :=
  HeadBoard.ofWindow he hweak (Prof.isPaddedInverse_properPaddedInverse n17Mate) n17_hws
    n17Mate_cuts.1 n17Mate_cuts.2.1

/-- The head of the plus reading at the terminal window `b = 15`. -/
noncomputable def n17HT {e : n17C ≃ n17I}
    (he : ∀ c d : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) < (d : Fin (Prof.span n17Mate + 1)) →
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ) < ((e d : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hweak : ∀ c : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ)) : HeadBoard 2 :=
  HeadBoard.ofWindow he hweak (Prof.isPaddedInverse_properPaddedInverse n17Mate) n17_hws15
    n17Mate_cuts.2.2.1 n17_cut_top

/-- The head of the plus reading at the initial window `0`. -/
noncomputable def n17H0P {e : n17C ≃ n17I}
    (he : ∀ c d : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) < (d : Fin (Prof.span n17Mate + 1)) →
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ) < ((e d : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hweak : ∀ c : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ)) : HeadBoard 2 :=
  HeadBoard.ofWindow he hweak (Prof.isPaddedInverse_properPaddedInverse n17Mate) n17_hw0
    n17_cut0 n17Mate_cuts.1

/-- The head of the minus reading at the first internal window. -/
noncomputable def n17HM {eM : n17I.map Fin.revPerm.toEmbedding ≃ n17C.map Fin.revPerm.toEmbedding}
    (he : ∀ c d : n17I.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span n17Mate + 1)) : ℕ) < (d : Fin (Prof.span n17Mate + 1)) →
      ((eM c : Fin (Prof.span n17Mate + 1)) : ℕ) < ((eM d : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hweak : ∀ c : n17I.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span n17Mate + 1)) : ℕ) ≤ ((eM c : Fin (Prof.span n17Mate + 1)) : ℕ)) :
    HeadBoard 2 :=
  HeadBoard.ofWindow he hweak n17Mate_turn_inv n17_hws n17Mate_cuts.2.2.2.1 n17Mate_cuts.2.2.2.2

/-- The `W` of the proper board of the mate has a nonzero constant coefficient. -/
theorem n17_hW : constantCoeff (boardW (Prof.span n17Mate) n17L jtSeries) ≠ 0 := by
  obtain ⟨h1, h2⟩ := n17_gauge_consts (Prof.isPaddedInverse_properPaddedInverse n17Mate)
    (Prof.properPadded_zero_notMem n17Mate)
  obtain ⟨h3, h4⟩ := n17_gauge_consts n17Mate_turn_inv n17Mate_turn_zero
  have hU : constantCoeff (unitU (Prof.span n17Mate) n17L jtSeries) = 1 := by
    have := h2; rw [map_mul] at this; simpa [constantCoeff_jtSeries] using this
  have hU' : constantCoeff (unitU (Prof.span n17Mate) (antiT n17L) jtSeries) = 1 := by
    have := h4; rw [map_mul] at this; simpa [constantCoeff_jtSeries] using this
  unfold boardW wOf
  rw [map_mul, map_mul, constantCoeff_jtSeries, hU, hU']
  simp

local notation "PB" => Operators.blk (projOp (Prof.span n17Mate) n17L jtSeries)
local notation "PM" => Operators.blk (projOp (Prof.span n17Mate) (antiT n17L) jtSeries)

/-- **The first internal head of `n17Mate` lies between its caps**, from the output of `lem:enter`
at `s = 3`, `eq:free-first` (`hfree`: a hypothesis with no producer at this instance), the first-row
signature identities and the counts of starts.  The count hypotheses are over every `PoleExp` and are
unsatisfiable (`Cell.hPc_unsat`): the theorem is vacuous as stated. -/
theorem n17Mate_firstHeadBetween
    {e : n17C ≃ n17I}
    (he : ∀ c d : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) < (d : Fin (Prof.span n17Mate + 1)) →
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ) < ((e d : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hweak : ∀ c : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ))
    {eM : n17I.map Fin.revPerm.toEmbedding ≃ n17C.map Fin.revPerm.toEmbedding}
    (heM : ∀ c d : n17I.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span n17Mate + 1)) : ℕ) < (d : Fin (Prof.span n17Mate + 1)) →
      ((eM c : Fin (Prof.span n17Mate + 1)) : ℕ) < ((eM d : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hweakM : ∀ c : n17I.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span n17Mate + 1)) : ℕ) ≤ ((eM c : Fin (Prof.span n17Mate + 1)) : ℕ))
    (Y Yt : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (hfree : ∀ x, rhoRow 2 (boardW (Prof.span n17Mate) n17L jtSeries) ⬝ᵥ x = 0 →
      PB 3 3 (2 + 1) *ᵥ x = PB 15 15 (2 + 1) *ᵥ x)
    (hAp : ∀ j, PB 0 0 (2 + 1) 0 j = 0) (hAm : ∀ j, PM 0 0 (2 + 1) 0 j = 0)
    (hY0 : ∀ j, Y 0 j = 0)
    (hp : PB 3 3 (2 + 1) - PB 0 0 (2 + 1) =
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 3 3 (2 + 1) 0) + (1 : LambdaField) • Y)
    (hm : PM 3 3 (2 + 1) - PM 0 0 (2 + 1) =
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PM 3 3 (2 + 1) 0) +
        (-1 : LambdaField) • Y)
    (hT : PB 15 15 (2 + 1) = PB 0 0 (2 + 1) +
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 15 15 (2 + 1) 0) + Yt)
    (hYtup : ∀ x y : Fin (2 + 1), (x : ℕ) + 1 < (y : ℕ) → Yt x y = 0)
    (hcorner : PB 3 3 (2 + 1) 0 (Fin.last 2) = PB 15 15 (2 + 1) 0 (Fin.last 2))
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
    (hrowP : ∀ y : Fin (2 + 1), 1 < (y : ℕ) → (n17HP he hweak).L 0 y = 0)
    (hrowM : ∀ y : Fin (2 + 1), 1 < (y : ℕ) → (n17HM heM hweakM).L 0 y = 0)
    (hrd : PB 3 3 (2 + 1) 0 ⟨1, by omega⟩ - PM 3 3 (2 + 1) 0 ⟨1, by omega⟩ ≠ 0)
    (hpiv0 : Vz ((PB 0 0 (2 + 1) - PM 0 0 (2 + 1)) *ᵥ mono 2 2) 1)
    (hpivc : ((PB 0 0 (2 + 1) - PM 0 0 (2 + 1)) *ᵥ mono 2 2) ⟨1, by omega⟩ =
      -(PB 3 3 (2 + 1) 0 ⟨1, by omega⟩ - PM 3 3 (2 + 1) 0 ⟨1, by omega⟩))
    (hy1 : (Y *ᵥ mono 2 2) ⟨1, by omega⟩ = 0)
    (hdrop : ∀ E : PoleExp, (E.b : ℕ) = 1 →
      ∑ x ∈ range (2 + 1), (n17HT he hweak).start E.s x + 1 =
        ∑ x ∈ range (2 + 1), (n17H0P he hweak).start E.s x)
    (hPc : ∀ E : PoleExp, (E.b : ℕ) = 1 → (n17HP he hweak).start E.s 1 = 1)
    (hTc : ∀ E : PoleExp, (E.b : ℕ) = 1 → (n17HT he hweak).start E.s 1 = 0)
    (hzero0 : ∀ E : PoleExp, (E.b : ℕ) = 1 →
      (n17HP he hweak).start E.s 0 = (n17H0P he hweak).start E.s 0) :
    FirstHeadBetween n17C n17I 3 15 2 n17_hbm n17_hw0 n17_hws := by
  have hL := Prof.isPaddedInverse_properPaddedInverse n17Mate
  have h0 := Prof.properPadded_zero_notMem n17Mate
  have hlast := Prof.properPadded_last_notMem n17Mate
  obtain ⟨hu, hv⟩ := n17_gauge_consts hL h0
  obtain ⟨huM, hvM⟩ := n17_gauge_consts n17Mate_turn_inv n17Mate_turn_zero
  refine firstHeadBetween_single (w := 2) (d := 1) (c := 1) n17_hbm he hweak hL h0 hlast n17_hw0
    n17_hws n17Mate_cuts.1 n17Mate_cuts.2.1 n17Mate_cuts.2.2.1 n17_cut0 n17Mate_cuts.1
    (n17HP he hweak) (n17HT he hweak) (n17H0P he hweak) (n17HM heM hweakM)
    (unitU (Prof.span n17Mate) n17L jtSeries)⁻¹ (jtSeries * unitU (Prof.span n17Mate) n17L jtSeries)
    (unitU (Prof.span n17Mate) (antiT n17L) jtSeries)⁻¹
    (jtSeries * unitU (Prof.span n17Mate) (antiT n17L) jtSeries) hu hv huM hvM
    (n17_gauge hL h0 n17_hws n17Mate_cuts.1 n17Mate_cuts.2.1)
    (n17_gauge hL h0 n17_hws15 n17Mate_cuts.2.2.1 n17_cut_top)
    (n17_gauge hL h0 n17_hw0 n17_cut0 n17Mate_cuts.1)
    (PM 3 3 (2 + 1)) (PM 0 0 (2 + 1)) Y Yt
    (n17_gauge n17Mate_turn_inv n17Mate_turn_zero n17_hws n17Mate_cuts.2.2.2.1
      n17Mate_cuts.2.2.2.2)
    (by norm_num) (by norm_num) (by norm_num) n17_hW hfree hAp hAm hY0 hp hm hT hYtup hcorner hpolar
    hcomm hrowP hrowM hrd hpiv0 hpivc hy1 hdrop hPc hTc hzero0

end SkewRestorationClock.Cell
