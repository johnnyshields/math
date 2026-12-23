/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.PairedBelow
import SkewRestorationClock.Grid.PairedNoCross
import SkewRestorationClock.Grid.PrivateBands
import SkewRestorationClock.Cell.B20MateGram

/-!
# The general-reach sentence of `lem:paired` at a mate: every hypothesis discharged

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "Suppose the paired sum of `P` or of `𝒦` vanishes at all
upper entries across the boundary of reach less than `d`, and components of span at least `d` in
either mate reading contribute zero at those entries.  Then no component of span less than `d`
crosses the boundary on the mate."

The two vanishing hypotheses of the sentence (the paired sum, the contribution of the components of
span at least `d`) are the sentence's own hypotheses: they are the arguments `hsum`, `hlarge₁`,
`hlarge₂` of `Strip.crossing_below_of_sorted(_K)`, and no other analytic input is asked.  Here they
are discharged at the mate `b20Mate` (span `20`, `p = 3`, `w = 2`) for the boundary `3`, where both
readings have the cut (`b20G_boardCuts`) and a large component (`[9, 14]`, span `5 ≥ d = 3`) occurs
elsewhere on the board: `crossing_below_witness` for `P`, `crossing_below_K_witness` for `𝒦`.  The
instance has the conclusion `0` because a boundary with a cut has no crossing; an instance cannot do
otherwise, since the sentence says the crossings vanish.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open PowerSeries Matrix SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Cell

private abbrev CHs : Finset (Fin (Prof.span b20Mate + 1)) :=
  Finset.univ.image (Prof.properCol b20Mate)
private abbrev IHs : Finset (Fin (Prof.span b20Mate + 1)) :=
  Finset.univ.image (Prof.properRow b20Mate)

private theorem sorted_data :
    ∃ (eH : CHs ≃ IHs)
      (eH' : IHs.map Fin.revPerm.toEmbedding ≃ CHs.map Fin.revPerm.toEmbedding),
      (∀ c d : CHs, ((c : Fin (Prof.span b20Mate + 1)) : ℕ) < (d : Fin (Prof.span b20Mate + 1)) →
        ((eH c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((eH d : Fin (Prof.span b20Mate + 1)) : ℕ)) ∧
      (∀ c d : IHs.map Fin.revPerm.toEmbedding,
        ((c : Fin (Prof.span b20Mate + 1)) : ℕ) < (d : Fin (Prof.span b20Mate + 1)) →
        ((eH' c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((eH' d : Fin (Prof.span b20Mate + 1)) : ℕ)) := by
  have hL := Prof.isPaddedInverse_properPaddedInverse b20Mate
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hL)
  obtain ⟨hL', -, -⟩ := board_antiT hL (Prof.properPadded_zero_notMem b20Mate)
    (Prof.properPadded_last_notMem b20Mate)
  obtain ⟨eH', heH'⟩ := exists_sorted_pairing (padded_card_eq hL')
  exact ⟨eH, eH', heH, heH'⟩

/-- **`lem:paired`, general reach, for `P`, at `b20Mate`, boundary `3`, `d = 3`.** -/
theorem crossing_below_witness :
    ∀ a b : Fin (Prof.span b20Mate + 1), (a : ℕ) < 3 → 3 ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + 3 →
      projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries a b = 0 ∧
      projOp (Prof.span b20Mate) (antiT (Prof.properPaddedInverse b20Mate)) jtSeries a b = 0 := by
  obtain ⟨eH, eH', heH, heH'⟩ := sorted_data
  have hH := Prof.isPaddedInverse_properPaddedInverse b20Mate
  obtain ⟨c3, cT3⟩ := b20G_boardCuts
  have p1 := cutAt_projOp_of_isCut (Prof.properPaddedInverse b20Mate) jtSeries c3
  have p2 := cutAt_projOp_of_isCut (antiT (Prof.properPaddedInverse b20Mate)) jtSeries cT3
  exact crossing_below_of_sorted hH (Prof.properPadded_zero_notMem b20Mate)
    (Prof.properPadded_last_notMem b20Mate) eH heH eH' heH' 3 3
    (fun a b ha hb _ => by rw [p1 a b ha hb, p2 a b ha hb, add_zero])
    (fun a b ha hb _ _ _ _ _ _ _ => p1 a b ha hb)
    (fun a b ha hb _ _ _ _ _ _ _ => p2 a b ha hb)

/-- **`lem:paired`, general reach, for `𝒦`, at `b20Mate`, boundary `3`, `d = 3`.** -/
theorem crossing_below_K_witness :
    ∀ a b : Fin (Prof.span b20Mate + 1), (a : ℕ) < 3 → 3 ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + 3 →
      kOp (Prof.properPaddedInverse b20Mate)
          (unitU (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
          (unitU (Prof.span b20Mate) (antiT (Prof.properPaddedInverse b20Mate)) jtSeries) a b = 0 ∧
      kOp (antiT (Prof.properPaddedInverse b20Mate))
          (unitU (Prof.span b20Mate) (antiT (Prof.properPaddedInverse b20Mate)) jtSeries)
          (unitU (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries) a b = 0 := by
  obtain ⟨eH, eH', heH, heH'⟩ := sorted_data
  have hH := Prof.isPaddedInverse_properPaddedInverse b20Mate
  obtain ⟨c3, cT3⟩ := b20G_boardCuts
  have p1 := Grid.cutAt_kOp (L := Prof.properPaddedInverse b20Mate)
    (unitU (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
    (unitU (Prof.span b20Mate) (antiT (Prof.properPaddedInverse b20Mate)) jtSeries) c3
  have p2 := Grid.cutAt_kOp (L := antiT (Prof.properPaddedInverse b20Mate))
    (unitU (Prof.span b20Mate) (antiT (Prof.properPaddedInverse b20Mate)) jtSeries)
    (unitU (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries) cT3
  exact crossing_below_of_sorted_K hH (Prof.properPadded_zero_notMem b20Mate)
    (Prof.properPadded_last_notMem b20Mate) eH heH eH' heH' 3 3
    (fun a b ha hb _ => by rw [p1 a b ha hb, p2 a b ha hb, add_zero])
    (fun a b ha hb _ _ _ _ _ _ _ => p1 a b ha hb)
    (fun a b ha hb _ _ _ _ _ _ _ => p2 a b ha hb)

/-- **`lem:paired`, general reach, in the paper's form, at `b20Mate`, boundary `3`, `d = 3`**: for the
sorted pairings of the two readings, a component crossing the boundary has span at least `3`
(`CompLarge`); the hypotheses of the sentence are discharged from the cuts. -/
theorem no_crossing_below_witness :
    ∃ (eH : CHs ≃ IHs) (eH' : IHs.map Fin.revPerm.toEmbedding ≃ CHs.map Fin.revPerm.toEmbedding),
      (∀ c : CHs, CompCrosses eH 3 c → CompLarge eH 3 c) ∧
      (∀ c : IHs.map Fin.revPerm.toEmbedding, CompCrosses eH' 3 c → CompLarge eH' 3 c) := by
  obtain ⟨eH, eH', heH, heH'⟩ := sorted_data
  have hH := Prof.isPaddedInverse_properPaddedInverse b20Mate
  obtain ⟨c3, cT3⟩ := b20G_boardCuts
  have p1 := cutAt_projOp_of_isCut (Prof.properPaddedInverse b20Mate) jtSeries c3
  have p2 := cutAt_projOp_of_isCut (antiT (Prof.properPaddedInverse b20Mate)) jtSeries cT3
  exact ⟨eH, eH', no_crossing_below_of_sorted hH (Prof.properPadded_zero_notMem b20Mate)
    (Prof.properPadded_last_notMem b20Mate) eH heH eH' heH' 3 3
    (fun a b ha hb _ => by rw [p1 a b ha hb, p2 a b ha hb, add_zero])
    (fun a b ha hb _ _ _ _ _ _ _ => p1 a b ha hb)
    (fun a b ha hb _ _ _ _ _ _ _ => p2 a b ha hb)⟩

end SkewRestorationClock.Strip
