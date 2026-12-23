/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeCuts.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Grid.BoundedCut
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# Free heads have both cuts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "A cross-band upper entry of reach below `p` cannot run from a grid
opening to a phase-`w` close.  Thus the paired source `𝒦` vanishes there by at least one of the two
restrictions, and so does the contribution from any covering large component by the preceding
comparison.  Apply the bounded crossing assertion of `lem:paired` with `d = p` to obtain the free
cuts."

`cutAt_of_small_extremes`: at a boundary `i` crossed by no component of span at least `p`
(`hsmall`: every nonzero crossing entry has reach below `p`), if the paired sum of the two mate
readings vanishes at the crossing entries of reach below `p`, both readings are cut at `i`.
`isCut_of_small_extremes` turns the cut of the plus projection into `IsCut` of the board.

The two inputs are `hsmall` (the layout: a free head boundary is crossed by no large component)
and `hsum` (the paired sum vanishes at the crossing entries of reach below `p`, from the source
restrictions of `lem:strip`); neither is formalized here.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries

variable {m : ℕ}

/-- **Both readings are cut at a boundary crossed by no large component.** -/
theorem cutAt_of_small_extremes {Q₁ Q₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (h₁ : ExtReading Q₁) (h₂ : ExtReading Q₂) (i p : ℕ)
    (hsmall₁ : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → Q₁ a b ≠ 0 →
      (b : ℕ) - (a : ℕ) < p)
    (hsmall₂ : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → Q₂ a b ≠ 0 →
      (b : ℕ) - (a : ℕ) < p)
    (hsum : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) - (a : ℕ) < p →
      Q₁ a b + Q₂ a b = 0) :
    CutAt Q₁ i ∧ CutAt Q₂ i := by
  have below : ∀ (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField), ExtReading Q →
      (∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → Q a b ≠ 0 → (b : ℕ) - (a : ℕ) < p) →
      ExtReadingBelow p i Q := by
    intro Q hQ hs a b ha hb hd hne
    obtain ⟨a₀, b₀, ha₀, hb₀, hne₀, ℓ, hℓ, hD⟩ := hQ a b (Fin.lt_def.mpr (by omega)) hne
    have ha₀i : (a₀ : ℕ) < i := lt_of_le_of_lt (Fin.le_def.mp ha₀) ha
    have hib₀ : i ≤ (b₀ : ℕ) := le_trans hb (Fin.le_def.mp hb₀)
    exact ⟨a₀, b₀, ha₀, hb₀, hs a₀ b₀ ha₀i hib₀ hne₀, hne₀, ℓ, hℓ, hD⟩
  obtain ⟨z₁, z₂⟩ := cut_of_sum_bounded i (below Q₁ h₁ hsmall₁) (below Q₂ h₂ hsmall₂) hsum
  refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_⟩
  · by_contra hne
    exact absurd (z₁ a b ha hb (hsmall₁ a b ha hb hne)) hne
  · by_contra hne
    exact absurd (z₂ a b ha hb (hsmall₂ a b ha hb hne)) hne

/-- **The free head cut of the board.**  For a padded inverse `L` of `M_H`, `H = jtSeries`,
omitting column zero, with increasing pairings for the board and its turn, and a boundary `i`
crossed by no large component with a paired sum vanishing at the crossing entries of reach below
`p`, `L` has the cut `IsCut L i`. -/
theorem isCut_of_small_extremes {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last m ∉ I) (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (e' : I.map Fin.revPerm.toEmbedding ≃ C.map Fin.revPerm.toEmbedding)
    (he' : ∀ c d : I.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e' c : Fin (m + 1)) : ℕ) < ((e' d : Fin (m + 1)) : ℕ))
    (i p : ℕ)
    (hsmall₁ : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) →
      projOp m L jtSeries a b ≠ 0 → (b : ℕ) - (a : ℕ) < p)
    (hsmall₂ : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) →
      projOp m (antiT L) jtSeries a b ≠ 0 → (b : ℕ) - (a : ℕ) < p)
    (hsum : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) - (a : ℕ) < p →
      projOp m L jtSeries a b + projOp m (antiT L) jtSeries a b = 0) :
    IsCut L i := by
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hL h0 hlast
  have h1 := extReading_of_sorted hL h0 e he
  have h2 := extReading_of_sorted hH' h0H' e' he'
  exact isCut_of_cutAt_jt hL h0 (cutAt_of_small_extremes h1 h2 i p hsmall₁ hsmall₂ hsum).1

end SkewRestorationClock.Grid
