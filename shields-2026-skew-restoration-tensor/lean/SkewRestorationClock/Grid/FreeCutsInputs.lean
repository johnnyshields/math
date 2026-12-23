/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeCutsInputs.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Grid.FreeCuts
import SkewRestorationClock.Ribbon.Paired

/-!
# The inputs of the free head cuts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "A cross-band upper entry of reach below `p` cannot run from a grid
opening to a phase-`w` close.  Thus the paired source `𝒦` vanishes there by at least one of the two
restrictions ..."

* the layout input `hsmall` (no large component crosses the boundary of a free head) is not
  derived: it is the statement that every nonzero crossing entry of the mate has reach below `p`.
* `paired_sum_vanishes`: the paired sums of the two mate readings and of the two source readings
  are equal (`Ribbon.common_P_sum`); if the source crossing entries of reach below `p` vanish in
  both readings (`SourceCrossZero`, the source restrictions of `lem:strip`), the paired mate sum
  vanishes there (`hsum` of `isCut_of_small_extremes`).
* `isCut_of_free_head`: the free head cut assembled from these two inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries

variable {m : ℕ}

/-- The source crossing entries of reach below `p` vanish in both readings (the source
restrictions of `lem:strip` and the grid-opening/phase-`w` obstruction). -/
def SourceCrossZero (PF PFt : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (i p : ℕ) : Prop :=
  ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) - (a : ℕ) < p →
    PF a b = 0 ∧ PFt a b = 0

/-- **`hsum` from the source restrictions.**  The mate sum equals the source sum
(`Ribbon.common_P_sum`); the source crossing entries of reach below `p` vanish. -/
theorem paired_sum_vanishes {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries)) (i p : ℕ)
    (hsrc : SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries) i p) :
    ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) - (a : ℕ) < p →
      projOp m LH jtSeries a b + projOp m (antiT LH) jtSeries a b = 0 := by
  intro a b ha hb hd
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  have := congrFun (congrFun hsum a) b
  simp only [Matrix.add_apply] at this
  rw [← this, (hsrc a b ha hb hd).1, (hsrc a b ha hb hd).2, add_zero]

/-- **The free head cut of the mate board.**  For a Schur-equal source and mate (proper boards of
`M_H` with the same terminal Schur complement), a boundary `i` crossed by no component of reach at least `p`
in either reading of the mate (`hsmall₁`, `hsmall₂`: the layout of a free head, a named input), and source crossing entries of reach below `p`
zero (`SourceCrossZero`), the mate board has the cut `IsCut LH i`. -/
theorem isCut_of_free_head {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (eH : CH ≃ IH)
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding)
    (heH' : ∀ c d : IH.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH' c : Fin (m + 1)) : ℕ) < ((eH' d : Fin (m + 1)) : ℕ))
    (i p : ℕ)
    (hsmall₁ : ∀ a₀ b₀ : Fin (m + 1), (a₀ : ℕ) < i → i ≤ (b₀ : ℕ) →
      projOp m LH jtSeries a₀ b₀ ≠ 0 → (b₀ : ℕ) - (a₀ : ℕ) < p)
    (hsmall₂ : ∀ a₀ b₀ : Fin (m + 1), (a₀ : ℕ) < i → i ≤ (b₀ : ℕ) →
      projOp m (antiT LH) jtSeries a₀ b₀ ≠ 0 → (b₀ : ℕ) - (a₀ : ℕ) < p)
    (hsrc : SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries) i p) :
    IsCut LH i := by
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have h1 := extReading_of_sorted hH h0H eH heH
  have h2 := extReading_of_sorted hH' h0H' eH' heH'
  exact isCut_of_small_extremes hH h0H hlastH eH heH eH' heH' i p hsmall₁ hsmall₂
    (paired_sum_vanishes hF hH h0F h0H hlastF hlastH hχ i p hsrc)

end SkewRestorationClock.Grid
