/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleZeroEnds
import SkewRestorationBash.UpperRecognition

/-!
# Equal bands determine the window flags

If the upper triangle of the normalized band of an actual window agrees with that of a reference
window, both being windows with true cuts in the residue, the two windows have the same flag sets:
this is `upper_recognition` applied to the window data `(r, s, childInverse)`.  It is the passage
from the returned band (zero energy) to the board identification `hboard` of
`packed_gap_words_of_boards`, for windows whose labels are not assumed equal in advance.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

/-- **Equal upper bands give equal flag sets.** -/
theorem window_flags_eq_of_upper_bands
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {N M d : ℕ} {I I₀ J J' : Type*}
    [Fintype I] [Fintype I₀] [Fintype J] [Fintype J'] [DecidableEq I] [DecidableEq I₀]
    [DecidableEq J] [DecidableEq J']
    {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)}
    (W : ResidueChildWindow c N (d + 1) I J r s)
    (U : ResidueChildWindow c M (d + 1) I₀ J' r' s')
    (G : (Matrix (Fin N) (Fin N) (OtherField c.top))ˣ)
    (Gref : (Matrix (Fin M) (Fin M) (OtherField c.top))ˣ)
    (hG : (↑G : Matrix (Fin N) (Fin N) (OtherField c.top)).IsLowerTriangular)
    (hR : (↑Gref : Matrix (Fin M) (Fin M) (OtherField c.top)).IsLowerTriangular)
    (hband : ∀ i j : Fin (d + 1), i ≤ j →
      (normalizedInverse G W.negative) (strideWindow W.fits i) (strideWindow W.fits j) =
        (normalizedInverse Gref U.negative) (strideWindow U.fits i) (strideWindow U.fits j)) :
    Set.range r = Set.range r' ∧ Set.range s = Set.range s' := by
  have hH : (residuePhysicalRawMatrix c (d + 1)).IsLowerTriangular := by
    intro i j hij
    change Shields.toeplitzLower (residuePhysicalLetters c) (d + 1) i j = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  let H := residuePhysicalRawMatrix c (d + 1)
  obtain ⟨hA, hA', hwin⟩ := W.child_receipt
  obtain ⟨hB, hB', hwin'⟩ := U.child_receipt
  have hup : ∀ i j, i ≤ j →
      normalizedInverse (regularWindowGauge W.fits G hG)
        (embeddedNegativeInverse r s W.childInverse) i j =
      normalizedInverse (regularWindowGauge U.fits Gref hR)
        (embeddedNegativeInverse r' s' U.childInverse) i j := by
    intro i j hij
    have h1 := hband i j hij
    have n1 : normalizedInverse (regularWindowGauge W.fits G hG)
        (embeddedNegativeInverse r s W.childInverse) i j =
        normalizedInverse G W.negative (strideWindow W.fits i) (strideWindow W.fits j) := by
      rw [← hwin, ← normalized_regular_window W.fits G W.negative hG
        W.negative_cuts.1 W.negative_cuts.2]
      rfl
    have n2 : normalizedInverse (regularWindowGauge U.fits Gref hR)
        (embeddedNegativeInverse r' s' U.childInverse) i j =
        normalizedInverse Gref U.negative (strideWindow U.fits i) (strideWindow U.fits j) := by
      rw [← hwin', ← normalized_regular_window U.fits Gref U.negative hR
        U.negative_cuts.1 U.negative_cuts.2]
      rfl
    rw [n1, n2]
    exact h1
  have hlowW : ((regularWindowGauge W.fits G hG : (Matrix (Fin (d + 1)) (Fin (d + 1))
      (OtherField c.top))ˣ) : Matrix (Fin (d + 1)) (Fin (d + 1)) (OtherField c.top)).IsLowerTriangular := by
    intro i j hij
    exact hG (show strideWindow W.fits i < strideWindow W.fits j from
      Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
  have hlowU : ((regularWindowGauge U.fits Gref hR : (Matrix (Fin (d + 1)) (Fin (d + 1))
      (OtherField c.top))ˣ) : Matrix (Fin (d + 1)) (Fin (d + 1)) (OtherField c.top)).IsLowerTriangular := by
    intro i j hij
    exact hR (show strideWindow U.fits i < strideWindow U.fits j from
      Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
  obtain ⟨hr, hc, -⟩ := upper_recognition r s r' s' H hH W.childInverse U.childInverse hA hA' hB hB'
    (regularWindowGauge W.fits G hG) (regularWindowGauge U.fits Gref hR) hlowW hlowU hup
  exact ⟨hr, hc⟩

end SkewRestorationBash
