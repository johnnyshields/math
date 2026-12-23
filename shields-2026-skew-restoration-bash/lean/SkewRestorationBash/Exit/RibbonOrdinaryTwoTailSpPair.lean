/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPinFlags
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpWindowBoard
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits

/-!
# The paired comparison at every pin

At a pin `j` of the grid the original paired comparison of `ordinary_one_tail_original_band_pair`
equates the sum of the two readings of the mate with the sum of the two readings of the source.  A
mate reading is the normalized physical inverse of the literal window board of its window; a source
reading is its live pin band or its zero pin band according to its corner bit, by the pin
independence of the source.  Together these are the hypothesis `hpair` of
`tts_pin_words_of_comparisons`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The window of a mate reading is the normalized inverse of its window board.**  For an
interior grid pin `0 < j < M` of a connected diagram with the ordinary grid cuts, the band of the
reading is the normalization, in the cap gauge of the whole, of the physical inverse of a board
whose flags are the closed words of the window. -/
theorem tts_read_band_board {D : Diagram} (hD : IsConnectedSkew D) {N M p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (cD : OrdinaryRibbonGridCuts D M p w) {j : ℕ} (hj : 0 < j) (hjM : j < M) :
    ∃ (hg : wholeCreationCoefficients (cellProfile D).2 hT 0 = 1)
      (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))),
      (∀ x : Fin (w + 1), (x ∈ B.rows ↔ Xw D ((j * p + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ B.cols ↔ Yw D ((j * p + x.val : ℕ) : ℤ) = 1)) ∧
      oneTailBand ⟨D, hT⟩ p w j =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) B.physicalInverse := by
  have hp : 0 < p := by omega
  have h1 : 1 ≤ j * p := Nat.mul_pos hj hp
  have ht : j * p + (w + 1) ≤ N + 1 := by
    have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hjM
    nlinarith
  have hl := cD.1 j hj hjM.le
  have hr := cD.2 j hjM
  obtain ⟨hg, B, hB, hQ⟩ := tts_window_board hD hT h1 ht hl (by simpa [add_assoc] using hr)
  refine ⟨hg, B, hB, ?_⟩
  rw [oneTailBand, noTailWindow, dif_pos ht]
  exact hQ

/-- **The source reading at a pin is its live or zero pin band.**  Pin independence: two positions
with equal corner bits carry equal bands. -/
theorem tts_source_band_ite {N : ℕ} {A : NoTailRead N} {bit : ℕ → Bool} {p w : ℕ}
    {M : ℕ} (hPI : ∀ k k', 0 < k → k < M → 0 < k' → k' < M → bit k = bit k' →
      oneTailBand A p w k = oneTailBand A p w k')
    {pl pz : ℕ} (hpl : 0 < pl ∧ pl < M) (hpz : 0 < pz ∧ pz < M) (hbl : bit pl = true)
    (hbz : bit pz = false) {j : ℕ} (hj : 0 < j) (hjM : j < M) :
    oneTailBand A p w j = if bit j = true then oneTailBand A p w pl else oneTailBand A p w pz := by
  by_cases h : bit j = true
  · rw [if_pos h]
    exact hPI j pl hj hjM hpl.1 hpl.2 (h.trans hbl.symm)
  · rw [if_neg h]
    have : bit j = false := by simpa using h
    exact hPI j pz hj hjM hpz.1 hpz.2 (this.trans hbz.symm)

/-- **The paired comparison at a pin, from the bands.**  The pair of mate bands equals the pair of
source bands; the mate bands are the normalized inverses of the candidate boards at the pin, the
source bands are live or zero according to the corner bits. -/
theorem tts_hpair_of_bands {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) {N M p w : ℕ} (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hp : w < p) {j : ℕ} (hjM : j < M)
    (G Go : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
    (Lj Loj : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hL : oneTailBand (oneTailOriginalRead H hH hNH false) p w j =
      normalizedInverse G Lj.physicalInverse)
    (hLo : oneTailBand (oneTailOriginalRead H hH hNH true) p w j =
      normalizedInverse Go Loj.physicalInverse)
    (F₁ F₂ Z₁ Z₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (f fo : Bool)
    (hS : oneTailBand (oneTailOriginalRead F hF hNF false) p w j = if f then F₁ else Z₁)
    (hSo : oneTailBand (oneTailOriginalRead F hF hNF true) p w j = if fo then F₂ else Z₂) :
    ((if f then F₁ else Z₁) + (if fo then F₂ else Z₂)) =
      normalizedInverse G Lj.physicalInverse + normalizedInverse Go Loj.physicalInverse := by
  have h := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hp hjM
  simp only at h
  rw [hL, hLo, hS, hSo] at h
  exact h.symm

/-- **Any board with the window's flags has the window as its normalized inverse.**  The gauge is
the cap gauge of the whole, shared by every pin of the reading. -/
theorem tts_read_band_of_flags {D : Diagram} (hD : IsConnectedSkew D) {N M p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (cD : OrdinaryRibbonGridCuts D M p w) {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (hg : wholeCreationCoefficients (cellProfile D).2 hT 0 = 1)
    (L : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hL : ∀ x : Fin (w + 1), (x ∈ L.rows ↔ Xw D ((j * p + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ L.cols ↔ Yw D ((j * p + x.val : ℕ) : ℤ) = 1)) :
    oneTailBand ⟨D, hT⟩ p w j =
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg) L.physicalInverse := by
  obtain ⟨hg', B, hB, hband⟩ := tts_read_band_board hD hT hN hw cD hj hjM
  rw [hband]
  have hr : B.rows = L.rows := by
    ext x; rw [(hB x).1, (hL x).1]
  have hc : B.cols = L.cols := by
    ext x; rw [(hB x).2, (hL x).2]
  exact normalized_inverse_eq_of_board_flags B L _ hr hc

end SkewRestorationBash
