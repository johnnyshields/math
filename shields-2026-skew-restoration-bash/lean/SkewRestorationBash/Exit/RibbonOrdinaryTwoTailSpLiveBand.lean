/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLiveU
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPair
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLive

/-!
# The live band is the candidate

If the closed words of the window of a reading at a pin are those of a translate of the overlap `U`,
then the band of the reading at that pin is the normalized physical inverse of the candidate live
board `V` whose flags are those of `U`.  With `tts_live_words_of_export` this is the statement
`(LB)` that closes the live hypotheses of `tts_pin_words_of_comparisons`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe (CohField)

/-- **(LB).**  The band of a reading at a pin whose window words are those of a translate of `U` is
the normalized inverse of the candidate board `V`, in the cap gauge of the whole. -/
theorem tts_live_band_eq_candidate {N M p w : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (hN : N + 1 = M * p + w) (hw : w < p)
    (cD : OrdinaryRibbonGridCuts D.diagram M p w) {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (hg : wholeCreationCoefficients (cellProfile D.diagram).2 D.top 0 = 1)
    {U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = w)
    (V : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hV : ∀ i : Fin (w + 1),
      (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U))
    (u : ℤ × ℤ)
    (hwords : ∀ c : ℕ, c ≤ w →
      Xw D.diagram ((j * p + c : ℕ) : ℤ) = Xw (translate u U) c ∧
      Yw D.diagram ((j * p + c : ℕ) : ℤ) = Yw (translate u U) c) :
    oneTailBand D p w j =
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg) V.physicalInverse := by
  have hT := D.top
  have hflags : ∀ x : Fin (w + 1),
      (x ∈ V.rows ↔ Xw D.diagram ((j * p + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ V.cols ↔ Yw D.diagram ((j * p + x.val : ℕ) : ℤ) = 1) := by
    intro x
    have hxw : x.val ≤ w := Nat.lt_succ_iff.mp x.isLt
    obtain ⟨hX, hY⟩ := hwords x.val hxw
    rw [hX, hY, (words_of_translate hU u (by rw [hUw]; exact hxw)).1,
      (words_of_translate hU u (by rw [hUw]; exact hxw)).2]
    refine ⟨(hV x).1.trans ?_, (hV x).2.trans ?_⟩
    · rw [SkewRibbonPeriod.mem_betaX_iff_Xw hU]
      constructor
      · rintro ⟨-, -, h⟩; exact h
      · intro h
        have hx0 : x.val ≠ 0 := by
          intro h0; rw [h0, Nat.cast_zero, Xw_zero] at h; exact absurd h (by norm_num)
        exact ⟨by omega, by rw [hUw]; exact_mod_cast hxw, h⟩
    · rw [SkewRibbonPeriod.mem_betaY_iff_Yw hU]
      constructor
      · rintro ⟨-, -, h⟩; exact h
      · intro h
        have hxlt : x.val < w := by
          rcases Nat.lt_or_eq_of_le hxw with h' | h'
          · exact h'
          · exfalso
            rw [h', ← hUw, Yw_span (span_pos hU)] at h
            exact absurd h (by norm_num)
        exact ⟨by omega, by rw [hUw]; exact_mod_cast hxlt, h⟩
  exact tts_read_band_of_flags hD hT hN hw cD hj hjM hg V hflags

end SkewRestorationBash
