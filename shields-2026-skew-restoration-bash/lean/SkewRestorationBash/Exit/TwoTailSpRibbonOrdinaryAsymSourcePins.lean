/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourcePins
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBand
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerBits

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymSourcePins.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# A live pin and a zero pin of each source reading among `j` and `M - j`

At an asymmetric pin `j` the source's two bits differ, and the bit of the turned reading at `k` is
the bit of the forward reading at `M - k`.  So each reading is live at one of `j`, `M - j` and zero
at the other.
-/

namespace SkewRestorationBash

variable (W : SkewGluing.Diagram)
include W

open SkewGluing

/-- Each source reading has a live pin and a zero pin among `j` and `span D - j`. -/
theorem tts_source_pins_exist {F D : Diagram} {N : ℕ} (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) {hF : IsConnectedSkew F} {hNF : span F = N + 1}
    {p w : ℕ} (hSrc : TTSourceCornerBitsAreLive W F D hF hNF p w (span D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hAs : ordinarySourceLiveBit D j ≠ ordinarySourceLiveBit (rotate D) j) (σ : Bool) :
    ∃ pl pz : ℕ, (pl = j ∨ pl = span D - j) ∧ (pz = j ∨ pz = span D - j) ∧
      ttCornerBit W (oneTailOriginalRead F hF hNF σ) p w pl = true ∧
      ttCornerBit W (oneTailOriginalRead F hF hNF σ) p w pz = false := by
  have hmj : 0 < span D - j := by omega
  have hmjM : span D - j < span D := by omega
  have hbit : ∀ τ k, 0 < k → k < span D →
      ttCornerBit W (oneTailOriginalRead F hF hNF τ) p w k = sourceBits D τ k := fun τ k hk hkM =>
    hSrc τ k hk hkM
  have hT : ∀ k, 0 < k → k < span D →
      ordinarySourceLiveBit (rotate D) k = ordinarySourceLiveBit D ((span D - k : ℕ) : ℤ) :=
    fun k hk hkM => turned_bit_eq_forward hD hI hk hkM
  have hAs' := asymmetric_mirror hD hI hj hjM hAs
  -- the bits of both readings at `j` and `span D - j`
  have e1 : ordinarySourceLiveBit (rotate D) j = ordinarySourceLiveBit D ((span D - j : ℕ) : ℤ) :=
    hT j hj hjM
  have e2 : ordinarySourceLiveBit (rotate D) (((span D - j : ℕ)) : ℤ) =
      ordinarySourceLiveBit D (j : ℤ) := by
    have := hT (span D - j) hmj hmjM
    rw [show span D - (span D - j) = j by omega] at this
    exact this
  have hne : ordinarySourceLiveBit D j ≠ ordinarySourceLiveBit D ((span D - j : ℕ) : ℤ) :=
    fun h => hAs (h.trans e1.symm)
  cases hx : ordinarySourceLiveBit D j <;> cases hy : ordinarySourceLiveBit D ((span D - j : ℕ) : ℤ)
  · exact absurd (hx.trans hy.symm) hne
  · -- forward: live at `span D - j`, zero at `j`; turned: live at `j`, zero at `span D - j`
    cases σ
    · refine ⟨span D - j, j, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
      · rw [hbit false _ hmj hmjM]; simpa [sourceBits] using hy
      · rw [hbit false _ hj hjM]; simpa [sourceBits] using hx
    · refine ⟨j, span D - j, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
      · rw [hbit true _ hj hjM]; simp only [sourceBits, Bool.true_eq_false, ite_true]; rw [e1]; exact hy
      · rw [hbit true _ hmj hmjM]; simp only [sourceBits, ite_true]; rw [e2]; exact hx
  · cases σ
    · refine ⟨j, span D - j, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
      · rw [hbit false _ hj hjM]; simpa [sourceBits] using hx
      · rw [hbit false _ hmj hmjM]; simpa [sourceBits] using hy
    · refine ⟨span D - j, j, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
      · rw [hbit true _ hmj hmjM]; simp only [sourceBits, ite_true]; rw [e2]; exact hx
      · rw [hbit true _ hj hjM]; simp only [sourceBits, ite_true]; rw [e1]; exact hy
  · exact absurd (hx.trans hy.symm) hne

end SkewRestorationBash
