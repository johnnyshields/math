/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAsymmetricChart
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOneTail
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPinFlags

/-!
# Pin words from the local comparisons, with double-zero pins

The direct route of `rs:asymmetric-two-tail`: at every interior pin the actual head of each
reading is a literal board; a live head is the candidate live board, and with no double zero the
other head of a pair lies on the candidate's affine line and is its zero board (the pencil).
Reading the flags of every pin as the closed words of the window gives the pin words.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonPeriod (betaX betaY)

/-- **The pin words from the local comparisons, double-zero pins included.**  A pin where both
source bits are zero has the head of an asymmetric pin: its flags are those of the head at a pin
where one source bit is set, where the pencil applies. -/
theorem tts_pin_words_of_comparisons_all {H U : Diagram} {w M p : ℕ}
    (hH : IsConnectedSkew H) (hU : IsConnectedSkew U) (hp : 0 < p) (hwidth : span U = w)
    (hspan : (span H : ℤ) = (M : ℤ) * (p : ℤ) + w)
    (V Z Vo : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (L Lo : ℤ → OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (s t : Fin (w + 1)) (hs : s ∈ V.rows) (ht : t ∈ V.cols)
    (hZr : Z.rows = V.rows.erase s) (hZc : Z.cols = V.cols.erase t)
    (hV : ∀ c : Fin (w + 1),
      (c ∈ V.rows ↔ (c.val : ℤ) ∈ betaX U) ∧ (c ∈ V.cols ↔ (c.val : ℤ) ∈ betaY U))
    (hL : ∀ j : ℤ, 0 < j → j < M → ∀ c : Fin (w + 1),
      (c ∈ (L j).rows ↔ j * (p : ℤ) + (c.val : ℤ) ∈ betaX H) ∧
        (c ∈ (L j).cols ↔ j * (p : ℤ) + (c.val : ℤ) ∈ betaY H))
    (G Go : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
    (B : PowerSeries CohField) (hB : PowerSeries.constantCoeff B = 1)
    (F₁ F₂ Z₁ Z₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (c₁ c₂ cU : CohField) (hn₁ : c₁ ≠ 0) (hn₂ : c₂ ≠ 0) (hnU : cU ≠ 0)
    (hgap₁ : F₁ - Z₁ = c₁ • coframeTensor w 1 B)
    (hgap₂ : F₂ - Z₂ = c₂ • coframeTensor w 1 B)
    (hgap : normalizedInverse G V.physicalInverse - normalizedInverse G Z.physicalInverse =
      cU • coframeTensor w 1 B)
    (href : F₁ + F₂ =
      normalizedInverse G V.physicalInverse + normalizedInverse Go Vo.physicalInverse)
    (f fo a ao : ℤ → Bool)
    (hcount : ∀ j : ℤ, 0 < j → j < M →
      bitCount (a j) + bitCount (ao j) = bitCount (f j) + bitCount (fo j))
    (hlive : ∀ j : ℤ, 0 < j → j < M → a j = true →
      (L j).rows = V.rows ∧ (L j).cols = V.cols)
    (hliveOpp : ∀ j : ℤ, 0 < j → j < M → ao j = true →
      normalizedInverse Go (Lo j).physicalInverse = normalizedInverse Go Vo.physicalInverse)
    (hpair : ∀ j : ℤ, 0 < j → j < M →
      ((if f j then F₁ else Z₁) + (if fo j then F₂ else Z₂)) =
        normalizedInverse G (L j).physicalInverse + normalizedInverse Go (Lo j).physicalInverse)
    (hdz : ∀ j : ℤ, 0 < j → j < M → f j = false → fo j = false →
      ∃ k : ℤ, 0 < k ∧ k < M ∧ (f k = true ∨ fo k = true) ∧
        (L k).rows = (L j).rows ∧ (L k).cols = (L j).cols) :
    OrdinaryPinWords H U M p w (s.val : ℤ) (t.val : ℤ) := by
  have hflags : ∀ j : ℤ, 0 < j → j < M →
      ((L j).rows = V.rows ∧ (L j).cols = V.cols) ∨
        ((L j).rows = V.rows.erase s ∧ (L j).cols = V.cols.erase t) := by
    have hnd : ∀ j : ℤ, 0 < j → j < M → f j = true ∨ fo j = true → 
        ((L j).rows = V.rows ∧ (L j).cols = V.cols) ∨
          ((L j).rows = V.rows.erase s ∧ (L j).cols = V.cols.erase t) := fun j hj hjM h =>
      ordinary_asymmetric_free_head_flags V Z (L j) Vo (Lo j) s t hZr hZc G Go B hB F₁ F₂ Z₁ Z₂
        c₁ c₂ cU hn₁ hn₂ hnU hgap₁ hgap₂ hgap href (f j) (fo j) (a j) (ao j) h
        (hcount j hj hjM) (hlive j hj hjM) (hliveOpp j hj hjM) (hpair j hj hjM)
    intro j hj hjM
    by_cases h : f j = true ∨ fo j = true
    · exact hnd j hj hjM h
    · have hf : f j = false := by simpa using (not_or.mp h).1
      have hfo : fo j = false := by simpa using (not_or.mp h).2
      obtain ⟨k, hk, hkM, hk', e1, e2⟩ := hdz j hj hjM hf hfo
      rw [← e1, ← e2]
      exact hnd k hk hkM hk'
  exact ordinary_free_head_words hH hU (p := (p : ℤ)) (by exact_mod_cast hp) hwidth hspan V L s t
    hs ht hV hL hflags

end SkewRestorationBash
