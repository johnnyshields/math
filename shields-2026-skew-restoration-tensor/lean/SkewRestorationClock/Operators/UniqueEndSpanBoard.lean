/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndSpanBoard.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndStart
import SkewRestorationClock.Operators.UniqueEndSpan

/-!
# The bare first rows of the mate heads from those of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, nonspanning heads): "Thus the paired first row fixes `d` ... on the mate, by partial
fractions at the largest span."

`mate_row0_vanish`: at a cut window of the four readings, if the bare first rows of the source heads
have no entry above `d`, neither have those of the mate heads (`hf`, the common paired first row of
`enter_observed_first`, and `row0_vanish_above`).  This is `hrow`/`hspan` of the mate from the
definition of `d` on the source.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix Finset

theorem mate_row0_vanish {m w a d : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I} {eF : CF ≃ IF}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hws : a + (w + 1) ≤ m + 1) (hi1 : 1 ≤ a)
    (ca : IsCut L a) (caw : IsCut L (a + (w + 1)))
    (ka : IsCut (antiT L) a) (kaw : IsCut (antiT L) (a + (w + 1)))
    (fa : IsCut LF a) (faw : IsCut LF (a + (w + 1)))
    (ga : IsCut (antiT LF) a) (gaw : IsCut (antiT LF) (a + (w + 1)))
    (cH0 : IsCut L (w + 1)) (cK0 : IsCut (antiT L) (w + 1)) (cF0 : IsCut LF (w + 1))
    (cG0 : IsCut (antiT LF) (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF hF hws fa faw).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT hF h0F hlastF).1 hws ga gaw).L 0 y = 0) :
    (∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws ca caw).L 0 y = 0) ∧
    (∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws ka kaw).L 0 y = 0) := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hf, -⟩ := enter_observed_first hF hL h0F h0 hlastF hlast hχ hws fa faw cF0 ga gaw cG0 ca
    caw cH0 ka kaw cK0 hi1 hvar
  have hsum : ∀ y : ℕ, dDiag (mulMat w (unitU m L jtSeries)⁻¹ *
        (HeadBoard.ofWindow he hweak hL hws ca caw).L * mulMat w (valueV m L jtSeries)) y 0 +
      dDiag (mulMat w (unitU m (antiT L) jtSeries)⁻¹ *
        (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' hws ka kaw).L *
        mulMat w (valueV m (antiT L) jtSeries)) y 0 =
      dDiag (mulMat w (unitU m LF jtSeries)⁻¹ *
        (HeadBoard.ofWindow heF hwF hF hws fa faw).L * mulMat w (valueV m LF jtSeries)) y 0 +
      dDiag (mulMat w (unitU m (antiT LF) jtSeries)⁻¹ *
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' hws ga gaw).L *
        mulMat w (valueV m (antiT LF) jtSeries)) y 0 := by
    intro y
    rw [← projOp_head he hweak hL h0 hws ca caw,
      ← projOp_head (turnPair_mono e he) (turnPair_weak e hweak) hL' h0' hws ka kaw,
      ← projOp_head heF hwF hF h0F hws fa faw,
      ← projOp_head (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' h0F' hws ga gaw]
    by_cases hy : y ≤ w
    · exact dDiag_sum_of_first hy hf
    · unfold dDiag
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  exact row0_vanish_above _ _ _ _ _ _ _ _ _ _ _ _ (gauge_inv_const hL h0) (valueV_const hL h0)
    (gauge_inv_const hL' h0') (valueV_const hL' h0') (gauge_inv_const hF h0F) (valueV_const hF h0F)
    (gauge_inv_const hF' h0F') (valueV_const hF' h0F') hsum d hrS hrT |> fun h =>
    ⟨fun y hy => (h y hy).1, fun y hy => (h y hy).2⟩

end SkewRestorationClock.Operators
