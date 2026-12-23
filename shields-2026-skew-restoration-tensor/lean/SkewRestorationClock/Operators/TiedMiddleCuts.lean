/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedMiddleCuts.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedMiddle
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# The cuts of the source around the middle windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "Thus the two cuts separating the middle `[d + 1, w - d - 1]` hold through
both ends."

If the word of the source has height `1` at `i p + d` and `i p + (w - d - 1)` for every `i ≤ M` (the
cuts at the two ends of the middle of every head, the initial and terminal heads included), at
`p - 1` and at `(M - 1) p + w`, then the proper board of the source and its turn have the cuts of the
chain of windows `d + 1 + i p`, `0 ≤ i ≤ M`, of length `w - 2 d - 1` (`chainCuts_of_heights`), the
hypothesis `ChainCuts` of `tied_middle_flags`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The cuts of the source and its turn at both ends of the middle windows, from heights.** -/
theorem middle_isCuts_of_heights {r : ℕ} (PF : Profile (r + 1)) {M p w d : ℕ}
    (hspan : Prof.span PF = M * p + w) (hdw : 2 * d + 2 ≤ w)
    (hH : ∀ i ≤ M, heightB PF.cells (i * p + d) = 1 ∧ heightB PF.cells (i * p + (w - d - 1)) = 1) :
    ∀ i, i ≤ M → (IsCut (Prof.properPaddedInverse PF) (d + 1 + i * p) ∧
      IsCut (Prof.properPaddedInverse PF) (d + 1 + i * p + (w - 2 * d - 1))) ∧
      (IsCut (antiT (Prof.properPaddedInverse PF)) (d + 1 + i * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (d + 1 + i * p + (w - 2 * d - 1))) := by
  have hip : ∀ i, i ≤ M → i * p ≤ M * p := fun i hi => Nat.mul_le_mul_right p hi
  have hplus : ∀ i, i ≤ M → IsCut (Prof.properPaddedInverse PF) (d + 1 + i * p) ∧
      IsCut (Prof.properPaddedInverse PF) (d + 1 + i * p + (w - 2 * d - 1)) := by
    intro i hi
    have := hip i hi
    refine ⟨isCut_properPadded PF (by omega) (by omega) ?_,
      isCut_properPadded PF (by omega) (by omega) ?_⟩
    · rw [show d + 1 + i * p - 1 = i * p + d by omega]; exact (hH i hi).1
    · rw [show d + 1 + i * p + (w - 2 * d - 1) - 1 = i * p + (w - d - 1) by omega]
      exact (hH i hi).2
  have hminus : ∀ i, i ≤ M → IsCut (antiT (Prof.properPaddedInverse PF)) (d + 1 + i * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (d + 1 + i * p + (w - 2 * d - 1)) := by
    intro i hi
    have hMi := hip (M - i) (Nat.sub_le M i)
    have hmi : (M - i) * p + i * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    refine ⟨isCut_antiT_of _ (by omega) ?_, isCut_antiT_of _ (by omega) ?_⟩
    · refine isCut_properPadded PF (by omega) (by omega) ?_
      rw [show Prof.span PF + 1 - (d + 1 + i * p) - 1 = (M - i) * p + (w - d - 1) by omega]
      exact (hH (M - i) (Nat.sub_le M i)).2
    · refine isCut_properPadded PF (by omega) (by omega) ?_
      rw [show Prof.span PF + 1 - (d + 1 + i * p + (w - 2 * d - 1)) - 1 = (M - i) * p + d by omega]
      exact (hH (M - i) (Nat.sub_le M i)).1
  intro i hi
  exact ⟨hplus i hi, hminus i hi⟩

/-- **The chain cuts of the source around the middle windows, from heights.** -/
theorem chainCuts_of_heights {r : ℕ} (PF : Profile (r + 1)) {M p w d : ℕ} (hp : 1 ≤ p)
    (hspan : Prof.span PF = M * p + w) (hdw : 2 * d + 2 ≤ w) (hM : 1 ≤ M)
    (hH : ∀ i ≤ M, heightB PF.cells (i * p + d) = 1 ∧ heightB PF.cells (i * p + (w - d - 1)) = 1)
    (hpre : heightB PF.cells (p - 1) = 1) (hlast : heightB PF.cells ((M - 1) * p + w) = 1) :
    ChainCuts (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) p (w - 2 * d - 1)
        (d + 1) M ∧
      ChainCuts (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) p
        (w - 2 * d - 1) (d + 1) M := by
  have hip : ∀ i, i ≤ M → i * p ≤ M * p := fun i hi => Nat.mul_le_mul_right p hi
  have hcuts := middle_isCuts_of_heights PF hspan hdw hH
  have hplus := fun i hi => (hcuts i hi).1
  have hminus := fun i hi => (hcuts i hi).2
  have hp1 : IsCut (Prof.properPaddedInverse PF) p := by
    refine isCut_properPadded PF hp (by have := hip 1 hM; omega) ?_
    exact hpre
  have hp2 : IsCut (antiT (Prof.properPaddedInverse PF)) p := by
    refine isCut_antiT_of _ (by have := hip 1 hM; omega) ?_
    refine isCut_properPadded PF (by have := hip (M - 1) (by omega); have := hip 1 hM; omega)
      (by omega) ?_
    have e : Prof.span PF + 1 - p - 1 = (M - 1) * p + w := by
      have : (M - 1) * p + p = M * p := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    rw [e]; exact hlast
  exact ⟨⟨cutAt_projOp_of_isCut _ _ hp1, fun i hi => cutAt_projOp_of_isCut _ _ (hplus i hi).1,
      fun i hi => cutAt_projOp_of_isCut _ _ (hplus i hi).2⟩,
    ⟨cutAt_projOp_of_isCut _ _ hp2, fun i hi => cutAt_projOp_of_isCut _ _ (hminus i hi).1,
      fun i hi => cutAt_projOp_of_isCut _ _ (hminus i hi).2⟩⟩

end SkewRestorationClock.Operators
