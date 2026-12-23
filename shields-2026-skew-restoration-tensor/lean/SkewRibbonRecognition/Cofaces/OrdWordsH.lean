-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdWordsH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdWordsH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdWordsH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.TwoCopyOrdinary
import SkewRibbonRecognition.Cofaces.EmptyLandingRows

/-!
# The boundary words of a case-(a) finer, ordinary or empty

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:empty-chart`: the
closed words of the finer `J = μ.E` at phases `(s, t)`, in the shape of `ordWords` for the phases
of `HasPhases`.  At an empty finer `v = s = t = 0` and `N_J = r`, so the row `r = N_J` is a row of
`J` and the column word has `Y_J(0) = 1`; the two fields of `ordWords` that say otherwise read
`Xw r = [s = 0]` and `Yw v = [v = 0]` here, and `1 ≤ s`, `1 ≤ v`, `t < v` weaken to `0 ≤ s`,
`0 ≤ v`, `t ≤ v`.

* `ordWordsH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {μ : MarkedInner} {s t : ℤ}

/-- **The boundary words of a case-(a) finer, in closed words.** -/
theorem ordWordsH (hμ : μ.IsLegal) (hca : μ.case = .a) (hph : μ.HasPhases s t) :
    0 ≤ s ∧ s ≤ μ.width ∧ 0 ≤ t ∧ t ≤ μ.width ∧ 0 ≤ (μ.width : ℤ) ∧
      (μ.width : ℤ) < μ.period ∧ (span μ.E : ℤ) = μ.period + μ.width ∧
      Xw μ.E μ.period = (if s = 0 then 1 else 0) ∧
      (∀ b : ℤ, 1 ≤ b → b < μ.width → Xw μ.E (μ.period + b) = Xw μ.E b + if b = s then 1 else 0) ∧
      Xw μ.E s = 0 ∧ Xw μ.E (μ.period + μ.width) = 1 ∧
      Yw μ.E μ.period = (if 0 < t then 1 else 0) ∧
      (∀ b : ℤ, 1 ≤ b → b < μ.width → Yw μ.E (μ.period + b) = Yw μ.E b - if b = t then 1 else 0) ∧
      Yw μ.E t = 1 ∧ Yw μ.E μ.width = (if μ.width = 0 then 1 else 0) ∧
      hwd μ.E μ.width = 1 ∧ hwd μ.E (μ.period - 1) = 1 ∧
      (∀ k, 0 ≤ k → k < μ.period + μ.width → 1 ≤ hwd μ.E k) := by
  rcases hph with ⟨hW, hs0, ht0⟩ | ⟨hW, hphi⟩
  · have hv0 : μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW
    have hJ : IsConnectedSkew μ.E := hμ.1.1
    obtain ⟨hr, hsp⟩ := period_span hμ
    have hsp' : (span μ.E : ℤ) = μ.period + μ.width := hsp
    have hheights := mixed_heights hμ
    have hspan1 : 1 ≤ (span μ.E : ℤ) := by omega
    have hXspan : Xw μ.E μ.period = 1 := by
      rw [← show (span μ.E : ℤ) = μ.period by rw [hsp', hv0]; simp]; exact Xw_span hspan1
    have hYspan : Yw μ.E μ.period = 0 := by
      rw [← show (span μ.E : ℤ) = μ.period by rw [hsp', hv0]; simp]; exact Yw_span hspan1
    have hwz : (μ.width : ℤ) = 0 := by rw [hv0]; rfl
    subst hs0 ht0
    refine ⟨le_rfl, by omega, le_rfl, by omega, by omega, by omega, hsp', ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, hheights.1, hheights.2.1, fun k hk0 hk1 => hwd_pos hJ hk0 (by omega)⟩
    · rw [hXspan]; simp
    · intro b hb1 hbv; omega
    · exact Xw_zero _
    · rw [hwz, add_zero, hXspan]
    · rw [hYspan]; simp
    · intro b hb1 hbv; omega
    · exact Yw_zero _
    · rw [hwz, Yw_zero]; simp [hv0]
  · obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, hXr, hcopy, hXs, hXN, hYr, hcopyY, hYt, hYv, hv,
      hr, hpos⟩ := ordWords hμ hW hca hphi
    refine ⟨by omega, hsv, ht0, by omega, by omega, hvr, hsp, ?_, hcopy, hXs, hXN, hYr, hcopyY,
      hYt, ?_, hv, hr, hpos⟩
    · rw [hXr, if_neg (by omega)]
    · rw [hYv, if_neg (by omega)]

end SkewRibbonRecognition
