-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplMateCol.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplMateCol.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplMateCol.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ActualFlags
import SkewRibbonRecognition.Cofaces.OrdinaryBlocks

/-!
# The mate of a low column of `J`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice` (the low columns of the
skew sum): at a landing whose source `E` satisfies the mate implications, a column \(j\) of \(J\)
with \(\delta < j < v\) has its mate \(j - \delta\) again a column of \(J\) (`mate_col_mem`),
the column analogue of `mate_row_mem`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

set_option maxHeartbeats 1600000 in
/-- **The mate of a low column is a column.** -/
theorem mate_col_mem (L : LandingData) (hM : Mates L.E L.w L.Q) (hW : L.μ.W.Nonempty)
    (hc : L.μ.case = .a) (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hwv : L.w < L.μ.width) {j : ℤ}
    (hj : j ∈ betaY L.μ.E) (hjδ : L.δ < j) (hjv : j < L.μ.width) :
    j - L.δ ∈ betaY L.μ.E := by
  have hμ := L.legal
  have hJ := hμ.1.1
  have hV := L.connV
  obtain ⟨hr, hspJ⟩ := period_span hμ
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hwr := L.w_lt
  have hMV := L.span_ge
  have hEc : IsConnectedSkew L.E := hμ.isConnectedSkew_compose hV
  have hN : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
    MarkedInner.span_compose hV hμ
  have hQ : L.Q = (span L.E : ℤ) - L.w := rfl
  have hw0 : (0 : ℤ) ≤ L.w := Int.natCast_nonneg _
  have hj1 : 1 ≤ j := by omega
  have hY1 : Yw L.μ.E j = 1 := ((mem_betaY_iff_Yw hJ j).1 hj).2.2
  have hper := ((ordinary_period hμ hc hph hW (x := j) hj1 (by omega)).2 (by omega))
  have hY2 : Yw L.μ.E (L.μ.period + j) = 1 := by rw [← hper]; exact hY1
  have hwA : wordA L.μ.E (L.μ.period + j) = 1 := by
    rw [← Yw_of_mem (by omega) (by omega)]; exact hY2
  set yE : ℤ := ((span L.V : ℤ) - 1) * L.μ.period + (L.μ.period + j) with hyE
  have hlast := (hμ.words_compose_last hV (k := yE) (by rw [hyE]; linarith)
    (by unfold LandingData.E at hN; rw [hN, hyE]; linarith)).1
  have hyE' : yE - ((span L.V : ℤ) - 1) * L.μ.period = L.μ.period + j := by rw [hyE]; ring
  rw [hyE', hwA] at hlast
  have hyspan : yE < (span L.E : ℤ) := by rw [hN, hyE]; nlinarith
  have hyY : yE ∈ betaY L.E := by
    refine (mem_betaY_iff_Yw hEc yE).2 ⟨by rw [hyE]; nlinarith, hyspan, ?_⟩
    unfold LandingData.E at hyspan ⊢
    rw [Yw_of_mem (by rw [hyE]; nlinarith) hyspan, hlast]
  have hmate := hM.2 yE hyY (by rw [hQ, hN, hyE]; nlinarith) hyspan
  have e : yE - L.Q = j - L.δ := by rw [hQ, hN, hyE, hδ]; ring
  rw [e] at hmate
  obtain ⟨hm1, hm2, hm3⟩ := (mem_betaY_iff_Yw hEc _).1 hmate
  have hk1 : 1 ≤ j - L.δ := by omega
  have hk2 : j - L.δ ≤ L.μ.period - 1 := by omega
  have hmspan : j - L.δ < (span L.E : ℤ) := hm2
  unfold LandingData.E at hm3 hmspan
  rw [Yw_of_mem hk1 hmspan, hμ.wordA_compose_first hV hk1 hk2] at hm3
  refine (mem_betaY_iff_Yw hJ _).2 ⟨by omega, by rw [hspJ]; omega, ?_⟩
  rw [Yw_of_mem hk1 (by rw [hspJ]; omega), hm3]

end SkewRibbonRecognition
