/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedChart.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedMiddleChart

/-!
# `lem:tied` on a ribbon chart: the three intervals

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "Combining the three intervals proves the inclusion."

`lem_tied_chart`: for an internal head `t` of a ribbon chart the selected columns of the mate head, in
the plus reading and in the minus reading, over the whole window `[t p, t p + w]` are selected columns
of the initial head (with `0` restored).  The leading interval `[0, d]` is `lem_tied_leading_chart_mate`,
the middle `[d + 1, w - d - 1]` is `lem_tied_middle_chart` (equal selections), and the trailing interval
`[w - d, w]` is the input `hTrail`: the plus-read columns of the trailing window, equivalently the
plus-read rows of the leading window of the reflected head, compared with the initial ones.  The
leading interval compares the two readings against the initial window through the gauge `U` of the
plus board, and its reflection gives the rows of the trailing window against the terminal head; the
trailing columns are not a consequence of the pole at `h_d`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem winEmb_val {m a w : ℕ} (hw : a + (w + 1) ≤ m + 1) (x : Fin (w + 1)) :
    ((winEmb a w hw x : Fin (m + 1)) : ℕ) = a + x := rfl

/-- **`lem:tied`, the three intervals.** -/
theorem lem_tied_chart {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d w' : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hw' : χ.ω.width = 2 * d + 2 + w')
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1)))
    (hwfull : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1)
    -- the tied signatures of the mate
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d (by omega) CH ∧
        Fin.last d ∈ winSel (t * p) d (by omega) IH ∧
        NoStart (winSel (t * p) d (by omega) CH) (winSel (t * p) d (by omega) IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d (by omega) CH' ∧
        Fin.last d ∈ winSel (t * p) d (by omega) IH' ∧
        NoStart (winSel (t * p) d (by omega) CH') (winSel (t * p) d (by omega) IH'))
    (hassoc : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    -- the mate's end traces agree
    (hΔ : ∀ v, v < w' + 1 →
      Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
            (d + 1 + span χ.D * p) (d + 1 + span χ.D * p) (w' + 1)) =
        Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
            (d + 1 + 0 * p) (d + 1 + 0 * p) (w' + 1)))
    -- the trailing interval
    (hTrail : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (∀ x : Fin (χ.ω.width + 1), χ.ω.width - d ≤ (x : ℕ) → x ∈ winSel (t * p) χ.ω.width hwfull CH →
        winEmb 0 χ.ω.width (by omega) x ∈ CH) ∧
      (∀ x : Fin (χ.ω.width + 1), χ.ω.width - d ≤ (x : ℕ) →
        x ∈ winSel (t * p) χ.ω.width hwfull (IH.map Fin.revPerm.toEmbedding) →
        winEmb 0 χ.ω.width (by omega) x ∈ IH.map Fin.revPerm.toEmbedding)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (χ.ω.width + 1), x ≠ 0 → x ∈ winSel (t * p) χ.ω.width hwfull CH →
        winEmb 0 χ.ω.width (by omega) x ∈ CH) ∧
      (∀ x : Fin (χ.ω.width + 1), x ≠ 0 →
        x ∈ winSel (t * p) χ.ω.width hwfull (IH.map Fin.revPerm.toEmbedding) →
        winEmb 0 χ.ω.width (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  have hdw : d + 1 ≤ χ.ω.width := by omega
  have hw : t * p + (d + 1) ≤ Prof.span PF + 1 := by omega
  obtain ⟨CH, IH, hH, hl1, hl2⟩ := lem_tied_leading_chart_mate hchart hF' hD PF PH v hFeq hS hm ht1 ht
    hd0 hdw hnosp hcutM hw hspanp hspanm hassoc
  have hwi : d + 1 + t * p + (w' + 1) ≤ Prof.span PF + 1 := by omega
  have hw0 : d + 1 + (w' + 1) ≤ Prof.span PF + 1 := by
    have : 0 ≤ t * p := Nat.zero_le _
    omega
  obtain ⟨CH2, IH2, hH2, ⟨m1, -⟩, ⟨m3, -⟩⟩ := lem_tied_middle_chart hchart hF' hD PF PH v hFeq hS hm
    ht1 ht hd0 hw' hnosp hcutM hΔ hwi hw0
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hH2 hH
  obtain ⟨hT1, hT2⟩ := hTrail CH2 IH2 hH
  refine ⟨CH2, IH2, hH, ?_, ?_⟩
  · intro x hx0 hx
    by_cases h1 : (x : ℕ) ≤ d
    · obtain ⟨h, hh⟩ := hl1 ⟨x, by omega⟩ (fun h => hx0 (by ext; simpa using congrArg Fin.val h))
        (by rw [mem_winSel_iff] at hx ⊢; exact hx)
      exact (by simpa [winEmb] using hh)
    · by_cases h2 : χ.ω.width - d ≤ (x : ℕ)
      · exact hT1 x h2 hx
      · -- middle
        have hy : (x : ℕ) - (d + 1) < w' + 1 := by omega
        have hmem : (⟨(x : ℕ) - (d + 1), hy⟩ : Fin (w' + 1)) ∈
            winSel (d + 1 + t * p) w' hwi CH2 := by
          rw [mem_winSel_iff] at hx ⊢
          have : winEmb (d + 1 + t * p) w' hwi ⟨(x : ℕ) - (d + 1), hy⟩ =
              winEmb (t * p) χ.ω.width hwfull x := by
            apply Fin.ext; simp only [winEmb]; omega
          rw [this]; exact hx
        rw [m1] at hmem
        rw [mem_winSel_iff] at hmem
        have : winEmb (d + 1) w' hw0 ⟨(x : ℕ) - (d + 1), hy⟩ = winEmb 0 χ.ω.width (by omega) x := by
          apply Fin.ext; simp only [winEmb]; omega
        rwa [this] at hmem
  · intro x hx0 hx
    by_cases h1 : (x : ℕ) ≤ d
    · obtain ⟨h, hh⟩ := hl2 ⟨x, by omega⟩ (fun h => hx0 (by ext; simpa using congrArg Fin.val h))
        (by rw [mem_winSel_iff] at hx ⊢; exact hx)
      exact (by simpa [winEmb] using hh)
    · by_cases h2 : χ.ω.width - d ≤ (x : ℕ)
      · exact hT2 x h2 hx
      · have hy : (x : ℕ) - (d + 1) < w' + 1 := by omega
        have hmem : (⟨(x : ℕ) - (d + 1), hy⟩ : Fin (w' + 1)) ∈
            winSel (d + 1 + t * p) w' hwi (IH2.map Fin.revPerm.toEmbedding) := by
          rw [mem_winSel_iff] at hx ⊢
          have : winEmb (d + 1 + t * p) w' hwi ⟨(x : ℕ) - (d + 1), hy⟩ =
              winEmb (t * p) χ.ω.width hwfull x := by
            apply Fin.ext; simp only [winEmb]; omega
          rw [this]; exact hx
        rw [m3] at hmem
        rw [mem_winSel_iff] at hmem
        have : winEmb (d + 1) w' hw0 ⟨(x : ℕ) - (d + 1), hy⟩ = winEmb 0 χ.ω.width (by omega) x := by
          apply Fin.ext; simp only [winEmb]; omega
        rwa [this] at hmem

end SkewRestorationClock.Operators
