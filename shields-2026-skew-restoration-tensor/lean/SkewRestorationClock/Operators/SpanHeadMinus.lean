/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadMinus.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SpanHeadAbs
import SkewRestorationClock.Operators.SpanHeadChartMain

/-!
# `lem:span-head` on a chart, the other reading spanning

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): the mirror of `lem_span_head_main` in which only the minus head of
the mate spans.  It is `lem_span_head_abs` on the boards `antiT L_F`, `antiT L_H`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **`lem:span-head`** on a chart with only the minus head of the mate spanning. -/
theorem lem_span_head_main_minus {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D)
    (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hwid : w = χ.ω.width) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    -- the plus head omits column `0`
    (hnonp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (w + 1)) ∉ winSel (t * p) w hw CH)
    -- the minus head spans with no start inside
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH' ∧ Fin.last w ∈ winSel (t * p) w hw IH' ∧
        NoStart (winSel (t * p) w hw CH') (winSel (t * p) w hw IH'))
    -- the residue of the source sum at the pole of the minus head: one occurrence
    (hZ1 : ∀ {n' : ℕ} (P' : Profile n') (hs' : Prof.span P' = w),
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) =
        hs' ▸ Prof.fullPaddedInverse P' →
      ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q) →
      ι (borderChi (mulMat w jtSeries) (hs' ▸ Prof.properPaddedInverse P') 0 (Fin.last w)) =
        HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK) →
      SourceResidue PF (t * p) w 1 ι) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : w + 1 ≤ Prof.span PF + 1,
          winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨_, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS ht
  obtain ⟨_, -, ⟨c0, c0', c0a, c0a'⟩⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS (show 0 < span χ.D by omega)
  have e : t * p + χ.ω.width + 1 = t * p + (w + 1) := by omega
  have e0 : 0 * p + χ.ω.width + 1 = w + 1 := by omega
  rw [e] at cF' cFa' cH' cHa'
  rw [e0] at c0' c0a'
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hF'', h0F', hlF'⟩ := board_antiT hF h0F hlF
  obtain ⟨hm0, hml, hmstart⟩ := hspanm _ _ hH'
  obtain ⟨n', P', hs', hhead, hCs, hIs⟩ := window_profile hw0 hw hH' cHa cHa' hm0 hml hmstart
  have hZ0 := hZ1 P' hs' hhead
  subst hs'
  obtain ⟨c, ι, hι, hχ⟩ := exists_pole_expansion_any P'
  obtain ⟨CH₂, IH₂, hH₂, hp⟩ := lem_span_head_abs (m := Prof.span PF) (a := t * p)
    (LF := antiT (Prof.properPaddedInverse PF)) (LH := antiT (hm ▸ Prof.properPaddedInverse PH))
    hF'' hH' h0F' h0H' hlF' hlH'
    (by
      simp only [antiT_antiT]
      exact (add_comm _ _).trans (hK.trans (add_comm _ _)))
    P' ι c hι hw cFa cFa' (by rw [antiT_antiT]; exact cF) (by rw [antiT_antiT]; exact cF')
    cHa cHa' (by rw [antiT_antiT]; exact cH) (by rw [antiT_antiT]; exact cH') c0a' (by
      rw [antiT_antiT]; exact c0')
    hhead
    (fun CH₂ IH₂ h₂ => by
      rw [(padded_sel_unique h₂ hH').1, ← Prof.selC_self P']; exact hCs)
    (fun CH₂ IH₂ h₂ => by
      rw [(padded_sel_unique h₂ hH').2, ← Prof.selI_self P']; exact hIs)
    1 hχ (by simp)
    (by
      intro CH' IH' h'
      rw [antiT_antiT] at h'
      rw [(padded_sel_unique h' hH).1]
      exact hnonp CH IH hH)
    (by
      intro i j
      obtain ⟨φ, hφ⟩ := hZ0 c ι hι hχ i j
      refine ⟨φ, ?_⟩
      simp only [antiT_antiT]
      rw [add_comm, hφ, one_mul])
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH'
  refine ⟨CH, IH, hH, ?_⟩
  intro x hx0 hx
  have hx' : x ∈ insert 0 (Finset.univ.image (Prof.properCol P')) := by
    rw [← Prof.selC_self P', ← hCs]; exact hx
  rcases Finset.mem_insert.mp hx' with h | h
  · exact absurd h hx0
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
    exact hp j

end SkewRestorationClock.Operators
