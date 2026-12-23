/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadSource.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SourceResidue
import SkewRestorationClock.Operators.SpanHeadMinus
import SkewRestorationClock.Operators.HeadsSrcCorner

/-!
# `lem:span-head` on a chart, with the source residue derived

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).

`lem_span_head_main_src` and `lem_span_head_main_minus_src` are `lem_span_head_main` and
`lem_span_head_main_minus` with the residue of the source sum (`hZ1`, `hZ2`) derived from
`source_residue`.  Which source heads span, and with which terminal Schur complement, is derived
from the common sum of the corners (`source_corners_one_spans`, `source_corners_one_spans_minus`,
`source_corners_both_span`).  The named inputs are the inclusions of `lem:include` for the source
selections (both readings, windows `a` and the reflected window) and, when both mate heads span,
the equality `hchieq` of their terminal Schur complements.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **`lem:span-head`** on a chart with the plus head of the mate spanning, the source residue
derived.  The named inputs are the source inclusions `hsrcIncl` and, when both mate heads span, the
equality `hchieq` of their terminal Schur complements. -/
theorem lem_span_head_main_src {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D)
    (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hwid : w = χ.ω.width) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH ∧ Fin.last w ∈ winSel (t * p) w hw IH ∧
        NoStart (winSel (t * p) w hw CH) (winSel (t * p) w hw IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' → (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH' →
      Fin.last w ∈ winSel (t * p) w hw IH' ∧
        NoStart (winSel (t * p) w hw CH') (winSel (t * p) w hw IH'))
    -- the inclusions of `lem:include` for the source selections, both readings
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    -- the terminal Schur complements of the two mate heads agree when both span
    (hchieq : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w)
      (hs' : Prof.span P' = w),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) = hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) =
        hs' ▸ Prof.fullPaddedInverse P' →
      coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) =
        coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw CH →
        ∃ h : w + 1 ≤ Prof.span PF + 1, winEmb 0 w (by omega) x ∈ CH) ∧
      ((0 : Fin (w + 1)) ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : w + 1 ≤ Prof.span PF + 1,
          winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨_, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS ht
  obtain ⟨_, ⟨f0, f0', f0a, f0a'⟩, -⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS (show 0 < span χ.D by omega)
  have e : t * p + χ.ω.width + 1 = t * p + (w + 1) := by omega
  have e0 : 0 * p + χ.ω.width + 1 = w + 1 := by omega
  rw [e] at cF' cFa'
  rw [e0] at f0' f0a'
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF h0F hlF
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlH
  have hIn := hsrcIncl CF IF hF
  have ha : t * p + (w + 1) + (Prof.span PF + 1 - (t * p + (w + 1))) = Prof.span PF + 1 := by omega
  have key : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK)
      (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q)
      (kp km : KK)
      (hcp : ι (blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w)) =
        HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C kp))
      (hcm : ι (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) 0
        (Fin.last w)) =
        HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C km)),
      SourceResidue PF (t * p) w (kp + km) ι := fun c ι hι kp km hcp hcm =>
    source_residue PF hw0 ha hF h0F hlF cF cF' f0' cFa cFa' f0a' hIn.1 hIn.2.1 hIn.2.2.1
      hIn.2.2.2 ι c hι kp km hcp hcm
  refine lem_span_head_main hchart hF' hD PF PH v hFeq hS ht hm hwid hw0 hw hspanp hspanm hchieq
    ?_ ?_
  · intro n P hs hhead hnon c ι hι hχ
    have hd0 := corner_zero_of_omit hw hH' (hnon _ _ hH') (Fin.last w)
    rcases source_corners_one_spans hchart hF' hD PF PH v hFeq hS ht hm hwid hw0 hw P hs hhead
      hd0 with ⟨⟨n', PS, hs'', hblk, hchi⟩, hb⟩ | ⟨ha0, ⟨n', PS, hs'', hblk, hchi⟩⟩
    · have := key c ι hι 1 0
        (srcSpans_corner P hs ⟨n', PS, hs'', hblk, hchi⟩ ι hχ) (by rw [hb]; simp)
      rwa [add_zero] at this
    · have := key c ι hι 0 1 (by rw [ha0]; simp)
        (srcSpans_corner P hs ⟨n', PS, hs'', hblk, hchi⟩ ι hχ)
      rwa [zero_add] at this
  · intro n n' P P' hs hs' hhead hheadm c ι hι hχ
    have hPP := hchieq P P' hs hs' hhead hheadm
    obtain ⟨m₁, m₂, S₁, S₂, h₁, h₂, e₁, e₂, hcases⟩ :=
      source_corners_both_span hchart hF' hD PF PH v hFeq hS ht hm hwid hw0 hw P P' hs hs' hhead
        hheadm
    have hc1 : coeff w (valueV w (h₁ ▸ Prof.properPaddedInverse S₁) jtSeries) =
        coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) ∧
      coeff w (valueV w (h₂ ▸ Prof.properPaddedInverse S₂) jtSeries) =
        coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) := by
      rcases hcases with ⟨x₁, x₂⟩ | ⟨x₁, x₂⟩
      · exact ⟨x₁, x₂.trans hPP.symm⟩
      · exact ⟨x₁.trans hPP.symm, x₂⟩
    have := key c ι hι 1 1
      (srcSpans_corner P hs ⟨m₁, S₁, h₁, e₁, hc1.1⟩ ι hχ)
      (srcSpans_corner P hs ⟨m₂, S₂, h₂, e₂, hc1.2⟩ ι hχ)
    rwa [one_add_one_eq_two] at this

/-- **`lem:span-head`** on a chart with only the minus head of the mate spanning, the source
residue derived.  The named input is the source inclusions `hsrcIncl`. -/
theorem lem_span_head_main_minus_src {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D)
    (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hwid : w = χ.ω.width) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hnonp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (w + 1)) ∉ winSel (t * p) w hw CH)
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH' ∧ Fin.last w ∈ winSel (t * p) w hw IH' ∧
        NoStart (winSel (t * p) w hw CH') (winSel (t * p) w hw IH'))
    -- the inclusions of `lem:include` for the source selections, both readings
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : w + 1 ≤ Prof.span PF + 1,
          winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨_, ⟨cF, cF', cFa, cFa'⟩, -⟩ := chart_head_cuts hchart hF' hD PF PH v hFeq hS ht
  obtain ⟨_, ⟨f0, f0', f0a, f0a'⟩, -⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS (show 0 < span χ.D by omega)
  have e : t * p + χ.ω.width + 1 = t * p + (w + 1) := by omega
  have e0 : 0 * p + χ.ω.width + 1 = w + 1 := by omega
  rw [e] at cF' cFa'
  rw [e0] at f0' f0a'
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF h0F hlF
  have hIn := hsrcIncl CF IF hF
  have ha : t * p + (w + 1) + (Prof.span PF + 1 - (t * p + (w + 1))) = Prof.span PF + 1 := by omega
  have key : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK)
      (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q)
      (kp km : KK)
      (hcp : ι (blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w)) =
        HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C kp))
      (hcm : ι (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) 0
        (Fin.last w)) =
        HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C km)),
      SourceResidue PF (t * p) w (kp + km) ι := fun c ι hι kp km hcp hcm =>
    source_residue PF hw0 ha hF h0F hlF cF cF' f0' cFa cFa' f0a' hIn.1 hIn.2.1 hIn.2.2.1
      hIn.2.2.2 ι c hι kp km hcp hcm
  refine lem_span_head_main_minus hchart hF' hD PF PH v hFeq hS ht hm hwid hw0 hw hnonp hspanm ?_
  intro n' P' hs' hhead c ι hι hχ
  have hc0 := corner_zero_of_omit hw hH (hnonp CH IH hH) (Fin.last w)
  rcases source_corners_one_spans_minus hchart hF' hD PF PH v hFeq hS ht hm hwid hw0 hw P' hs'
    hhead hc0 with ⟨⟨n'', PS, hs'', hblk, hchi⟩, hb⟩ | ⟨ha0, ⟨n'', PS, hs'', hblk, hchi⟩⟩
  · have := key c ι hι 1 0 (srcSpans_corner P' hs' ⟨n'', PS, hs'', hblk, hchi⟩ ι hχ)
      (by rw [hb]; simp)
    rwa [add_zero] at this
  · have := key c ι hι 0 1 (by rw [ha0]; simp)
      (srcSpans_corner P' hs' ⟨n'', PS, hs'', hblk, hchi⟩ ι hχ)
    rwa [zero_add] at this

end SkewRestorationClock.Operators
