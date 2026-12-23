/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ChartCuts.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.SourceEstimate
import SkewRestorationClock.Ribbon.HeadCuts
import SkewRestorationClock.Ribbon.SortedPairing
import SkewRestorationClock.Ribbon.WeakHeight

/-!
# The cuts of `source_split_bound` from the cuts of a chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`): "all heads and private intervals are cut on both sides in all four
readings".

For a padded inverse `L` of `M_H` with `0 ∉ C`, `m ∉ I`, an increasing pairing `e` and `m = J + p + w`,
the cuts `IsCut L d` at `d ∈ {w + 1, p, p + w + 1, J, J + w + 1}` and `IsCut (antiT L) (w + 1)` give the
six balanced cuts of `e` used by `source_split_bound` (`six_cuts`): the cut of `e` at `J + p = m - w`
is the cut of the turned board at `w + 1`.  `chart_source_cuts` instantiates the five cuts at `i p`,
`i p + w + 1` for `i ∈ {0, 1, M - 1}` from `chart_head_cuts`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

theorem six_cuts {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C) (hlast : Fin.last m ∉ I)
    (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {w p J : ℕ} (hm : m = J + p + w) (hwp : w + 1 ≤ p)
    (c1 : IsCut L (w + 1)) (cP : IsCut L p) (cQ : IsCut L (p + w + 1)) (cJ : IsCut L J)
    (cD : IsCut L (J + w + 1)) (cT : IsCut (antiT L) (w + 1)) :
    (∀ c : C, ((c : Fin (m + 1)) : ℕ) < w + 1 → ((e c : Fin (m + 1)) : ℕ) < w + 1) ∧
    (∀ c : C, ((c : Fin (m + 1)) : ℕ) < p → ((e c : Fin (m + 1)) : ℕ) < p) ∧
    (∀ c : C, ((c : Fin (m + 1)) : ℕ) < p + (w + 1) → ((e c : Fin (m + 1)) : ℕ) < p + (w + 1)) ∧
    (∀ c : C, ((c : Fin (m + 1)) : ℕ) < J → ((e c : Fin (m + 1)) : ℕ) < J) ∧
    (∀ c : C, ((c : Fin (m + 1)) : ℕ) < J + (w + 1) → ((e c : Fin (m + 1)) : ℕ) < J + (w + 1)) ∧
    (∀ c : C, ((c : Fin (m + 1)) : ℕ) < J + p → ((e c : Fin (m + 1)) : ℕ) < J + p) := by
  refine ⟨balanced_of_isCut he hweak hL c1, balanced_of_isCut he hweak hL cP, ?_,
    balanced_of_isCut he hweak hL cJ, ?_, ?_⟩
  · have := balanced_of_isCut he hweak hL cQ
    intro c hc; have := this c (by omega); omega
  · intro c hc; have := balanced_of_isCut he hweak hL cD c (by omega); omega
  · -- the cut of the turned board at `w + 1`
    obtain ⟨hT, -, -⟩ := board_antiT hL h0 hlast
    have h1 := balanced_of_isCut (turnPair_mono e he) (turnPair_weak e hweak) hT cT
    have h2 := cross_zero_of (e := turnPair e) (d := w + 1) (fun c hc => h1 c (by omega))
    rw [cross_turn] at h2
    exact cut_of_cross_zero e (d := J + p) (by rw [show m + 1 - (w + 1) = J + p by omega] at h2; exact h2)

open SkewRestorationClock.Words in
/-- **The cuts of the source board of a chart.**  For a proper legal chart of pitch `p`, width `w` with a
ribbon outer of length `M`, the source board `L_F` (the proper padded inverse of the profile `PF`) has
an increasing weak pairing `e` with the six balanced cuts of `six_cuts`, `J = (M - 1) p`,
`Prof.span PF = J + p + w`. -/
theorem chart_cuts_of_pairing {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hwp : χ.ω.width + 1 ≤ p)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ)) :
      Prof.span PF = (span χ.D - 1) * p + p + χ.ω.width ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < p → ((e c : Fin (Prof.span PF + 1)) : ℕ) < p) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < p + (χ.ω.width + 1) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < p + (χ.ω.width + 1)) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p + (χ.ω.width + 1) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p + (χ.ω.width + 1)) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p + p →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p + p) := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hmJ : Prof.span PF = (span χ.D - 1) * p + p + χ.ω.width := by
    rw [hspanP]
    obtain ⟨k, hk⟩ : ∃ k, span χ.D = k + 1 := ⟨span χ.D - 1, by omega⟩
    rw [hk]; simp [Nat.add_mul]
  have hL := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨-, c0, -⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := 0) (by omega)
  obtain ⟨-, c1, -⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := 1) (by omega)
  obtain ⟨-, cM, -⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := span χ.D - 1) (by omega)
  have six := six_cuts hL (Prof.properPadded_zero_notMem PF) (Prof.properPadded_last_notMem PF) e he hweak
    (w := χ.ω.width) (p := p) (J := (span χ.D - 1) * p) hmJ hwp
    (by simpa using c0.2.1) (by simpa using c1.1) (by simpa using c1.2.1)
    cM.1 (by rw [add_assoc]; exact cM.2.1) (by simpa using c0.2.2.2)
  exact ⟨hmJ, six⟩

open SkewRestorationClock.Words in
/-- **The cuts of the source board of a chart.**  For a proper legal chart of pitch `p`, width `w` with a
ribbon outer of length `M`, the source board `L_F` (the proper padded inverse of the profile `PF`) has
an increasing weak pairing `e` with the six balanced cuts of `six_cuts`, `J = (M - 1) p`,
`Prof.span PF = J + p + w`. -/
theorem chart_source_cuts {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hwp : χ.ω.width + 1 ≤ p) :
    ∃ e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)),
      (∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ)) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ)) ∧
      Prof.span PF = (span χ.D - 1) * p + p + χ.ω.width ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < p → ((e c : Fin (Prof.span PF + 1)) : ℕ) < p) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < p + (χ.ω.width + 1) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < p + (χ.ω.width + 1)) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p + (χ.ω.width + 1) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p + (χ.ω.width + 1)) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p + p →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p + p) := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hmJ : Prof.span PF = (span χ.D - 1) * p + p + χ.ω.width := by
    rw [hspanP]
    obtain ⟨k, hk⟩ : ∃ k, span χ.D = k + 1 := ⟨span χ.D - 1, by omega⟩
    rw [hk]; simp [Nat.add_mul]
  have hL := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq hL)
  have hweak := padded_col_le_row hL e he
  obtain ⟨-, c0, -⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := 0) (by omega)
  obtain ⟨-, c1, -⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := 1) (by omega)
  obtain ⟨-, cM, -⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := span χ.D - 1) (by omega)
  have six := six_cuts hL (Prof.properPadded_zero_notMem PF) (Prof.properPadded_last_notMem PF) e he hweak
    (w := χ.ω.width) (p := p) (J := (span χ.D - 1) * p) hmJ hwp
    (by simpa using c0.2.1) (by simpa using c1.1) (by simpa using c1.2.1)
    cM.1 (by rw [add_assoc]; exact cM.2.1) (by simpa using c0.2.2.2)
  exact ⟨e, he, hweak, hmJ, six⟩

end SkewRestorationClock.Ribbon
