/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2OneCorner
import SkewRestorationClock.Operators.Tied2OneReadSmall
import SkewRestorationClock.Operators.Tied2CasesFree2

/-!
# The case split of `RibbonSelIncl` for width at most `4`, with no input beyond the chart data

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`, `lem:unique-end`).  Two source reads that both carry a signature of span `d` at an
internal head need `w >= 2 d + 1` (`both_sig_le`), so for `w <= 4` only `d = 1` is possible, and two
span-one signatures have equal corners (`readSig_one_corner_eq`): that head is a `TiedSig` head, not a
`LargestOnce` head.  `hone_of_width_le_four`: in a `LargestOnce` head (not both reads with equal corners)
the two reads do not both carry the largest span.  `ribbonSelIncl_of_cases_free4` is the case split with
no input beyond the chart data for `w <= 4`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **Two span-one signatures at an internal head have equal corners.** -/
theorem both_one_corner_eq {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF)
    {t : ℕ} (ht : t < span χ.D) (hw1 : 1 ≤ χ.ω.width)
    (h1 : ReadSig (Prof.properPaddedInverse PF) (t * p) 1)
    (h2 : ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) 1) :
    blk (Prof.properPaddedInverse PF) (t * p) (t * p) (1 + 1) 0 (Fin.last 1) =
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (1 + 1) 0 (Fin.last 1) := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have hj : ∃ j, j ≤ span χ.D ∧ t * p = j * p := ⟨t, ht.le, rfl⟩
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨hF2, -, -⟩ := board_antiT hF (Prof.properPadded_zero_notMem PF)
    (Prof.properPadded_last_notMem PF)
  have hwin : t * p + (1 + 1) ≤ Prof.span PF + 1 := by
    have := Nat.mul_le_mul_right p ht.le
    omega
  exact readSig_one_corner_eq hF hwin (cutsF _ hj).1 h1 hF2 hwin (cutsG _ hj).1 h2

/-- **`hone` for width at most `4`**, in a `LargestOnce` head. -/
theorem hone_of_width_le_four {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hw4 : χ.ω.width ≤ 4) {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D) :
    ∀ d : ℕ, 0 < d → d ≤ χ.ω.width →
      ¬ (ReadSig (Prof.properPaddedInverse PF) (t * p) d ∧
        ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d ∧
        blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) =
          blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d)) →
      ¬ (ReadSig (Prof.properPaddedInverse PF) (t * p) d ∧
        ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d) := by
  intro d hd0 hdw hnot ⟨h1, h2⟩
  have := both_sig_le hχ hF' hD PF PH v hFeq hS hm hw0 hnosp ht1 ht hd0 hdw h1 h2
  have hd1 : d = 1 := by omega
  subst hd1
  exact hnot ⟨h1, h2, both_one_corner_eq hχ hF' hD PF PH v hFeq hS hm ht (by omega) h1 h2⟩

theorem ribbonSelIncl_of_cases_free4 {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ}
    (PF PH : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    {M' : ℕ} (hM' : span χ.D = M' + 1) (hwz : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hw4 : χ.ω.width ≤ 4) :
    (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width (j * p) hwz hws (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH))) ∧
      (∀ j, 1 ≤ j → j < M' + 1 →
        ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width ((M' + 1 - j) * p) hwz hws
          ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)) := by
  classical
  obtain ⟨R0⟩ := rotBoards_nonempty PF PH hS hm
  rcases nonspanning_cases (Prof.properPaddedInverse PF) (antiT (Prof.properPaddedInverse PF)) (t * p)
    χ.ω.width with hno | hT | hLO
  · -- no positive signature
    by_cases h1 : startInd (startsColor eF 1) p t 0 + startInd (startsColor (turnPair eF) 1) p t 0 = 1
    · by_cases hp : t * p ∈ startsColor eF 1
      · exact ribbonSelIncl_unit_flip_free hχ hF' hD PF PH v hFeq hS hm hw0 hM' hwz hnosp hF eF heF hwF ht1
          ht hno h1 hp R0.hF R0.hH R0.eF R0.eH R0.heF R0.hwF R0.heH R0.hwH
      · exact ribbonSelIncl_unit_branch_free hχ hF' hD PF PH v hFeq hS hm hw0 hM' hwz hnosp hF hH eF eH heF
          hwF heH hwH ht1 ht hno h1 hp
    · exact ribbonSelIncl_noPosSig_even_branch hχ hF' hD PF PH v hFeq hS hm hw0 hM' hwz hnosp hF hH eF eH
        heF hwF heH hwH ht1 ht hno h1
  · exact ribbonSelIncl_tied_branch hχ hF' hD PF PH v hFeq hS hm hM' hwz ht1 ht hnosp hT
  · -- a largest signature occurs once
    obtain ⟨d, hd0, hdw, hcar, hmax, hnot⟩ := hLO
    obtain ⟨s, hprime, hCS, hsrc0⟩ := hsrc0_at hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF eF heF hwF ht1
      ht hd0 hcar hnot
    obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
    obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
    have h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF := by rw [c1]; exact Prof.properPadded_zero_notMem PF
    have hlF : Fin.last (Prof.span PF) ∉ IF := by rw [c2]; exact Prof.properPadded_last_notMem PF
    have hF2 := (board_antiT hF h0F hlF).1
    have hj : ∃ j', j' ≤ span χ.D ∧ t * p = j' * p := ⟨t, ht.le, rfl⟩
    have hjw : ∃ j', j' ≤ span χ.D ∧ t * p = j' * p := hj
    have hca := (cutsF _ hj).1
    have hcaw := (cutsF _ hj).2
    have hca' := (cutsG _ hj).1
    have hcaw' := (cutsG _ hj).2
    have hFne := hFne_of_cases heF hwF (turnPair_mono eF heF) (turnPair_weak eF hwF) hF hF2 hca hcaw
      hca' hcaw' hd0 hdw hcar hmax hnot
    have hnot1 := hone_of_width_le_four hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hw4 ht1 ht d hd0 hdw hnot
    by_cases hor : t * p ∈ startsColor eF s
    · exact ribbonSelIncl_largestOnce_flip_free hχ hF' hD PF PH v hFeq hS hm hw0 hM' hwz hnosp hF eF
        heF hwF ht1 ht hprime hd0 hdw hCS hmax hsrc0 hnot1 hor hFne R0.hF R0.hH R0.eF R0.eH R0.heF R0.hwF
        R0.heH R0.hwH
    · exact ribbonSelIncl_of_data_free hχ hF' hD PF PH v hFeq hS hm hw0 hM' hwz hnosp hF hH eF eH heF
        hwF heH hwH ht1 ht hprime hd0 hdw hCS hmax hsrc0 hFne hnot1 hor

end SkewRestorationClock.Operators
