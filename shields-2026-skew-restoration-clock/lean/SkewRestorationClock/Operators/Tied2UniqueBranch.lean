/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2CasesGen4

/-!
# `lem:unique-end` for a ribbon chart: the branch of a largest signature occurring once

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `lem:lower-entry`, `lem:include`): "If a largest signature occurs just
once in the pair, the `d`-diagonal of every row-deleted `X` is zero", and the inclusion that follows from it
by `lem:lower-entry` and `lem:include`.

`ribbonSelIncl_unique_end_branch` states it for a ribbon chart: the outer is a ribbon, the source is the
parent of a proper legal chart, the mate has the same Schur function, no internal head of the mate spans
(`hnosp`, the standing hypothesis of the section), and a largest signature of positive span `d ≤ w` occurs
once in the pair of source reads (`LargestOnce`).  The conclusion is the inclusion of the support pairs of
the mate in both readings at every internal head.  The boards `hF`, `hH` and their sorted pairings are the
data in terms of which the start indicators are stated.  No other hypothesis enters: the start
conditions at the colors of span `d`, the first-row cutoff above `d`, the source shape, the orientation of the
terminal owner and the loss path are all derived (`otherPosOr_nonflip`, `otherPosOr_flip`,
`incl_of_unique_end_window_src_two`).  The unit signature (`d = 0`) and the absence of a positive signature are
the other branches of `ribbonSelIncl_of_cases_gen4`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem ribbonSelIncl_unique_end_branch {F : Diagram} {χ : Chart} {p : ℕ}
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
    (hLO : LargestOnce (Prof.properPaddedInverse PF) (antiT (Prof.properPaddedInverse PF)) (t * p)
      χ.ω.width) :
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
  have hinp1 : t * p ∉ startsColor eF s → OtherColorStartsPosOr eF eH s p χ.ω.width (span χ.D) d :=
    fun hor => otherPosOr_nonflip hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH ht1 ht
      hprime hd0 hdw hCS hmax hsrc0 hor
  have hinp2 : t * p ∈ startsColor eF s → ∀ R : RotBoards PF PH hm,
      OtherColorStartsPosOr R.eF R.eH s p χ.ω.width (span χ.D) d :=
    fun hor => otherPosOr_flip hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH ht1 ht
      hprime hd0 hdw hCS hmax hsrc0 hor
  by_cases hor : t * p ∈ startsColor eF s
  · exact ribbonSelIncl_largestOnce_flip_gen3 hχ hF' hD PF PH v hFeq hS hm hw0 hM' hwz hnosp hF eF
      heF hwF ht1 ht hprime hd0 hdw hCS hmax hsrc0 hor hFne R0.hF R0.hH R0.eF R0.eH R0.heF R0.hwF
      R0.heH R0.hwH (hinp2 hor R0)
  · exact ribbonSelIncl_of_data_gen3 hχ hF' hD PF PH v hFeq hS hm hw0 hM' hwz hnosp hF hH eF eH heF
      hwF heH hwH ht1 ht hprime hd0 hdw hCS hmax hsrc0 hFne (hinp1 hor) hor

end SkewRestorationClock.Operators
