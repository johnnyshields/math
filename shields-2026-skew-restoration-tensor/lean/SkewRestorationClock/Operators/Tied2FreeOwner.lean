/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2FreeOwner.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2OwnerDich
import SkewRestorationClock.Operators.Tied2OneRead
import SkewRestorationClock.Operators.Tied2NolastSrc

/-!
# The inclusions at every internal window without `hown` and `hoth`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `lem:include`): `incl_all_of_data_free`.  The mate pair has exactly one
start of the color `s` at `w - d` of the initial head (`owner_dich_of_data`), in the plain reading or in
the turned one.  In the second case the theorem is applied to the half-turn of the mate (whose plain
reading is the turned reading of the mate; the source is unchanged), and the two inclusions of the
conclusion trade places.  With the one-read condition at one internal head (`hnot`: the two source reads
do not both carry a signature of span `d`), the start condition `hoth` is empty
(`hone_of_chart`, `uniqueEndInputsSrc_of_oneRead`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem incl_all_of_data_free {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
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
    {s : Lambda} {d : ℕ} (hprime : Prime s) (hd0 : 0 < d) (hdw : d ≤ χ.ω.width)
    (hCS : ColorSpan s d)
    (hmax : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d')
    (hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1)
    (hFne : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (χ.ω.width + 1) 0 ⟨d, by omega⟩ ≠
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (χ.ω.width + 1) 0 ⟨d, by omega⟩)
    (hnot : ¬ (ReadSig (Prof.properPaddedInverse PF) (t * p) d ∧
      ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d))
    (hor : t * p ∉ startsColor eF s) :
    ∀ t', 1 ≤ t' → t' < span χ.D →
      ∀ hws : t' * p + (χ.ω.width + 1) ≤ Prof.span PF + 1,
        Incl χ.ω.width (t' * p) (by omega) hws CH IH ∧
          Incl χ.ω.width (t' * p) (by omega) hws (IH.map Fin.revPerm.toEmbedding)
            (CH.map Fin.revPerm.toEmbedding) := by
  classical
  have hdich := owner_dich_of_data hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH
    ht1 ht hprime hd0 hdw hCS hmax hsrc0 hor
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF := by rw [c1]; exact Prof.properPadded_zero_notMem PF
  have hlF : Fin.last (Prof.span PF) ∉ IF := by rw [c2]; exact Prof.properPadded_last_notMem PF
  have hone := fun t' h1 h2 => hone_of_chart hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF eF heF hwF ht1
    ht hprime hdw hCS hsrc0 hnot (t' := t') h1 h2
  rcases hdich with hown | hown
  · exact incl_all_of_data_nolast_src hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH
      hwH ht1 ht hprime hd0 hdw hCS hmax hsrc0 hFne hor hown
      (uniqueEndInputsSrc_of_oneRead heF hwF hF h0F hlF hprime hCS hown hone).2
  · -- the mate read in the opposite direction
    obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
    obtain ⟨e3, e4⟩ := padded_sel_unique hH hH0
    have h0H : (0 : Fin (Prof.span PF + 1)) ∉ CH := by rw [e3]; exact h0H0
    have hlH : Fin.last (Prof.span PF) ∉ IH := by rw [e4]; exact hlH0
    have hm2 : Prof.span PH.rotate = Prof.span PF :=
      (SkewRestorationClock.Domino.span_rotate_eq PH).trans hm
    have e : (hm2 ▸ Prof.properPaddedInverse PH.rotate) = antiT (hm ▸ Prof.properPaddedInverse PH) := by
      have h1 : hm2 ▸ Prof.properPaddedInverse PH.rotate =
          hm ▸ ((SkewRestorationClock.Domino.span_rotate_eq PH) ▸ Prof.properPaddedInverse PH.rotate) := by
        exact (cast_trans (SkewRestorationClock.Domino.span_rotate_eq PH) hm _).symm
      rw [h1, properPaddedInverse_rotate PH, antiT_cast]
    have hH3 : IsPaddedInverse (mulMat (Prof.span PF) jtSeries)
        (hm2 ▸ Prof.properPaddedInverse PH.rotate) (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) := by
      rw [e]; exact (board_antiT hH h0H hlH).1
    have hS2 : PF.schur = PH.rotate.schur := by rw [Profile.schur_rotate]; exact hS
    have hnosp2 : ∀ t, 1 ≤ t → t < span χ.D →
        blk (hm2 ▸ Prof.properPaddedInverse PH.rotate) (t * p) (t * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0 ∧
        blk (antiT (hm2 ▸ Prof.properPaddedInverse PH.rotate)) (t * p) (t * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0 := by
      intro t h1 h2
      rw [e, antiT_antiT]
      exact ⟨(hnosp t h1 h2).2, (hnosp t h1 h2).1⟩
    have key := incl_all_of_data_nolast_src hχ hF' hD PF PH.rotate v hFeq hS2 hm2 hw0 hnosp2 hF hH3 eF
      (turnPair eH) heF hwF (turnPair_mono eH heH) (turnPair_weak eH hwH) ht1 ht hprime hd0 hdw hCS
      hmax hsrc0 hFne hor hown
      (uniqueEndInputsSrc_of_oneRead heF hwF hF h0F hlF hprime hCS hown hone).2
    have rr : ∀ {k : ℕ} (S : Finset (Fin (k + 1))),
        (S.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = S := by
      intro k S; ext x; simp
    intro t' h1 h2 hws
    obtain ⟨a, b⟩ := key t' h1 h2 hws
    rw [rr, rr] at b
    exact ⟨b, a⟩

end SkewRestorationClock.Operators
