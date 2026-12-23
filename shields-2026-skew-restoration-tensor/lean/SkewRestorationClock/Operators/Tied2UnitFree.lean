/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2UnitFree.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2UnitDich
import SkewRestorationClock.Operators.Tied2FlipUnit

/-!
# The unit branch of `RibbonSelIncl` without `hown`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `lem:include`): `incl_all_of_unit_free` and the `RibbonSelIncl` forms
`ribbonSelIncl_unit_branch_free` (unit in the turned source read) and `ribbonSelIncl_unit_flip_free`
(unit in the plain read, through the half-turn).  One reading of the mate owns the terminal unit
(`owner_dich_unit_of_data`); when it is the turned one the theorem is applied to the half-turn of the
mate (source unchanged) and the two inclusions trade places.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon
  SkewRestorationClock.Ribbon.Homog SkewRestorationClock.Words

theorem incl_all_of_unit_free {F : Diagram} {χ : Chart} {p : ℕ}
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
    (hno : ¬ HasPosSig (Prof.properPaddedInverse PF) (t * p) χ.ω.width ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse PF)) (t * p) χ.ω.width)
    (hone : startInd (startsColor eF 1) p t 0 + startInd (startsColor (turnPair eF) 1) p t 0 = 1)
    (hor : t * p ∉ startsColor eF 1) :
    ∀ t', 1 ≤ t' → t' < span χ.D → ∀ hws : t' * p + (χ.ω.width + 1) ≤ Prof.span PF + 1,
      Incl χ.ω.width (t' * p) (by omega) hws CH IH ∧
        Incl χ.ω.width (t' * p) (by omega) hws (IH.map Fin.revPerm.toEmbedding)
          (CH.map Fin.revPerm.toEmbedding) := by
  classical
  have hdich := owner_dich_unit_of_data hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH
    hwH ht1 ht hno hone hor
  rcases hdich with hown | hown
  · exact incl_all_of_unit hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH ht1 ht
      hno hone hor hown
  · obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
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
    have key := incl_all_of_unit hχ hF' hD PF PH.rotate v hFeq hS2 hm2 hw0 hnosp2 hF hH3 eF
      (turnPair eH) heF hwF (turnPair_mono eH heH) (turnPair_weak eH hwH) ht1 ht hno hone hor hown
    have rr : ∀ {k : ℕ} (S : Finset (Fin (k + 1))),
        (S.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = S := by
      intro k S; ext x; simp
    intro t' h1 h2 hws
    obtain ⟨a, b⟩ := key t' h1 h2 hws
    rw [rr, rr] at b
    exact ⟨b, a⟩

theorem ribbonSelIncl_unit_branch_free {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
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
    (hno : ¬ HasPosSig (Prof.properPaddedInverse PF) (t * p) χ.ω.width ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse PF)) (t * p) χ.ω.width)
    (hone : startInd (startsColor eF 1) p t 0 + startInd (startsColor (turnPair eF) 1) p t 0 = 1)
    (hor : t * p ∉ startsColor eF 1) :
    (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width (j * p) hwz hws (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH))) ∧
      (∀ j, 1 ≤ j → j < M' + 1 →
        ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width ((M' + 1 - j) * p) hwz hws
          ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)) := by
  have hall := incl_all_of_unit_free hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH
    ht1 ht hno hone hor
  obtain ⟨hc', hi'⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
  refine ⟨fun j hj1 hjM hws => ?_, fun j hj1 hjM hws => ?_⟩
  · exact incl_of_natSet_eq (by omega) (by omega) hwz hws hc' hi'
      (hall j hj1 (by omega) (by omega)).1
  · exact incl_of_natSet_eq (by omega) (by omega) hwz hws
      (natSet_map_rev_congr hm.symm _ _ hi') (natSet_map_rev_congr hm.symm _ _ hc')
      (hall (M' + 1 - j) (by omega) (by omega) (by omega)).2

theorem ribbonSelIncl_unit_flip_free {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    {M' : ℕ} (hM' : span χ.D = M' + 1) (hwz : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hno : ¬ HasPosSig (Prof.properPaddedInverse PF) (t * p) χ.ω.width ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse PF)) (t * p) χ.ω.width)
    (hone : startInd (startsColor eF 1) p t 0 + startInd (startsColor (turnPair eF) 1) p t 0 = 1)
    (hplain : t * p ∈ startsColor eF 1)
    {CF' IF' CH' IH' : Finset (Fin (Prof.span PF.rotate + 1))}
    (hFr : IsPaddedInverse (mulMat (Prof.span PF.rotate) jtSeries) (Prof.properPaddedInverse PF.rotate)
      CF' IF')
    (hHr : IsPaddedInverse (mulMat (Prof.span PF.rotate) jtSeries)
      ((rotHm PF PH hm) ▸ Prof.properPaddedInverse PH.rotate) CH' IH')
    (eF' : CF' ≃ IF') (eH' : CH' ≃ IH')
    (heF' : ∀ c d : CF', ((c : Fin (Prof.span PF.rotate + 1)) : ℕ) < (d : Fin (Prof.span PF.rotate + 1)) →
      ((eF' c : Fin (Prof.span PF.rotate + 1)) : ℕ) < ((eF' d : Fin (Prof.span PF.rotate + 1)) : ℕ))
    (hwF' : ∀ c : CF', ((c : Fin (Prof.span PF.rotate + 1)) : ℕ) ≤
      ((eF' c : Fin (Prof.span PF.rotate + 1)) : ℕ))
    (heH' : ∀ c d : CH', ((c : Fin (Prof.span PF.rotate + 1)) : ℕ) < (d : Fin (Prof.span PF.rotate + 1)) →
      ((eH' c : Fin (Prof.span PF.rotate + 1)) : ℕ) < ((eH' d : Fin (Prof.span PF.rotate + 1)) : ℕ))
    (hwH' : ∀ c : CH', ((c : Fin (Prof.span PF.rotate + 1)) : ℕ) ≤
      ((eH' c : Fin (Prof.span PF.rotate + 1)) : ℕ)) :
      (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
          Incl χ.ω.width (j * p) hwz hws (Finset.univ.image (Prof.properCol PH))
            (Finset.univ.image (Prof.properRow PH))) ∧
        (∀ j, 1 ≤ j → j < M' + 1 →
          ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
          Incl χ.ω.width ((M' + 1 - j) * p) hwz hws
            ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
            ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)) := by
  classical
  obtain ⟨hχ', hF'', hD', ⟨v', hFeq'⟩, hS', hwid, hspan⟩ := rot_chart_data hχ hF' hD PF PH v hFeq hS
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF := by rw [c1]; exact Prof.properPadded_zero_notMem PF
  have hlF : Fin.last (Prof.span PF) ∉ IF := by rw [c2]; exact Prof.properPadded_last_notMem PF
  have hP : startsColor eF' 1 = startsColor (turnPair eF) 1 :=
    startsUnit_flags_eq (SkewRestorationClock.Domino.span_rotate_eq PF) heF' hwF'
      (turnPair_mono eF heF) (turnPair_weak eF hwF) (rot_flags PF hF h0F hlF hFr eF eF')
  have hT : startsColor (turnPair eF') 1 = startsColor eF 1 :=
    startsUnit_flags_eq (SkewRestorationClock.Domino.span_rotate_eq PF) (turnPair_mono eF' heF')
      (turnPair_weak eF' hwF') heF hwF (rot_flags_turn PF hF h0F hlF hFr eF eF')
  have hor' : t * p ∉ startsColor eF' 1 := by
    rw [hP]
    intro h
    unfold startInd at hone
    simp only [add_zero, hplain, h, ite_true] at hone
    norm_num at hone
  have hone' : startInd (startsColor eF' 1) p t 0 + startInd (startsColor (turnPair eF') 1) p t 0 = 1 := by
    rw [hP, hT, add_comm]; exact hone
  have e1 := SkewRestorationClock.Domino.span_rotate_eq PF
  have e2 := SkewRestorationClock.Domino.span_rotate_eq PH
  generalize χ.rotate = χ' at hχ' hF'' hD' hwid hspan
  have ht' : t < span χ'.D := by rw [hspan]; exact ht
  have hw0' : 0 < χ'.ω.width := by rw [hwid]; exact hw0
  have hnosp' : ∀ t0, 1 ≤ t0 → t0 < span χ'.D →
      blk ((rotHm PF PH hm) ▸ Prof.properPaddedInverse PH.rotate) (t0 * p) (t0 * p)
        (χ'.ω.width + 1) 0 (Fin.last χ'.ω.width) = 0 ∧
      blk (antiT ((rotHm PF PH hm) ▸ Prof.properPaddedInverse PH.rotate)) (t0 * p) (t0 * p)
        (χ'.ω.width + 1) 0 (Fin.last χ'.ω.width) = 0 := by
    intro t0 h1 h2
    rw [hspan] at h2
    have := hnosp t0 h1 h2
    rw [hwid, blk_rot_mate PF PH hm (rotHm PF PH hm), blk_rot_mate_anti PF PH hm (rotHm PF PH hm)]
    exact ⟨this.2, this.1⟩
  have hno' : ¬ HasPosSig (Prof.properPaddedInverse PF.rotate) (t * p) χ'.ω.width ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse PF.rotate)) (t * p) χ'.ω.width := by
    rw [hwid]
    have h1 := hno.1
    have h2 := hno.2
    refine ⟨?_, ?_⟩
    · rw [hasPosSig_rot]; exact h2
    · have := (readSig_rot_anti PF)
      intro h
      apply h1
      obtain ⟨d', hd1, hd2, hd3⟩ := h
      exact ⟨d', hd1, hd2, (readSig_rot_anti PF _ _).mp hd3⟩
  have hall := incl_all_of_unit_free hχ' hF'' hD' PF.rotate PH.rotate v' hFeq' hS' (rotHm PF PH hm) hw0'
    hnosp' hFr hHr eF' eH' heF' hwF' heH' hwH' ht1 ht' hno' hone' hor'
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨hc', hi'⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH0
  have hH2 : IsPaddedInverse (mulMat (Prof.span PF) jtSeries)
      ((SkewRestorationClock.Domino.span_rotate_eq PF) ▸
        ((rotHm PF PH hm) ▸ Prof.properPaddedInverse PH.rotate))
      (IH0.map Fin.revPerm.toEmbedding) (CH0.map Fin.revPerm.toEmbedding) := by
    rw [rot_mate_cast PF PH hm (rotHm PF PH hm)]
    exact (board_antiT hH0 h0H0 hlH0).1
  obtain ⟨n1, n2⟩ := natSet_sel_cast (SkewRestorationClock.Domino.span_rotate_eq PF) hHr hH2
  have mm : Prof.span PF.rotate = Prof.span PH := e1.trans hm.symm
  have r1 : natSet CH' = natSet ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding) :=
    n1.symm.trans (natSet_map_rev_congr hm.symm _ _ hi')
  have r2 : natSet IH' = natSet ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding) :=
    n2.symm.trans (natSet_map_rev_congr hm.symm _ _ hc')
  have rr : ∀ {k : ℕ} (S : Finset (Fin (k + 1))),
      (S.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = S := by
    intro k S; ext x; simp
  have r3 : natSet (IH'.map Fin.revPerm.toEmbedding) = natSet (Finset.univ.image (Prof.properCol PH)) := by
    have := natSet_map_rev_congr mm _ _ r2
    rwa [rr] at this
  have r4 : natSet (CH'.map Fin.revPerm.toEmbedding) = natSet (Finset.univ.image (Prof.properRow PH)) := by
    have := natSet_map_rev_congr mm _ _ r1
    rwa [rr] at this
  refine ⟨fun j hj1 hjM hws => ?_, fun j hj1 hjM hws => ?_⟩
  · exact incl_of_natSet_eq (by omega) (by omega) hwz hws r3 r4
      (incl_width_eq hwid (hall j hj1 (by rw [hspan]; omega) (by rw [hwid]; omega)).2)
  · exact incl_of_natSet_eq (by omega) (by omega) hwz hws r1 r2
      (incl_width_eq hwid (hall (M' + 1 - j) (by omega) (by rw [hspan]; omega)
        (by rw [hwid]; omega)).1)

end SkewRestorationClock.Operators
