/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2OtherGen3.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2OrientedSrc3
import SkewRestorationClock.Operators.Tied2OtherGen2

/-!
# The largest-once branch with `OtherColorStartsPosOr`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): `OtherColorStartsPosOr` asks, per color, the start indicators at `l != 0`
equal at the internal heads and the initial head in the plain reading OR in the turned reading of the mate
("orient toward the owner of each signature").  It is implied by `OtherColorStartsPos` (both readings) and
is symmetric under the half-turn of the mate (`startsColor_turn_turn`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The start indicators of the colors of span `d` that start at local `0` of a source reading, in one
reading of the mate per color**: at the internal heads the indicators of `E.s` at the local positions
`l != 0` agree with those of the initial head in the plain reading or in the turned reading of the mate
(the reading toward the owner of that color). -/
def OtherColorStartsPosOr {m : ℕ} {CF IF CH IH : Finset (Fin (m + 1))} (eF : CF ≃ IF)
    (eH : CH ≃ IH) (s : Lambda) (p w M d : ℕ) : Prop :=
  ∀ t', 1 ≤ t' → t' < M → ∀ E : PoleExp, (E.b : ℕ) = d → ¬ Associated E.s s →
    (t' * p ∈ startsColor eF E.s ∨ t' * p ∈ startsColor (turnPair eF) E.s) →
    (∀ l, l ≠ 0 → l ≤ w →
      startInd (startsColor eH E.s) p t' l = startInd (startsColor eH E.s) p 0 l) ∨
    (∀ l, l ≠ 0 → l ≤ w →
      startInd (startsColor (turnPair eH) E.s) p t' l =
        startInd (startsColor (turnPair eH) E.s) p 0 l)

/-- The turned reading of the turned reading has the starts of the plain reading. -/
theorem startsColor_turn_turn {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) : startsColor (turnPair (turnPair e)) s = startsColor e s :=
  startsColor_flags_eq rfl (turnPair_mono _ (turnPair_mono e he))
    (turnPair_weak _ (turnPair_weak e hweak)) he hweak hs (by
      rw [boardFlags_turn, boardFlags_turn]
      exact revFlags_revFlags (boardFlags_le e).1 (boardFlags_le e).2)

theorem incl_all_of_data_gen3 {F : Diagram} {χ : Chart} {p : ℕ}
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
    (hO : OtherColorStartsPosOr eF eH s p χ.ω.width (span χ.D) d)
    (hor : t * p ∉ startsColor eF s) :
    ∀ t', 1 ≤ t' → t' < span χ.D →
      ∀ hws : t' * p + (χ.ω.width + 1) ≤ Prof.span PF + 1,
        Incl χ.ω.width (t' * p) (by omega) hws CH IH ∧
          Incl χ.ω.width (t' * p) (by omega) hws (IH.map Fin.revPerm.toEmbedding)
            (CH.map Fin.revPerm.toEmbedding) := by
  classical
  have hdich := owner_dich_of_data hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH
    ht1 ht hprime hd0 hdw hCS hmax hsrc0 hor
  rcases hdich with hown | hown
  · exact incl_all_of_data_nolast_src_two hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH
      hwH ht1 ht hprime hd0 hdw hCS hmax hsrc0 hFne hor hown
      (fun t' h1 h2 E hE hass hsrc => hO t' h1 h2 E hE hass hsrc)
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
    have key := incl_all_of_data_nolast_src_two hχ hF' hD PF PH.rotate v hFeq hS2 hm2 hw0 hnosp2 hF hH3 eF
      (turnPair eH) heF hwF (turnPair_mono eH heH) (turnPair_weak eH hwH) ht1 ht hprime hd0 hdw hCS
      hmax hsrc0 hFne hor hown
      (fun t' h1 h2 E hE hass hsrc => by
        rcases hO t' h1 h2 E hE hass hsrc with h | h
        · right
          intro l hl0 hl
          have := h l hl0 hl
          rwa [← startsColor_turn_turn eH heH hwH E.hirr.prime] at this
        · left; exact h)
    have rr : ∀ {k : ℕ} (S : Finset (Fin (k + 1))),
        (S.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = S := by
      intro k S; ext x; simp
    intro t' h1 h2 hws
    obtain ⟨a, b⟩ := key t' h1 h2 hws
    rw [rr, rr] at b
    exact ⟨b, a⟩

theorem ribbonSelIncl_of_data_gen3 {F : Diagram} {χ : Chart} {p : ℕ}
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
    {s : Lambda} {d : ℕ} (hprime : Prime s) (hd0 : 0 < d) (hdw : d ≤ χ.ω.width)
    (hCS : ColorSpan s d)
    (hmax : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d')
    (hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1)
    (hFne : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (χ.ω.width + 1) 0 ⟨d, by omega⟩ ≠
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (χ.ω.width + 1) 0 ⟨d, by omega⟩)
    (hO : OtherColorStartsPosOr eF eH s p χ.ω.width (span χ.D) d)
    (hor : t * p ∉ startsColor eF s) :
      (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
          Incl χ.ω.width (j * p) hwz hws (Finset.univ.image (Prof.properCol PH))
            (Finset.univ.image (Prof.properRow PH))) ∧
        (∀ j, 1 ≤ j → j < M' + 1 →
          ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
          Incl χ.ω.width ((M' + 1 - j) * p) hwz hws
            ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
            ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)) := by
  have hall := incl_all_of_data_gen3 hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH
    hwH ht1 ht hprime hd0 hdw hCS hmax hsrc0 hFne hO hor
  obtain ⟨hc', hi'⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
  refine ⟨fun j hj1 hjM hws => ?_, fun j hj1 hjM hws => ?_⟩
  · exact incl_of_natSet_eq (by omega) (by omega) hwz hws hc' hi'
      (hall j hj1 (by omega) (by omega)).1
  · exact incl_of_natSet_eq (by omega) (by omega) hwz hws
      (natSet_map_rev_congr hm.symm _ _ hi') (natSet_map_rev_congr hm.symm _ _ hc')
      (hall (M' + 1 - j) (by omega) (by omega) (by omega)).2

theorem ribbonSelIncl_largestOnce_flip_gen3 {F : Diagram} {χ : Chart} {p : ℕ}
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
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D) {s : Lambda} {d : ℕ} (hprime : Prime s)
    (hd0 : 0 < d) (hdw : d ≤ χ.ω.width) (hCS : ColorSpan s d)
    (hmax : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d')
    (hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1)
    (hplain : t * p ∈ startsColor eF s)
    (hFne : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (χ.ω.width + 1) 0 ⟨d, by omega⟩ ≠
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (χ.ω.width + 1) 0 ⟨d, by omega⟩)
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
      ((eH' c : Fin (Prof.span PF.rotate + 1)) : ℕ))
    (hO : OtherColorStartsPosOr eF' eH' s p χ.ω.width (span χ.D) d) :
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
  have hm' := rotHm PF PH hm
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF := by rw [c1]; exact Prof.properPadded_zero_notMem PF
  have hlF : Fin.last (Prof.span PF) ∉ IF := by rw [c2]; exact Prof.properPadded_last_notMem PF
  have hP : startsColor eF' s = startsColor (turnPair eF) s :=
    startsColor_flags_eq (SkewRestorationClock.Domino.span_rotate_eq PF) heF' hwF'
      (turnPair_mono eF heF) (turnPair_weak eF hwF) hprime (rot_flags PF hF h0F hlF hFr eF eF')
  have hT : startsColor (turnPair eF') s = startsColor eF s :=
    startsColor_flags_eq (SkewRestorationClock.Domino.span_rotate_eq PF) (turnPair_mono eF' heF')
      (turnPair_weak eF' hwF') heF hwF hprime (rot_flags_turn PF hF h0F hlF hFr eF eF')
  have hor' : t * p ∉ startsColor eF' s := by
    rw [hP]
    intro h
    have := hsrc0 t ht1 ht
    unfold startInd at this
    simp only [add_zero, hplain, h, ite_true] at this
    norm_num at this
  have hsrc0' : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF' s) p j 0 + startInd (startsColor (turnPair eF') s) p j 0 = 1 := by
    intro j hj1 hj
    rw [hP, hT, add_comm]
    exact hsrc0 j hj1 hj
  have e1 := SkewRestorationClock.Domino.span_rotate_eq PF
  have e2 := SkewRestorationClock.Domino.span_rotate_eq PH
  generalize χ.rotate = χ' at hχ' hF'' hD' hwid hspan
  have ht' : t < span χ'.D := by rw [hspan]; exact ht
  have hw0' : 0 < χ'.ω.width := by rw [hwid]; exact hw0
  have hdw' : d ≤ χ'.ω.width := by rw [hwid]; exact hdw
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
  have hmax' : ∀ d', d < d' → d' ≤ χ'.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF.rotate) (t * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF.rotate)) (t * p) d' := by
    intro d' h1 h2
    rw [hwid] at h2
    rw [readSig_rot, readSig_rot_anti]
    exact ⟨(hmax d' h1 h2).2, (hmax d' h1 h2).1⟩
  have hsrc0'' : ∀ j, 1 ≤ j → j < span χ'.D →
      startInd (startsColor eF' s) p j 0 + startInd (startsColor (turnPair eF') s) p j 0 = 1 :=
    fun j h1 h2 => hsrc0' j h1 (by rw [← hspan]; exact h2)
  have hFne' : blk (Prof.properPaddedInverse PF.rotate) (t * p) (t * p) (χ'.ω.width + 1) 0
        ⟨d, by omega⟩ ≠
      blk (antiT (Prof.properPaddedInverse PF.rotate)) (t * p) (t * p) (χ'.ω.width + 1) 0
        ⟨d, by omega⟩ := by
    have h1 : ∀ w2 : ℕ, w2 = χ.ω.width → ∀ hd : d ≤ w2,
        blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w2 + 1) 0 ⟨d, by omega⟩ ≠
          blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w2 + 1) 0 ⟨d, by omega⟩ := by
      intro w2 hw2 hd
      subst hw2
      exact hFne
    have h2 := h1 χ'.ω.width hwid (by omega)
    rw [blk_rot, blk_rot_anti]
    exact fun h => h2 h.symm
  have hO' : OtherColorStartsPosOr eF' eH' s p χ'.ω.width (span χ'.D) d := by
    rw [hwid, hspan]; exact hO
  have hall := incl_all_of_data_gen3 hχ' hF'' hD' PF.rotate PH.rotate v' hFeq' hS' (rotHm PF PH hm)
    hw0' hnosp' hFr hHr eF' eH' heF' hwF' heH' hwH' ht1 ht' hprime hd0 hdw' hCS hmax' hsrc0'' hFne'
    hO' hor'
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
