/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2FlipUnit.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Flip
import SkewRestorationClock.Operators.Tied2UnitEnd

/-!
# The unit branch with the unit in the plain read

The half-turn gives the unit branch (`ribbonSelIncl_unit_branch`) when the unit at the local position `0` is
in the plain source read: `ribbonSelIncl_unit_flip`.  The starts of units depend on the flags only
(`mem_startsUnit_flags`), so the half-turn exchanges the two readings (`startsUnit_flags_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Ribbon.Homog SkewRestorationClock.Words

theorem startsUnit_flags_eq {m1 m2 : ℕ} (hm : m1 = m2) {C1 I1 : Finset (Fin (m1 + 1))}
    {C2 I2 : Finset (Fin (m2 + 1))} {e1 : C1 ≃ I1} {e2 : C2 ≃ I2}
    (he1 : ∀ c d : C1, ((c : Fin (m1 + 1)) : ℕ) < (d : Fin (m1 + 1)) →
      ((e1 c : Fin (m1 + 1)) : ℕ) < ((e1 d : Fin (m1 + 1)) : ℕ))
    (hw1 : ∀ c : C1, ((c : Fin (m1 + 1)) : ℕ) ≤ ((e1 c : Fin (m1 + 1)) : ℕ))
    (he2 : ∀ c d : C2, ((c : Fin (m2 + 1)) : ℕ) < (d : Fin (m2 + 1)) →
      ((e2 c : Fin (m2 + 1)) : ℕ) < ((e2 d : Fin (m2 + 1)) : ℕ))
    (hw2 : ∀ c : C2, ((c : Fin (m2 + 1)) : ℕ) ≤ ((e2 c : Fin (m2 + 1)) : ℕ))
    (hf : boardFlags e1 = boardFlags e2) : startsColor e1 1 = startsColor e2 1 := by
  subst hm
  ext x
  rw [mem_startsUnit_flags he1 hw1, mem_startsUnit_flags he2 hw2, hf]

/-- **The unit branch with the unit in the plain source read**, through the half-turn. -/
theorem ribbonSelIncl_unit_flip {F : Diagram} {χ : Chart} {p : ℕ}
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
    (χ.ω.width ∈ startsColor eH' 1 →
      (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
          Incl χ.ω.width (j * p) hwz hws (Finset.univ.image (Prof.properCol PH))
            (Finset.univ.image (Prof.properRow PH))) ∧
        (∀ j, 1 ≤ j → j < M' + 1 →
          ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
          Incl χ.ω.width ((M' + 1 - j) * p) hwz hws
            ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
            ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding))) := by
  classical
  intro hown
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
  have key := incl_all_of_unit hχ' hF'' hD' PF.rotate PH.rotate v' hFeq' hS' (rotHm PF PH hm) hw0'
    hnosp' hFr hHr eF' eH' heF' hwF' heH' hwH' ht1 ht' hno' hone' hor'
  have hall := key (by rw [hwid]; exact hown)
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
