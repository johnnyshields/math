/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2OtherFromLoss.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2LossOther
import SkewRestorationClock.Operators.Tied2OtherGen3

/-!
# `OtherColorStartsPosOr` from the loss path of the other signature color

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `prop:admission`).  `otherPosOr_nonflip`: the signature color `s` is in the
turned source read.  A color `E.s` of span `d`, not an associate of `s`, that starts at local `0` of a source
read at the head `t'` starts it in the plain read (the turned start at local `0` is the component of `s`),
so `loss_other_color` gives its loss path on the plain or on the turned reading of the mate, and
`startInd_chain` gives the equal start indicators at the head `t'` and at the initial head: the input
`OtherColorStartsPosOr` of the gen3 chain is a theorem, for every mate.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem otherPosOr_nonflip {F : Diagram} {χ : Chart} {p : ℕ}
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
    (hor : t * p ∉ startsColor eF s) :
    OtherColorStartsPosOr eF eH s p χ.ω.width (span χ.D) d := by
  classical
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have hneutral := source_heads_eq_of_nospan hχ hF' hD PF PH v hFeq hS hm hw0 hnosp
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF := by rw [c1]; exact Prof.properPadded_zero_notMem PF
  have hlF : Fin.last (Prof.span PF) ∉ IF := by rw [c2]; exact Prof.properPadded_last_notMem PF
  obtain ⟨hF2, -, -⟩ := board_antiT hF h0F hlF
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have hjp : ∀ j, j ≤ span χ.D → ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := fun j hj => ⟨j, hj, rfl⟩
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hNp : ∀ (s0 : Lambda) (j : ℕ), 1 ≤ j → j < span χ.D →
      (j * p ∈ startsColor eF s0 ↔ t * p ∈ startsColor eF s0) := by
    intro s0 j hj1 hjM
    have hwj : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd j hjM.le; omega
    have hwt : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd t ht.le; omega
    obtain ⟨s1, s2, s3, s4⟩ := head_sel_eq PF hspanP (by omega) hj1 hjM ht1 ht hneutral hwj hwt
    have := startsColor_shift_y heF hwF hF hwj hwt (cutsF _ (hjp j hjM.le)).1
      (cutsF _ (hjp j hjM.le)).2 (cutsF _ (hjp t ht.le)).1 (cutsF _ (hjp t ht.le)).2
      (by rw [c1]; exact s1) (by rw [c2]; exact s2) s0 (y := 0) (Nat.zero_le _)
    simpa using this
  have hNt : ∀ (s0 : Lambda) (j : ℕ), 1 ≤ j → j < span χ.D →
      (j * p ∈ startsColor (turnPair eF) s0 ↔ t * p ∈ startsColor (turnPair eF) s0) := by
    intro s0 j hj1 hjM
    have hwj : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd j hjM.le; omega
    have hwt : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd t ht.le; omega
    obtain ⟨s1, s2, s3, s4⟩ := head_sel_eq PF hspanP (by omega) hj1 hjM ht1 ht hneutral hwj hwt
    have := startsColor_shift_y heT hwT hF2 hwj hwt (cutsG _ (hjp j hjM.le)).1
      (cutsG _ (hjp j hjM.le)).2 (cutsG _ (hjp t ht.le)).1 (cutsG _ (hjp t ht.le)).2
      (by rw [c2]; exact s4) (by rw [c1]; exact s3) s0 (y := 0) (Nat.zero_le _)
    simpa using this
  -- the color `s` is in the turned read at every internal head
  have hTstart : t * p ∈ startsColor (turnPair eF) s := by
    have := hsrc0 t ht1 ht
    unfold startInd at this
    simp only [add_zero] at this
    rw [if_neg hor] at this
    by_contra h
    rw [if_neg h] at this
    norm_num at this
  intro t' ht1' ht' E hE hass hsrc
  have hs' := E.hirr.prime
  have hturn_s : ∀ j, 1 ≤ j → j < span χ.D → j * p ∈ startsColor (turnPair eF) s :=
    fun j h1 h2 => (hNt s j h1 h2).mpr hTstart
  have hsrc' : t' * p ∈ startsColor eF E.s := by
    rcases hsrc with h | h
    · exact h
    · exact absurd (startsColor_assoc_of_mem (turnPair eF) h (hturn_s t' ht1' ht')) hass
  have hCS' : ColorSpan E.s d := by
    have := colorSpan_of_pole heF hwF E hsrc'
    rwa [hE] at this
  have hass' : ¬ Associated E.s s := hass
  have hst' : t * p ∈ startsColor eF E.s := (hNp E.s t' ht1' ht').mp hsrc'
  rcases loss_other_color hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH ht1 ht
      hprime hd0 hdw hCS hmax hsrc0 hor hs' hCS' hass' hst' with h | h
  · left
    intro l hl0 hl
    exact startInd_chain (c := χ.ω.width - d) h ht' hl
  · right
    intro l hl0 hl
    exact startInd_chain (c := χ.ω.width - d) h ht' hl

/-- **The flip form**: the signature color in the plain read, on the boards of the half-turn. -/
theorem otherPosOr_flip {F : Diagram} {χ : Chart} {p : ℕ}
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
    (hplain : t * p ∈ startsColor eF s) :
    ∀ R : RotBoards PF PH hm, OtherColorStartsPosOr R.eF R.eH s p χ.ω.width (span χ.D) d := by
  classical
  intro R
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF := by rw [c1]; exact Prof.properPadded_zero_notMem PF
  have hlF : Fin.last (Prof.span PF) ∉ IF := by rw [c2]; exact Prof.properPadded_last_notMem PF
  obtain ⟨hχ', hF'', hD', ⟨v', hFeq'⟩, hS', hwid, hspan⟩ := rot_chart_data hχ hF' hD PF PH v hFeq hS
  have hP : startsColor R.eF s = startsColor (turnPair eF) s :=
    startsColor_flags_eq (SkewRestorationClock.Domino.span_rotate_eq PF) R.heF R.hwF
      (turnPair_mono eF heF) (turnPair_weak eF hwF) hprime (rot_flags PF hF h0F hlF R.hF eF R.eF)
  have hT : startsColor (turnPair R.eF) s = startsColor eF s :=
    startsColor_flags_eq (SkewRestorationClock.Domino.span_rotate_eq PF)
      (turnPair_mono R.eF R.heF) (turnPair_weak R.eF R.hwF) heF hwF hprime
      (rot_flags_turn PF hF h0F hlF R.hF eF R.eF)
  have hor' : t * p ∉ startsColor R.eF s := by
    rw [hP]
    intro h
    have := hsrc0 t ht1 ht
    unfold startInd at this
    simp only [add_zero, hplain, h, ite_true] at this
    norm_num at this
  have hsrc0' : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor R.eF s) p j 0 + startInd (startsColor (turnPair R.eF) s) p j 0 = 1 := by
    intro j hj1 hj
    rw [hP, hT, add_comm]
    exact hsrc0 j hj1 hj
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
  have hsrc0₂ : ∀ j, 1 ≤ j → j < span χ'.D →
      startInd (startsColor R.eF s) p j 0 + startInd (startsColor (turnPair R.eF) s) p j 0 = 1 :=
    fun j h1 h2 => hsrc0' j h1 (by rw [← hspan]; exact h2)
  have key := otherPosOr_nonflip hχ' hF'' hD' PF.rotate PH.rotate v' hFeq' hS' (rotHm PF PH hm) hw0'
    hnosp' R.hF R.hH R.eF R.eH R.heF R.hwF R.heH R.hwH ht1 ht' hprime hd0 hdw' hCS hmax' hsrc0₂ hor'
  rw [hwid, hspan] at key
  exact key

end SkewRestorationClock.Operators
