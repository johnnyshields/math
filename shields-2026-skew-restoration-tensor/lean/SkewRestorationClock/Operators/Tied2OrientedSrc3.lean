/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2OrientedSrc3.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2UniqueInclSrc3
import SkewRestorationClock.Operators.Tied2OrientedSrc2

/-!
# The inclusions at every internal window, `hoth` in one reading per color

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): `incl_all_of_data_src_two` and `incl_all_of_data_nolast_src_two` ask, for
each color of span `d` (not an associate of `s`) that starts at local `0` of a source read, the equal start
indicators at `l != 0` in the plain or in the turned reading of the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem incl_all_of_data_src_two {F : Diagram} {χ : Chart} {p : ℕ}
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
    (χ.ω.width - d ∈ startsColor eH s →
      (∀ t', 1 ≤ t' → t' < span χ.D → ∀ E : PoleExp, (E.b : ℕ) = d → ¬ Associated E.s s →
        (t' * p ∈ startsColor eF E.s ∨ t' * p ∈ startsColor (turnPair eF) E.s) →
        ((∀ l, l ≠ 0 → l ≤ χ.ω.width →
          startInd (startsColor eH E.s) p t' l = startInd (startsColor eH E.s) p 0 l) ∨
        (∀ l, l ≠ 0 → l ≤ χ.ω.width →
          startInd (startsColor (turnPair eH) E.s) p t' l =
            startInd (startsColor (turnPair eH) E.s) p 0 l))) →
      (∀ t', 1 ≤ t' → t' < span χ.D →
        UniqueLastColumn (hm ▸ Prof.properPaddedInverse PH) χ.ω.width (t' * p) d) →
      ∀ t', 1 ≤ t' → t' < span χ.D →
        ∀ hws : t' * p + (χ.ω.width + 1) ≤ Prof.span PF + 1,
          Incl χ.ω.width (t' * p) (by omega) hws CH IH ∧
            Incl χ.ω.width (t' * p) (by omega) hws (IH.map Fin.revPerm.toEmbedding)
              (CH.map Fin.revPerm.toEmbedding)) := by
  classical
  obtain ⟨⟨b, a₀, R₀, hb, hlin, ι, hι⟩, hrowS, hmaxD, hsrc0D, himp⟩ := unique_end_loss_of_data hχ hF' hD
    PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH ht1 ht hprime hd0 hdw hCS hmax hsrc0
  have hcaps := uniqueCaps_of_data hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF eF heF hwF ht1 ht hprime
    hd0 hCS hrowS hmaxD hsrc0D hor
  intro hown hoth hlast t' ht1' ht' hws
  obtain ⟨hR1, hR2, hR3⟩ := hcaps
  obtain ⟨hmM, hp1, hM, h0Fset, hχc⟩ := chart_loss_data hχ hF' PF PH v hFeq hS hm
  obtain ⟨hm', cutsF, cutsG, cutsH, cutsK⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hF0
  subst e1 e2
  obtain ⟨e3, e4⟩ := padded_sel_unique hH hH0
  subst e3 e4
  have hMM : ∃ j', j' ≤ span χ.D ∧ span χ.D * p = j' * p := ⟨span χ.D, le_rfl, rfl⟩
  have hz0 : ∃ j', j' ≤ span χ.D ∧ (0 : ℕ) = j' * p := ⟨0, Nat.zero_le _, by simp⟩
  have hcut1 : ∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 :=
    balanced_of_isCut heF hwF hF (by simpa using (cutsF 0 ⟨0, Nat.zero_le _, by simp⟩).2)
  have hcutM : ∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < span χ.D * p →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < span χ.D * p :=
    balanced_of_isCut heF hwF hF (cutsF _ ⟨span χ.D, le_rfl, rfl⟩).1
  -- one start at `c` in the source pair of the initial head
  have hcM : span χ.D * p ∉ startsColor eF s := by
    intro h
    have := (hR2 0 (Nat.zero_le _)).mp (by simpa using h)
    obtain ⟨hh, -⟩ := this
    obtain ⟨c0, -, hc0⟩ := (mem_startsColor eF s 0).mp hh
    have h2 := c0.2
    have h3 : (c0 : Fin (Prof.span PF + 1)) = 0 := Fin.ext (by simpa using hc0)
    rw [h3] at h2
    exact h0F0 h2
  have hsrcc : startInd (startsColor eF s) p 0 (χ.ω.width - d) +
      startInd (startsColor (turnPair eF) s) p 0 (χ.ω.width - d) = 1 := by
    have t1 := turn_indicator heF hwF hprime hCS (i := 0) (j := span χ.D) (p := p) (w := χ.ω.width)
      (by omega) (by omega) hcutM (l := χ.ω.width - d) (by omega)
    simp only [zero_mul, zero_add] at t1
    have x1 : χ.ω.width - d ∈ startsColor (turnPair eF) s ↔ span χ.D * p ∈ startsColor eF s := by
      rw [t1]; simp
    unfold startInd
    simp only [zero_mul, zero_add]
    rw [if_pos hR1, if_neg (fun h => hcM (x1.mp h))]; norm_num
  -- one start at `c` in the initial head of the mate pair, then the unique owner
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F0 hlF0
  have hsum := mate_terminal_sum_one (M := span χ.D) (σ := d) (c := χ.ω.width - d) (w := χ.ω.width)
    (p := p) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hmM (by omega) (by
      have := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega); omega)
    (cutsH _ hMM).1 (cutsK _ hMM).1 (cutsF _ hMM).1 (cutsG _ hMM).1
    (by simpa using (cutsH 0 hz0).2) (by simpa using (cutsK 0 hz0).2)
    (by simpa using (cutsF 0 hz0).2) (by simpa using (cutsG 0 hz0).2)
    (exists_variation (Prof.span PF)) (bb' := b) hb (by omega) hlin hprime.irreducible ι hι hCS
    (fun y hy => (hR3 y hy).1) (fun y hy => (hR3 y hy).2) hsrcc
  have huniq : χ.ω.width - d ∉ startsColor (turnPair eH) s := by
    have : startInd (startsColor eH s) p 0 (χ.ω.width - d) +
        startInd (startsColor (turnPair eH) s) p 0 (χ.ω.width - d) = 1 := hsum
    exact huniq_of_sum this hown
  have hloss := himp (srcShape_of_terminal heF hwF hprime hCS (w := χ.ω.width) (c := χ.ω.width - d)
    (M := span χ.D) (p := p) (by omega) hmM hcut1 hcutM hR1 hR2) hown huniq

  obtain ⟨hmM, hp1, hM, h0Fset, hχc⟩ := chart_loss_data hχ hF' PF PH v hFeq hS hm
  obtain ⟨hm', cutsF, cutsG, cutsH, cutsK⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hF0
  subst e1 e2
  obtain ⟨e3, e4⟩ := padded_sel_unique hH hH0
  subst e3 e4
  have hincl := chart_source_incl hχ hF' PF v hFeq _ _ hF
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span PF →
      ∃ D : DerL, IsVariation D (Prof.span PF) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    exists_variation (Prof.span PF)
  have hz : ∀ (L : Matrix (Fin (Prof.span PF + 1)) (Fin (Prof.span PF + 1)) LambdaField),
      (∀ t, (∃ j, j ≤ span χ.D ∧ t = j * p) → IsCut L t ∧ IsCut L (t + (χ.ω.width + 1))) →
      IsCut L (χ.ω.width + 1) := fun L h => by simpa using (h 0 ⟨0, by omega, by simp⟩).2
  have hj : ∃ j', j' ≤ span χ.D ∧ t' * p = j' * p := ⟨t', ht'.le, rfl⟩
  have hpos : 1 ≤ t' * p := Nat.mul_pos (by omega) (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := hincl (t' * p) ⟨t', ht1', ht', rfl⟩ hws
  have hH0' := hz _ cutsH
  have mr := mate_row0_vanish (d := d) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hws hpos
    (cutsH _ hj).1 (cutsH _ hj).2 (cutsK _ hj).1 (cutsK _ hj).2 (cutsF _ hj).1 (cutsF _ hj).2
    (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsH) (hz _ cutsK) (hz _ cutsF) (hz _ cutsG) hvar
    (fun y hy => (hrowS _ ⟨t', ht1', ht', rfl⟩ y hy).1)
    (fun y hy => (hrowS _ ⟨t', ht1', ht', rfl⟩ y hy).2)
  have hl := hlast t' ht1' ht'
  obtain ⟨hrd, hD0, hD1⟩ := hl hdw
  refine incl_of_unique_end_window_src_two heH hwH hH h0H0 hlH0 hF h0F0 hlF0 hχc hws
    (cutsF _ hj).1 (cutsF _ hj).2 (hz _ cutsF) (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsG)
    (cutsH _ hj).1 (cutsH _ hj).2 (hz _ cutsH) (cutsK _ hj).1 (cutsK _ hj).2 (hz _ cutsK)
    a1 a2 a3 a4 hpos hvar hd0 hdw mr.1 mr.2 heF hwF
    (fun y hy => (hrowS _ ⟨t', ht1', ht', rfl⟩ y hy).1)
    (fun y hy => (hrowS _ ⟨t', ht1', ht', rfl⟩ y hy).2) ?_ hrd hD0 hD1
  intro E hE hstart
  have hirr := E.hirr
  have hmem : ∀ SC : Finset ℕ, startInd SC p t' 0 = 1 → t' * p ∈ SC := fun SC h => by
    by_contra hn
    simp [startInd, hn] at h
  have hsrcmem : t' * p ∈ startsColor eF E.s ∨ t' * p ∈ startsColor (turnPair eF) E.s := by
    rcases hstart with h | h
    · rw [head_start_eq_startInd heF hwF hF _ (cutsF _ hj).1 (cutsF _ hj).2 hirr rfl (Nat.zero_le _)]
        at h
      exact Or.inl (hmem _ h)
    · rw [head_start_eq_startInd (turnPair_mono eF heF) (turnPair_weak eF hwF) hF2 _
        (cutsG _ hj).1 (cutsG _ hj).2 hirr rfl (Nat.zero_le _)] at h
      exact Or.inr (hmem _ h)
  have hH2 := (board_antiT hH h0H0 hlH0).1
  have hK0' := hz _ cutsK
  have hPl : ∀ l, l ≤ χ.ω.width →
      (HeadBoard.ofWindow heH hwH hH (hws) (cutsH _ hj).1 (cutsH _ hj).2).start E.s l =
        startInd (startsColor eH E.s) p t' l := fun l hlw =>
    head_start_eq_startInd heH hwH hH _ (cutsH _ hj).1 (cutsH _ hj).2 hirr rfl hlw
  have hPl0 : ∀ l, l ≤ χ.ω.width →
      (HeadBoard.ofWindow heH hwH hH (by omega : 0 + (χ.ω.width + 1) ≤ Prof.span PF + 1)
        (isCut_zero _) (by simpa using hH0')).start E.s l =
        startInd (startsColor eH E.s) p 0 l := fun l hlw =>
    head_start_eq_startInd (i := 0) (p := p) heH hwH hH _ (isCut_zero _)
      (by simpa using hH0') hirr (by simp) hlw
  have hTl : ∀ l, l ≤ χ.ω.width →
      (HeadBoard.ofWindow (turnPair_mono eH heH) (turnPair_weak eH hwH) hH2 (hws)
        (cutsK _ hj).1 (cutsK _ hj).2).start E.s l =
        startInd (startsColor (turnPair eH) E.s) p t' l := fun l hlw =>
    head_start_eq_startInd (turnPair_mono eH heH) (turnPair_weak eH hwH) hH2 _
      (cutsK _ hj).1 (cutsK _ hj).2 hirr rfl hlw
  have hTl0 : ∀ l, l ≤ χ.ω.width →
      (HeadBoard.ofWindow (turnPair_mono eH heH) (turnPair_weak eH hwH) hH2
        (by omega : 0 + (χ.ω.width + 1) ≤ Prof.span PF + 1) (isCut_zero _)
        (by simpa using hK0')).start E.s l =
        startInd (startsColor (turnPair eH) E.s) p 0 l := fun l hlw =>
    head_start_eq_startInd (i := 0) (p := p) (turnPair_mono eH heH) (turnPair_weak eH hwH) hH2 _
      (isCut_zero _) (by simpa using hK0') hirr (by simp) hlw
  by_cases hass : Associated E.s s
  · left
    intro l hl0
    by_cases hlw : l ≤ χ.ω.width
    · rw [hPl l hlw, hPl0 l hlw, startsColor_congr_assoc eH hass]
      exact startInd_chain hloss ht' hlw
    · replace hlw := Nat.lt_of_not_le hlw
      rw [HeadBoard.start_eq_zero _ _ hlw, HeadBoard.start_eq_zero _ _ hlw]
  · rcases hoth t' ht1' ht' E hE hass hsrcmem with h | h
    · left
      intro l hl0
      by_cases hlw : l ≤ χ.ω.width
      · rw [hPl l hlw, hPl0 l hlw]; exact h l hl0 hlw
      · replace hlw := Nat.lt_of_not_le hlw
        rw [HeadBoard.start_eq_zero _ _ hlw, HeadBoard.start_eq_zero _ _ hlw]
    · right
      intro l hl0
      by_cases hlw : l ≤ χ.ω.width
      · rw [hTl l hlw, hTl0 l hlw]; exact h l hl0 hlw
      · replace hlw := Nat.lt_of_not_le hlw
        rw [HeadBoard.start_eq_zero _ _ hlw, HeadBoard.start_eq_zero _ _ hlw]

theorem incl_all_of_data_nolast_src_two {F : Diagram} {χ : Chart} {p : ℕ}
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
    (hor : t * p ∉ startsColor eF s) :
    (χ.ω.width - d ∈ startsColor eH s →
      (∀ t', 1 ≤ t' → t' < span χ.D → ∀ E : PoleExp, (E.b : ℕ) = d → ¬ Associated E.s s →
        (t' * p ∈ startsColor eF E.s ∨ t' * p ∈ startsColor (turnPair eF) E.s) →
        ((∀ l, l ≠ 0 → l ≤ χ.ω.width →
          startInd (startsColor eH E.s) p t' l = startInd (startsColor eH E.s) p 0 l) ∨
        (∀ l, l ≠ 0 → l ≤ χ.ω.width →
          startInd (startsColor (turnPair eH) E.s) p t' l =
            startInd (startsColor (turnPair eH) E.s) p 0 l))) →
      ∀ t', 1 ≤ t' → t' < span χ.D →
        ∀ hws : t' * p + (χ.ω.width + 1) ≤ Prof.span PF + 1,
          Incl χ.ω.width (t' * p) (by omega) hws CH IH ∧
            Incl χ.ω.width (t' * p) (by omega) hws (IH.map Fin.revPerm.toEmbedding)
              (CH.map Fin.revPerm.toEmbedding)) := by
  intro hown hoth
  obtain ⟨-, hrowS, -⟩ := unique_end_loss_of_data hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF
    hwF heH hwH ht1 ht hprime hd0 hdw hCS hmax hsrc0
  have hlast := uniqueLastColumn_chart hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH
    ht1 ht hd0 hdw hrowS hFne
  exact incl_all_of_data_src_two hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH ht1 ht
    hprime hd0 hdw hCS hmax hsrc0 hor hown hoth hlast

end SkewRestorationClock.Operators
