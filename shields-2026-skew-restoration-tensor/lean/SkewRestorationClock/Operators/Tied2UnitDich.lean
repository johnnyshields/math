/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2UnitDich.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2UnitEnd

/-!
# One reading of the mate owns the terminal unit

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "Orient toward its terminal owner", for the unit.
`owner_dich_unit_of_data`: with the data of `incl_all_of_unit`, the mate pair has exactly one unit start
at local `0` of the terminal head (`start_sum_one_unit`), so its plain or its turned reading has a unit
start at the local position `w` of the initial head (`turn_indicator_unit`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Ribbon.Homog

theorem owner_dich_unit_of_data {F : Diagram} {χ : Chart} {p : ℕ}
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
    (χ.ω.width ∈ startsColor eH 1 ∨ χ.ω.width ∈ startsColor (turnPair eH) 1) := by
  classical
  have hcaps := uniqueCapsUnit_of_noPosSig hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF eF heF hwF ht1 ht
    hno hone hor
  obtain ⟨hR1, hR2, hR3⟩ := hcaps
  have hrowS := hrowS_of_noPosSig hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF eF heF hwF ht1 ht hno
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm', cutsF, cutsG, cutsH, cutsK⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have hjp : ∀ j, j ≤ span χ.D → ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := fun j hj => ⟨j, hj, rfl⟩
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hneutral := source_heads_eq_of_nospan hχ hF' hD PF PH v hFeq hS hm hw0 hnosp
  -- the unit start at the local position `0` of every internal source head
  have hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF 1) p j 0 + startInd (startsColor (turnPair eF) 1) p j 0 = 1 := by
    obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
    obtain ⟨e1, e2⟩ := padded_sel_unique hF hF0
    subst e1 e2
    obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
    obtain ⟨hF2, -, -⟩ := board_antiT hF h0F0 hlF0
    have heT := turnPair_mono eF heF
    have hwT := turnPair_weak eF hwF
    intro j hj1 hjM
    have hwj : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd j hjM.le; omega
    have hwt : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd t ht.le; omega
    obtain ⟨s1, s2, s3, s4⟩ := head_sel_eq PF hspanP (by omega) hj1 hjM ht1 ht hneutral hwj hwt
    have hplain : j * p + 0 ∈ startsColor eF 1 ↔ t * p + 0 ∈ startsColor eF 1 :=
      startsColor_shift_y heF hwF hF hwj hwt (cutsF _ (hjp j hjM.le)).1 (cutsF _ (hjp j hjM.le)).2
        (cutsF _ (hjp t ht.le)).1 (cutsF _ (hjp t ht.le)).2 (by rw [c1]; exact s1)
        (by rw [c2]; exact s2) 1 (Nat.zero_le _)
    have hturn : j * p + 0 ∈ startsColor (turnPair eF) 1 ↔ t * p + 0 ∈ startsColor (turnPair eF) 1 :=
      startsColor_shift_y heT hwT hF2 hwj hwt (cutsG _ (hjp j hjM.le)).1 (cutsG _ (hjp j hjM.le)).2
        (cutsG _ (hjp t ht.le)).1 (cutsG _ (hjp t ht.le)).2 (by rw [c2]; exact s4)
        (by rw [c1]; exact s3) 1 (Nat.zero_le _)
    unfold startInd at hone ⊢
    simp only [add_zero] at hone hplain hturn ⊢
    by_cases hp1 : t * p ∈ startsColor eF 1
    · exact absurd hp1 hor
    · rw [if_neg (fun h => hp1 (hplain.mp h))]
      rw [if_neg hp1] at hone
      have h2 : t * p ∈ startsColor (turnPair eF) 1 := by
        by_contra h
        rw [if_neg h] at hone
        norm_num at hone
      rw [if_pos (hturn.mpr h2)]
      norm_num
  have hcutE : ∀ j, j ≤ span χ.D → ∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < j * p →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < j * p := fun j hj =>
    balanced_of_isCut heF hwF hF (cutsF _ (hjp j hj)).1
  have hcut1 : ∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 := by
    have := balanced_of_isCut heF hwF hF (cutsF _ (hjp 0 (Nat.zero_le _))).2
    simpa using this
  obtain ⟨hmM, hp1, hM2, h0Fset, hχc⟩ := chart_loss_data hχ hF' PF PH v hFeq hS hm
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
  -- the mate orientation: one unit start at the local position `0` of the terminal head
  have hMi : span χ.D * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  have hi1M : 1 ≤ span χ.D * p := Nat.mul_pos (by omega) (by omega)
  have hjM : ∃ j', j' ≤ span χ.D ∧ span χ.D * p = j' * p := ⟨_, le_rfl, rfl⟩
  have mrM := mate_row0_vanish (d := 0) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hMi hi1M
    (cutsH _ hjM).1 (cutsH _ hjM).2 (cutsK _ hjM).1 (cutsK _ hjM).2 (cutsF _ hjM).1
    (cutsF _ hjM).2 (cutsG _ hjM).1 (cutsG _ hjM).2 (hz _ cutsH) (hz _ cutsK) (hz _ cutsF)
    (hz _ cutsG) hvar (fun y hy => (hR3 y hy).1) (fun y hy => (hR3 y hy).2)
  have h0st : (0 : ℕ) ∉ startsColor eF 1 := by
    intro h
    obtain ⟨c, -, hc⟩ := (mem_startsColor eF 1 0).mp h
    have h3 : (c : Fin (Prof.span PF + 1)) = 0 := Fin.ext hc
    exact h0F0 (h3 ▸ c.2)
  have hsrcM : startInd (startsColor eF 1) p (span χ.D) 0 +
      startInd (startsColor (turnPair eF) 1) p (span χ.D) 0 = 1 := by
    have hA := turn_indicator_unit heF hwF (i := span χ.D) (j := 0) (p := p) (w := χ.ω.width)
      (by rw [hspanP]; simp) (hcutE 0 (Nat.zero_le _)) (l := 0) (Nat.zero_le _)
    simp only [zero_mul, zero_add, add_zero, Nat.sub_zero] at hA
    have h1 : span χ.D * p ∈ startsColor (turnPair eF) 1 := hA.mpr ⟨Nat.zero_le _, hR1⟩
    have h2 : span χ.D * p ∉ startsColor eF 1 := by
      intro h
      have := (hR2 0 (Nat.zero_le _)).mp (by simpa using h)
      exact h0st this.1
    unfold startInd
    simp only [add_zero, h1, if_true, h2, if_false]
    norm_num
  have hsumM := start_sum_one_unit (i := span χ.D) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hMi
    hi1M (cutsH _ hjM).1 (cutsH _ hjM).2 (cutsK _ hjM).1 (cutsK _ hjM).2 (cutsF _ hjM).1
    (cutsF _ hjM).2 (cutsG _ hjM).1 (cutsG _ hjM).2 (hz _ cutsH) (hz _ cutsK) (hz _ cutsF)
    (hz _ cutsG) hvar mrM.1 mrM.2 (fun y hy => (hR3 y hy).1) (fun y hy => (hR3 y hy).2) hsrcM
  have hA := turn_indicator_unit heH hwH (i := span χ.D) (j := 0) (p := p) (w := χ.ω.width)
    (by rw [hspanP]; simp) ((fun j hj => balanced_of_isCut heH hwH hH (cutsH _ (hjp j hj)).1) 0
      (Nat.zero_le _)) (l := 0) (Nat.zero_le _)
  have hB := turn_indicator_unit heH hwH (i := 0) (j := span χ.D) (p := p) (w := χ.ω.width)
    (by rw [hspanP]; simp) ((fun j hj => balanced_of_isCut heH hwH hH (cutsH _ (hjp j hj)).1)
      (span χ.D) le_rfl) (l := χ.ω.width) le_rfl
  simp only [zero_mul, zero_add, add_zero, Nat.sub_zero, Nat.sub_self] at hA hB
  unfold startInd at hsumM
  simp only [add_zero] at hsumM
  by_cases h1 : span χ.D * p ∈ startsColor eH 1
  · exact Or.inr (hB.mpr ⟨le_rfl, h1⟩)
  · have h2 : span χ.D * p ∈ startsColor (turnPair eH) 1 := by
      by_contra h2
      rw [if_neg h1, if_neg h2] at hsumM
      omega
    exact Or.inl (hA.mp h2).2

end SkewRestorationClock.Operators
