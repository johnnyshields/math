/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/NonribbonNativeSlots.lean (cited tensor)
import SkewRestorationTensor.RestorationAssembly
import SkewRestorationTensor.RibbonHeadSupport
import SkewRestorationTensor.DirectFreeHeads
import SkewRestorationTensor.LemCellProved
import SkewRestorationClock.Probes.EndCuts

/-!
# The native slots of a nonribbon mate

In `subsec:marked`, the covered and free heads of a nonribbon mate lie between its actual caps.
The end cuts give populations `w + 2` and `w`.  Every varying head label lies in the difference
of the two supports, independently of the variation on private intervals.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- When the internal heads lie between the caps and the cap populations differ by two, the
initial support minus the terminal support witnesses `NativeSlots`. -/
theorem nativeSlots_of_head_sandwich {H : Diagram} {p w M : ℕ} (hH : IsConnectedSkew H)
    (hM : 2 ≤ M) (hw : w < p) (hN : span H = M * p + w)
    (hincl : ∀ j, 1 ≤ j → j < M → FreeHeadAt H p w M j)
    (hpop : (headSupp H p w 0).card = (headSupp H p w M).card + 2) :
    NativeSlots p w H := by
  classical
  have hcaps := (hincl 1 le_rfl (by omega)).2.trans (hincl 1 le_rfl (by omega)).1
  have hs : HeadSandwich H p w M := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨fun _ h => h, hcaps⟩
    rcases hk.lt_or_eq with hlt | rfl
    · exact hincl k hk0 hlt
    · exact ⟨hcaps, fun _ h => h⟩
  refine ⟨headSupp H p w 0 \ headSupp H p w M, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hcaps, hpop]
    omega
  · rintro ⟨ℓ, r⟩ hr ha
    obtain ⟨i, hi, j, hj, hir, hjr, hne⟩ := varies_iff_support.mp (mem_variesSet.mp ha).2
    have hiN : i ≤ span H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjN : j ≤ span H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_contra hn
    have fixed (k : ℕ) (hk : k ≤ span H) (hkr : k % p = r) :
        (ℓ, r) ∈ headSupp H p w 0 ↔ support (wordX H) (wordY H) ℓ k = 1 := by
      have hsplit : k / p * p + r = k := by
        simpa only [hkr, Nat.mul_comm p (k / p)] using Nat.div_add_mod k p
      have hq : k / p ≤ M := by
        by_contra! hq
        have hmul := Nat.mul_le_mul_right p (show M + 1 ≤ k / p by omega)
        rw [Nat.add_mul, one_mul] at hmul
        omega
      have hmem : (ℓ, r) ∈ headSupp H p w (k / p) ↔ support (wordX H) (wordY H) ℓ k = 1 := by
        rw [mem_headSupp_iff, hsplit, and_iff_right (Nat.lt_succ_of_le hr)]
      obtain ⟨hto, hfrom⟩ := hs (k / p) hq
      refine ⟨fun h => hmem.mp (hfrom ?_), fun h => hto (hmem.mpr h)⟩
      by_contra ht
      exact hn (Finset.mem_sdiff.mpr ⟨h, ht⟩)
    have he := (fixed i hiN hir).symm.trans (fixed j hjN hjr)
    apply hne
    rcases support_binary hH hiN ℓ with hi0 | hi1
    · rcases support_binary hH hjN ℓ with hj0 | hj1
      · exact hi0.trans hj0.symm
      · have := he.mpr hj1
        omega
    · exact hi1.trans (he.mp hi1).symm

/-- At width zero the initial cap contains both phase-zero labels and the terminal cap is empty. -/
private theorem head_sandwich_width_zero {H : Diagram} {p M : ℕ} (hH : IsConnectedSkew H)
    (hN : span H = M * p) (j : ℕ) : FreeHeadAt H p 0 M j := by
  constructor
  · rintro ⟨ℓ, r⟩ hr
    rw [mem_headSupp_iff] at hr ⊢
    obtain rfl : r = 0 := by omega
    cases ℓ <;> simp [support, wordX_zero, wordY_zero]
  · rintro ⟨ℓ, r⟩ hr
    rw [mem_headSupp_iff] at hr
    obtain rfl : r = 0 := by omega
    cases ℓ <;> simp [support, ← hN, wordX_span hH, wordY_span hH] at hr

/-- The unit cuts of the two caps give their individual support populations. -/
private theorem cap_populations_of_cuts {r p w M : ℕ} (P : Profile (r + 1)) (hp : 1 ≤ p)
    (hM : 1 ≤ M) (hN : Prof.span P = M * p + w)
    (c0 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (cM : IsCut (Prof.properPaddedInverse P) (M * p)) :
    (headSupp P.cells p w 0).card = w + 2 ∧ (headSupp P.cells p w M).card = w := by
  have hMp := Nat.mul_pos hM hp
  have h0 := height_of_isCut P (q := w + 1) (by omega) (by omega) c0
  have hcount := card_headSupp (word_binary P.isConnectedSkew_cells) p w 0
  simp only [heightB, wordHeight, Nat.add_sub_cancel] at h0
  simp only [zero_mul, zero_add, h0] at hcount
  have hdiff := headSupp_pop_of_cuts P hM hp hN c0 cM
  omega

/-- A connected Schur mate of a proper nonribbon chart has at most two varying head labels.
Restoration is used only for charted components of strictly smaller area. -/
theorem nonribbon_native_slots {F H : Diagram} {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hch : χ.IsChartOf F)
    (hD : ¬ IsRibbonOuter χ.D) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F)
    (ih : ∀ m < F.card, Ribbon.ThmPitchAt m) : NativeSlots p χ.ω.width H := by
  classical
  have hχp : IsProperLegalOfPitch χ p := ⟨hχ, hp⟩
  have hnr : ¬ IsRibbon χ.D := fun h => hD h.2
  obtain ⟨hspanF, -, hM, hp2, hw⟩ := hχp.span_data hch
  have hF := isConnectedSkew_of_chart hχ hch
  have hN := (span_eq_of_cellSchur_eq hH hF hS).trans hspanF
  obtain ⟨r, PF, u, hu⟩ := Grid.exists_profile_succ_of_chart hχp hch hnr
  obtain ⟨m, PH, v, hv⟩ := hH.exists_profile
  have hrowsF : numRows F = (r + 1) + 1 := by
    rw [hu]
    exact numRows_translate_cells PF u
  have hrowsH : numRows H = m + 1 := by
    rw [hv]
    exact numRows_translate_cells PH v
  have hm : m = r + 1 := by
    have := numRows_eq_of_cellSchur_eq hH hF hS
    omega
  subst m
  have hspanH : span H = span PH.cells := by rw [hv, SkewGluing.span_translate]
  have hspanP : Prof.span PH = span χ.D * p + χ.ω.width :=
    Prof.span_cells.symm.trans (hspanH.symm.trans hN)
  have htranslate (j : ℕ) : headSupp H p χ.ω.width j = headSupp PH.cells p χ.ω.width j := by
    rw [hv, Domino.headSupp_translate PH.isConnectedSkew_cells]
  have hM' : span χ.D = span χ.D - 1 + 1 := by omega
  obtain ⟨c0, cM⟩ := nonribbonEndCuts F χ p hχp hch hnr H hH hS PH v hv hM'
  rw [← hM'] at cM
  obtain ⟨hi, ht⟩ := cap_populations_of_cuts PH (by omega) (by omega) hspanP c0 cM
  apply nativeSlots_of_head_sandwich hH hM hw hN ?_ (by rw [htranslate, htranslate, hi, ht])
  intro j hj hjM
  by_cases hw0 : χ.ω.width = 0
  · rw [hw0]
    exact head_sandwich_width_zero hH (by simpa only [hw0, Nat.add_zero] using hN) j
  obtain ⟨large, hcov, hfree⟩ :=
    Grid.nonribbon_headLayoutP_of_isNative cell_admission_from_literal
      free_head_is_native_from_trace F.card ih F χ p hχp hch rfl hnr H hH hS
  by_cases hc : ∃ a l, large a l ∧ a ≤ j ∧ j ≤ a + l
  · obtain ⟨a, l, hal, haj, hjl⟩ := hc
    exact sandwich_of_covered' hH (by omega) hw (by omega) hN
      (coveredHeadAt'_of_P ih hp2 hw (hcov a l hal j haj hjl))
  · have hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
      have := Nat.mul_le_mul_right p hjM.le
      omega
    have hB := hfree j hj hjM (fun a l hal hb => hc ⟨a, l, hal, hb⟩) PH v hv (by omega)
      hws hspanP.symm
    have hb := freeHeadAt_of_between PH (by omega) PH.isConnectedSkew_cells hspanP hj hjM hw
      (by omega) hws hspanP.symm hB
    simpa only [FreeHeadAt, htranslate] using hb

end SkewRestorationTensor
