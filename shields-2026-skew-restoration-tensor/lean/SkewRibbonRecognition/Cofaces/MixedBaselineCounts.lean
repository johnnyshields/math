-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedBaselineCounts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedBaselineCounts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedBaselineCounts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedBaselineZ
import SkewRibbonRecognition.Cofaces.CohChartPoint
import SkewRibbonRecognition.Cofaces.TwoCopyMatrix

/-!
# The diagonal blocks of the mixed baseline are invertible

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart`, `ph:two-copy-equation`
(`ph:mixed-baseline-det`): the mark block `Â = det JT(X_W, C₊ ∪ {s})` and the private block
`C_priv = det JT(B₋, C₋)` are weak skew determinants of the coherent letters, so they are nonzero.
The interlacing of the row and column lists comes from the height word `h_J`: on `[θ, v]` and on
`[θ, r - 1]` the word difference is `h_J(v) - h_J(θ - 1) ≤ 0`, and `h_J(r - 1) - h_J(θ - 1) ≤ 0`.

* `count_mixCs_le`, `count_ordCm_le_d`: the threshold counts.
* `det_Ahat_ne_zero`, `det_Cpriv_ne_zero`: the two blocks over `cohH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section Counts

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem card_mixCs : (mixCs ω s t).card = (ordBp ω).card := by
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  unfold mixCs
  rw [Finset.card_insert_of_notMem (by simp [mem_mixCp]), card_ordBp_eq_mixCp hl hc hph]

/-- The word difference on `[θ, v]` is at most `0` for `θ ≥ 1`. -/
theorem sum_mark_window_d (θ : ℤ) (hθ0 : 1 ≤ θ) (hθv : θ ≤ ω.width) :
    ∑ k ∈ Finset.Icc θ (ω.width : ℤ), Yw ω.E k - ∑ k ∈ Finset.Icc θ (ω.width : ℤ), Xw ω.E k ≤ 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hHv, -, -⟩ := mixed_heights hl
  rw [← Finset.sum_sub_distrib]
  have := hwd_sub ω.E (k₁ := θ - 1) (k₂ := ω.width) (by omega) (by omega)
  rw [hHv, show θ - 1 + 1 = θ by ring] at this
  have := hwd_pos hE (k := θ - 1) (by omega) (by omega)
  linarith

/-- The word difference on `[θ, r - 1]` is at most `0` for `v < θ ≤ r`. -/
theorem sum_private_window_d (θ : ℤ) (hθ0 : (ω.width : ℤ) < θ) (hθv : θ ≤ ω.period) :
    ∑ k ∈ Finset.Icc θ (ω.period - 1), Yw ω.E k - ∑ k ∈ Finset.Icc θ (ω.period - 1), Xw ω.E k ≤ 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨-, hHr, -⟩ := mixed_heights hl
  rw [← Finset.sum_sub_distrib]
  have := hwd_sub ω.E (k₁ := θ - 1) (k₂ := ω.period - 1) (by omega) (by omega)
  rw [hHr, show θ - 1 + 1 = θ by ring] at this
  have := hwd_pos hE (k := θ - 1) (by omega) (by omega)
  linarith

theorem count_ordBp_d (θ : ℤ) (hθ : 1 ≤ θ) :
    (((ordBp ω).filter (θ ≤ ·)).card : ℤ) = ∑ k ∈ Finset.Icc θ (ω.width : ℤ), Xw ω.E k := by
  have hE := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  rw [← card_filter_word _ _ _ fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Xw_bit hE (by omega) (by omega)]
  congr 2
  ext k; simp only [ordBp, Finset.mem_filter, Finset.mem_Icc]; omega

theorem count_ordBm_d (θ : ℤ) (hθ : (ω.width : ℤ) < θ) :
    (((ordBm ω).filter (θ ≤ ·)).card : ℤ) = ∑ k ∈ Finset.Icc θ (ω.period - 1), Xw ω.E k := by
  have hE := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  rw [← card_filter_word _ _ _ fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Xw_bit hE (by omega) (by omega)]
  congr 2
  ext k; simp only [ordBm, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]; omega

theorem count_ordCm_d (θ : ℤ) (hθ : (ω.width : ℤ) < θ) :
    (((ordCm ω).filter (θ ≤ ·)).card : ℤ) = ∑ k ∈ Finset.Icc θ (ω.period - 1), Yw ω.E k := by
  have hE := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  rw [← card_filter_word _ _ _ fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Yw_bit hE (by omega) (by omega)]
  congr 2
  ext k; simp only [ordCm, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]; omega

/-- **The mark lists interlace.** -/
theorem count_mixCs_le (θ : ℤ) :
    ((mixCs ω s t).filter (θ ≤ ·)).card ≤ ((ordBp ω).filter (θ ≤ ·)).card := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hY1, hY2, -, -⟩ := mixed_slots hl hc hph
  have hmem : ∀ x ∈ mixCs ω s t, 0 ≤ x ∧ x ≤ ω.width ∧ Yw ω.E x = 1 := fun x hx => by
    unfold mixCs at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨by omega, hsv, hY1⟩
    · obtain ⟨⟨h1, h2⟩, h3, -⟩ := mem_mixCp.mp hx
      exact ⟨h1, h2, h3⟩
  by_cases h0 : θ ≤ 0
  · rw [Finset.filter_true_of_mem fun x hx => by have := hmem x hx; omega,
      Finset.filter_true_of_mem fun x hx => by
        simp only [ordBp, Finset.mem_filter, Finset.mem_Icc] at hx; omega]
    exact (card_mixCs hl hc hph).le
  by_cases hv : (ω.width : ℤ) < θ
  · rw [Finset.filter_false_of_mem fun x hx => by have := hmem x hx; omega]
    exact Nat.zero_le _
  have h1 := count_ordBp_d hl hc hph θ (by omega)
  have h2 := sum_mark_window_d hl hc hph θ (by omega) (by omega)
  have h3 : (((mixCs ω s t).filter (θ ≤ ·)).card : ℤ) ≤ ∑ k ∈ Finset.Icc θ (ω.width : ℤ), Yw ω.E k := by
    rw [← card_filter_word _ _ _ fun k hk => by
      rw [Finset.mem_Icc] at hk; exact Yw_bit hE (by omega) (by omega)]
    exact_mod_cast Finset.card_le_card fun x hx => by
      obtain ⟨hxm, hxθ⟩ := Finset.mem_filter.mp hx
      obtain ⟨a, b, c⟩ := hmem x hxm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxθ, b⟩, c⟩
  omega

/-- **The private lists interlace.** -/
theorem count_ordCm_le_d (θ : ℤ) :
    ((ordCm ω).filter (θ ≤ ·)).card ≤ ((ordBm ω).filter (θ ≤ ·)).card := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  by_cases h0 : θ ≤ ω.width
  · rw [Finset.filter_true_of_mem fun x hx => by
      simp only [ordCm, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢; omega,
      Finset.filter_true_of_mem fun x hx => by
      simp only [ordBm, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢; omega]
    exact (card_ordBm_eq_ordCm hl hc hph).ge
  by_cases hv : ω.period - 1 < θ
  · rw [Finset.filter_false_of_mem fun x hx => by
      simp only [ordCm, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢; omega]
    exact Nat.zero_le _
  have h1 := count_ordCm_d hl hc hph θ (by omega)
  have h2 := count_ordBm_d hl hc hph θ (by omega)
  have h3 := sum_private_window_d hl hc hph θ (by omega) (by omega)
  omega

/-- **`Â ≠ 0`**: the mark block of the baseline over the coherent letters. -/
theorem det_Ahat_ne_zero :
    (jtG cohH (decEnum (ordBp ω) rfl)
      (decEnum (mixCs ω s t) (card_mixCs hl hc hph))).det ≠ 0 :=
  det_jtG_cohH_ne_zero (decEnum_strictAnti _ _) (decEnum_strictAnti _ _)
    (decEnum_le_of_count rfl (card_mixCs hl hc hph) (count_mixCs_le hl hc hph))

/-- **`C_priv ≠ 0`**: the private block of the baseline over the coherent letters. -/
theorem det_Cpriv_ne_zero :
    (jtG cohH (decEnum (ordBm ω) rfl)
      (decEnum (ordCm ω) (card_ordBm_eq_ordCm hl hc hph).symm)).det ≠ 0 :=
  det_jtG_cohH_ne_zero (decEnum_strictAnti _ _) (decEnum_strictAnti _ _)
    (decEnum_le_of_count rfl (card_ordBm_eq_ordCm hl hc hph).symm (count_ordCm_le_d hl hc hph))

omit hl hc hph in
theorem ordBp_bounds : ∀ x ∈ ordBp ω, 0 ≤ x ∧ x ≤ ω.width := fun x hx => by
  simp only [ordBp, Finset.mem_filter, Finset.mem_Icc] at hx; omega

omit hl hc hph in
theorem ordBm_bounds : ∀ x ∈ ordBm ω, (ω.width : ℤ) < x ∧ x < ω.period := fun x hx => by
  simp only [ordBm, Finset.mem_filter, Finset.mem_Ioo] at hx; omega

omit hl hc hph in
theorem ordCm_bounds : ∀ x ∈ ordCm ω, (ω.width : ℤ) < x ∧ x < ω.period := fun x hx => by
  simp only [ordCm, Finset.mem_filter, Finset.mem_Ioo] at hx; omega

theorem mixCs_bounds : ∀ x ∈ mixCs ω s t, 0 ≤ x ∧ x ≤ ω.width := fun x hx => by
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  unfold mixCs at hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨by omega, hsv⟩
  · exact (mem_mixCp.mp hx).1

theorem mixRows_card : (mixRows ω).card =
    (ordBp ω).card + (((ordBm ω).card + (ordBp ω).card) + ((ordBm ω).card + (ordBp ω).card)) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  exact card_baseline_set ω.period ω.width (ordBp ω) (ordBm ω) rfl rfl (by omega) (by omega)
    (ordBp_bounds (ω := ω)) (ordBm_bounds (ω := ω))

theorem mixCols_card : (mixCols ω s t).card =
    (ordBp ω).card + (((ordBm ω).card + (ordBp ω).card) + ((ordBm ω).card + (ordBp ω).card)) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have := card_baseline_set ω.period ω.width (mixCs ω s t) (ordCm ω) (card_mixCs hl hc hph)
    (card_ordBm_eq_ordCm hl hc hph).symm (by omega) (by omega)
    (mixCs_bounds hl hc hph) (ordCm_bounds (ω := ω))
  exact this

/-- **The baseline determinant `Â³ C_priv²` is nonzero** over the coherent letters. -/
theorem det_baseline_ne_zero :
    (jtG cohH (decEnum (mixRows ω) (mixRows_card hl hc hph))
      (decEnum (mixCols ω s t) (mixCols_card hl hc hph))).det ≠ 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have e := det_baseline cohH cohH_neg ω.period ω.width (ordBp ω) (mixCs ω s t) (ordBm ω) (ordCm ω)
    rfl (card_mixCs hl hc hph) rfl (card_ordBm_eq_ordCm hl hc hph).symm (by omega) (by omega)
    (ordBp_bounds (ω := ω)) (mixCs_bounds hl hc hph) (ordBm_bounds (ω := ω)) (ordCm_bounds (ω := ω))
    (mixRows_card hl hc hph) (mixCols_card hl hc hph)
  have hne : (jtG cohH (decEnum (ordBp ω) rfl) (decEnum (mixCs ω s t) (card_mixCs hl hc hph))).det ^ 3 *
      (jtG cohH (decEnum (ordBm ω) rfl)
        (decEnum (ordCm ω) (card_ordBm_eq_ordCm hl hc hph).symm)).det ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (det_Ahat_ne_zero hl hc hph)) (pow_ne_zero _ (det_Cpriv_ne_zero hl hc hph))
  exact fun h0 => hne (by rw [← e]; exact h0)

end Counts

end SkewRibbonRecognition
