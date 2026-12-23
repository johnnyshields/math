-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedExist.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedExist.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedExist.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedBase
import SkewRibbonRecognition.Cofaces.ToepMixedPartition

/-!
# The baseline solution of the mixed dense chart, with nonzero value at the column `0`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: over the coherent
letters, the baseline system with rows `mixRows μ` and columns `mixCols μ s t` has a solution `g`
supported on the columns, and for `t ≠ 0` its value at the column `0` is nonzero, by the
nonvanishing of the baseline determinant with the bottom mark columns `C_0` replaced by
`Y_J ∩ [1, v]`.

* `mixCs'`, `card_mixCs'`, `count_mixCs'_le`: the replaced mark columns interlace the mark rows.
* `mixed_fixed_solution`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

/-- The replaced bottom mark columns `Y_J ∩ [1, v]`. -/
noncomputable def mixCs' (ω : MarkedInner) : Finset ℤ :=
  (Finset.Icc 1 (ω.width : ℤ)).filter fun x => Yw ω.E x = 1

theorem mem_mixCs' {ω : MarkedInner} {x : ℤ} :
    x ∈ mixCs' ω ↔ (1 ≤ x ∧ x ≤ ω.width) ∧ Yw ω.E x = 1 := by
  unfold mixCs'; rw [Finset.mem_filter, Finset.mem_Icc]

section Counts

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem card_mixCs' : (mixCs' ω).card = (ordBp ω).card := by
  have hE := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hHv, -, -⟩ := mixed_heights hl
  have h1 := count_ordBp_d hl hc hph 1 le_rfl
  rw [Finset.filter_true_of_mem fun x hx => by
    simp only [ordBp, Finset.mem_filter, Finset.mem_Icc] at hx; omega] at h1
  have h2 : (((mixCs' ω).card : ℕ) : ℤ) = ∑ k ∈ Finset.Icc 1 (ω.width : ℤ), Yw ω.E k := by
    rw [← card_filter_word _ _ _ fun k hk => by
      rw [Finset.mem_Icc] at hk; exact Yw_bit hE (by omega) (by omega)]
    rfl
  have h3 := hwd_sub ω.E (k₁ := 0) (k₂ := ω.width) le_rfl (by omega)
  rw [hHv, hwd_zero] at h3
  have e : Finset.Icc ((0 : ℤ) + 1) (ω.width : ℤ) = Finset.Icc 1 (ω.width : ℤ) := by
    rw [zero_add]
  rw [e, Finset.sum_sub_distrib] at h3
  omega

theorem count_mixCs'_le (θ : ℤ) :
    ((mixCs' ω).filter (θ ≤ ·)).card ≤ ((ordBp ω).filter (θ ≤ ·)).card := by
  have hE := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  by_cases h0 : θ ≤ 1
  · rw [Finset.filter_true_of_mem fun x hx => by have := (mem_mixCs'.mp hx).1; omega,
      Finset.filter_true_of_mem fun x hx => by
        simp only [ordBp, Finset.mem_filter, Finset.mem_Icc] at hx; omega]
    exact (card_mixCs' hl hc hph).le
  by_cases hv : (ω.width : ℤ) < θ
  · rw [Finset.filter_false_of_mem fun x hx => by have := (mem_mixCs'.mp hx).1; omega]
    exact Nat.zero_le _
  have h1 := count_ordBp_d hl hc hph θ (by omega)
  have h2 := sum_mark_window_d hl hc hph θ (by omega) (by omega)
  have h3 : (((mixCs' ω).filter (θ ≤ ·)).card : ℤ) = ∑ k ∈ Finset.Icc θ (ω.width : ℤ), Yw ω.E k := by
    rw [← card_filter_word _ _ _ fun k hk => by
      rw [Finset.mem_Icc] at hk; exact Yw_bit hE (by omega) (by omega)]
    congr 2
    ext k
    simp only [Finset.mem_filter, mem_mixCs', Finset.mem_Icc]
    omega
  omega

theorem det_mixCs'_ne_zero :
    (jtG cohH (decEnum (ordBp ω) rfl) (decEnum (mixCs' ω) (card_mixCs' hl hc hph))).det ≠ 0 :=
  det_jtG_cohH_ne_zero (decEnum_strictAnti _ _) (decEnum_strictAnti _ _)
    (decEnum_le_of_count rfl (card_mixCs' hl hc hph) (count_mixCs'_le hl hc hph))

end Counts

section Main

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

set_option maxHeartbeats 2000000 in
theorem mixed_fixed_solution :
    ∃ g : ℤ → CohField, (∀ y, y ∉ mixCols ω s t → g y = 0) ∧
      (∀ x ∈ mixRows ω, cohH (x - t) + ∑ y ∈ mixCols ω s t, g y * cohH (x - y) = 0) ∧
      (t ≠ 0 → g 0 ≠ 0) := by
  classical
  have hcard : (mixCols ω s t).card = (mixRows ω).card := by
    rw [mixCols_card hl hc hph, mixRows_card hl hc hph]
  have hdn : (jtK cohH (decEnum (mixRows ω) rfl) (decEnum (mixCols ω s t) hcard)).det ≠ 0 :=
    det_baseline_ne_zero' hl hc hph (m := (mixRows ω).card) rfl hcard
  by_cases ht : t = 0
  · obtain ⟨g, hg0, hrow⟩ := fixed_solution_exist cohH (mixRows ω) (mixCols ω s t) t hcard hdn
    exact ⟨g, hg0, hrow, fun h => absurd ht h⟩
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hY1, hY2, hY3, hY4⟩ := mixed_slots hl hc hph
  have htm := t_notMem_mixCols hl hc hph
  have h0m : (0 : ℤ) ∈ mixCols ω s t := by
    rw [mem_mixCols hl hc hph]
    right; right; right; right
    exact mem_mixCp.mpr ⟨⟨le_rfl, by omega⟩, Yw_zero _, by omega, fun h => ht h.symm⟩
  set C0 : Finset ℤ := insert t ((mixCols ω s t).erase 0) with hC0
  have htn : t ∉ (mixCols ω s t).erase 0 := fun h => htm (Finset.mem_of_mem_erase h)
  have hcard0 : C0.card = (mixRows ω).card := by
    rw [hC0, Finset.card_insert_of_notMem htn, Finset.card_erase_of_mem h0m,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0m⟩), hcard]
  -- the union form of `C0`
  set U : Finset ℤ := (mixCs ω s t).image (2 * ω.period + ·) ∪
    (((ordCm ω ∪ mixCs ω s t).image (ω.period + ·)) ∪ (ordCm ω ∪ mixCs' ω)) with hU
  have hUC : U = C0 := by
    ext y
    simp only [hU, hC0, Finset.mem_union, mem_image_add, Finset.mem_insert, Finset.mem_erase,
      mixCols, mixCs, mem_mixCs', mem_mixCp, mem_ordCm]
    have a1 : y = s → Yw ω.E y = 1 := fun h => by rw [h]; exact hY1
    have a2 : y = t → Yw ω.E y = 1 := fun h => by rw [h]; exact hY2
    have b1 : y - ω.period = s → Yw ω.E (y - ω.period) = 1 := fun h => by rw [h]; exact hY1
    have b2 : y - ω.period = t → Yw ω.E (y - ω.period) = 1 := fun h => by rw [h]; exact hY2
    have c1 : y - 2 * ω.period = s → Yw ω.E (y - 2 * ω.period) = 1 := fun h => by rw [h]; exact hY1
    have c2 : y - 2 * ω.period = t → Yw ω.E (y - 2 * ω.period) = 1 := fun h => by rw [h]; exact hY2
    omega
  have hd0 : ∀ {m : ℕ} (hX : (mixRows ω).card = m) (hY : C0.card = m),
      (jtK cohH (decEnum (mixRows ω) hX) (decEnum C0 hY)).det ≠ 0 := by
    intro m hX hY
    obtain rfl : m = (ordBp ω).card + (((ordBm ω).card + (ordBp ω).card) +
        ((ordBm ω).card + (ordBp ω).card)) := hX.symm.trans (mixRows_card hl hc hph)
    have hcU : U.card = (ordBp ω).card + (((ordBm ω).card + (ordBp ω).card) +
        ((ordBm ω).card + (ordBp ω).card)) := hUC ▸ hY
    have e := det_baseline_bot cohH cohH_neg ω.period ω.width (ordBp ω) (mixCs ω s t) (mixCs' ω)
      (ordBm ω) (ordCm ω) rfl (card_mixCs hl hc hph) (card_mixCs' hl hc hph) rfl
      (card_ordBm_eq_ordCm hl hc hph).symm (by omega) (by omega)
      (ordBp_bounds (ω := ω)) (mixCs_bounds hl hc hph)
      (fun x hx => by have := (mem_mixCs'.mp hx).1; omega)
      (ordBm_bounds (ω := ω)) (ordCm_bounds (ω := ω))
      (mixRows_card hl hc hph) hcU
    have hne : (jtG cohH (decEnum (ordBp ω) rfl) (decEnum (mixCs ω s t) (card_mixCs hl hc hph))).det ^ 2 *
        (jtG cohH (decEnum (ordBp ω) rfl) (decEnum (mixCs' ω) (card_mixCs' hl hc hph))).det *
        (jtG cohH (decEnum (ordBm ω) rfl)
          (decEnum (ordCm ω) (card_ordBm_eq_ordCm hl hc hph).symm)).det ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (det_Ahat_ne_zero hl hc hph))
        (det_mixCs'_ne_zero hl hc hph)) (pow_ne_zero _ (det_Cpriv_ne_zero hl hc hph))
    have e' : (jtG cohH (decEnum (mixRows ω) (mixRows_card hl hc hph)) (decEnum C0 hY)).det =
        (jtG cohH (decEnum (mixRows ω) (mixRows_card hl hc hph)) (decEnum U hcU)).det := by
      rw [decEnum_congr hY hcU hUC.symm]
    intro h0
    apply hne
    rw [← e]
    exact e'.symm.trans h0 |>.symm ▸ rfl
  have hcolsE : C0.erase t = (mixCols ω s t).erase 0 := by
    rw [hC0, Finset.erase_insert htn]
  obtain ⟨g, hg0, hrow, hgz⟩ := fixed_solution_det cohH (mixRows ω) (mixCols ω s t) C0 ht hcard
    hcard0 hdn (hd0 rfl hcard0) (Finset.mem_insert_self _ _) hcolsE htm
  exact ⟨g, hg0, hrow, fun _ => hgz⟩

end Main

end SkewRibbonRecognition
