-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedGen.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedGen.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedGen.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedExist

/-!
# The baseline solution of the mixed dense chart over arbitrary letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: `mixed_fixed_solution`
for any field `K` of letters `hk` whose interlaced Jacobi-Trudi determinants do not vanish, so
that it applies over `Frac Λ` as well as over the coherent field.

* `mixed_fixed_solution_gen`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section Gen

variable {K : Type*} [Field K] (hk : ℤ → K)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hdetK hl hc hph

theorem detA_gen :
    (jtG hk (decEnum (ordBp ω) rfl) (decEnum (mixCs ω s t) (card_mixCs hl hc hph))).det ≠ 0 :=
  hdetK (decEnum_strictAnti _ _) (decEnum_strictAnti _ _)
    (decEnum_le_of_count rfl (card_mixCs hl hc hph) (count_mixCs_le hl hc hph))

theorem detA'_gen :
    (jtG hk (decEnum (ordBp ω) rfl) (decEnum (mixCs' ω) (card_mixCs' hl hc hph))).det ≠ 0 :=
  hdetK (decEnum_strictAnti _ _) (decEnum_strictAnti _ _)
    (decEnum_le_of_count rfl (card_mixCs' hl hc hph) (count_mixCs'_le hl hc hph))

theorem detC_gen :
    (jtG hk (decEnum (ordBm ω) rfl)
      (decEnum (ordCm ω) (card_ordBm_eq_ordCm hl hc hph).symm)).det ≠ 0 :=
  hdetK (decEnum_strictAnti _ _) (decEnum_strictAnti _ _)
    (decEnum_le_of_count rfl (card_ordBm_eq_ordCm hl hc hph).symm (count_ordCm_le_d hl hc hph))

end Gen

section Main

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hneg hdetK hl hc hph

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
theorem mixed_fixed_solution_gen :
    ∃ g : ℤ → K, (∀ y, y ∉ mixCols ω s t → g y = 0) ∧
      (∀ x ∈ mixRows ω, hk (x - t) + ∑ y ∈ mixCols ω s t, g y * hk (x - y) = 0) ∧
      (t ≠ 0 → g 0 ≠ 0) := by
  classical
  have hcard : (mixCols ω s t).card = (mixRows ω).card := by
    rw [mixCols_card hl hc hph, mixRows_card hl hc hph]
  have hdn : (jtK hk (decEnum (mixRows ω) rfl) (decEnum (mixCols ω s t) hcard)).det ≠ 0 := by
    have key : ∀ {m : ℕ} (hX : (mixRows ω).card = m) (hY : (mixCols ω s t).card = m),
        (jtK hk (decEnum (mixRows ω) hX) (decEnum (mixCols ω s t) hY)).det ≠ 0 := by
      intro m hX hY
      obtain rfl : m = (ordBp ω).card + (((ordBm ω).card + (ordBp ω).card) +
          ((ordBm ω).card + (ordBp ω).card)) := hX.symm.trans (mixRows_card hl hc hph)
      have e := det_baseline hk hneg ω.period ω.width (ordBp ω) (mixCs ω s t) (ordBm ω) (ordCm ω)
        rfl (card_mixCs hl hc hph) rfl (card_ordBm_eq_ordCm hl hc hph).symm
        (by obtain ⟨hr, hsp⟩ := period_span hl; omega)
        (by obtain ⟨hr, hsp⟩ := period_span hl; have := hl.2.2.1; unfold MarkedInner.IsNarrow at this; omega)
        (ordBp_bounds (ω := ω)) (mixCs_bounds hl hc hph) (ordBm_bounds (ω := ω))
        (ordCm_bounds (ω := ω)) (mixRows_card hl hc hph) hY
      have hne := mul_ne_zero (pow_ne_zero 3 (detA_gen hk hdetK hl hc hph))
        (pow_ne_zero 2 (detC_gen hk hdetK hl hc hph))
      exact fun h0 => hne (by rw [← e]; exact h0)
    exact key rfl hcard
  by_cases ht : t = 0
  · obtain ⟨g, hg0, hrow⟩ := fixed_solution_exist hk (mixRows ω) (mixCols ω s t) t hcard hdn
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
      (jtK hk (decEnum (mixRows ω) hX) (decEnum C0 hY)).det ≠ 0 := by
    intro m hX hY
    obtain rfl : m = (ordBp ω).card + (((ordBm ω).card + (ordBp ω).card) +
        ((ordBm ω).card + (ordBp ω).card)) := hX.symm.trans (mixRows_card hl hc hph)
    have hcU : U.card = (ordBp ω).card + (((ordBm ω).card + (ordBp ω).card) +
        ((ordBm ω).card + (ordBp ω).card)) := hUC ▸ hY
    have e := det_baseline_bot hk hneg ω.period ω.width (ordBp ω) (mixCs ω s t) (mixCs' ω)
      (ordBm ω) (ordCm ω) rfl (card_mixCs hl hc hph) (card_mixCs' hl hc hph) rfl
      (card_ordBm_eq_ordCm hl hc hph).symm (by omega) (by omega)
      (ordBp_bounds (ω := ω)) (mixCs_bounds hl hc hph)
      (fun x hx => by have := (mem_mixCs'.mp hx).1; omega)
      (ordBm_bounds (ω := ω)) (ordCm_bounds (ω := ω))
      (mixRows_card hl hc hph) hcU
    have hne : (jtG hk (decEnum (ordBp ω) rfl) (decEnum (mixCs ω s t) (card_mixCs hl hc hph))).det ^ 2 *
        (jtG hk (decEnum (ordBp ω) rfl) (decEnum (mixCs' ω) (card_mixCs' hl hc hph))).det *
        (jtG hk (decEnum (ordBm ω) rfl)
          (decEnum (ordCm ω) (card_ordBm_eq_ordCm hl hc hph).symm)).det ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (detA_gen hk hdetK hl hc hph))
        (detA'_gen hk hdetK hl hc hph)) (pow_ne_zero _ (detC_gen hk hdetK hl hc hph))
    have e' : (jtG hk (decEnum (mixRows ω) (mixRows_card hl hc hph)) (decEnum C0 hY)).det =
        (jtG hk (decEnum (mixRows ω) (mixRows_card hl hc hph)) (decEnum U hcU)).det := by
      rw [decEnum_congr hY hcU hUC.symm]
    intro h0
    apply hne
    rw [← e]
    exact e'.symm.trans h0 |>.symm ▸ rfl
  have hcolsE : C0.erase t = (mixCols ω s t).erase 0 := by
    rw [hC0, Finset.erase_insert htn]
  obtain ⟨g, hg0, hrow, hgz⟩ := fixed_solution_det hk (mixRows ω) (mixCols ω s t) C0 ht hcard
    hcard0 hdn (hd0 rfl hcard0) (Finset.mem_insert_self _ _) hcolsE htm
  exact ⟨g, hg0, hrow, fun _ => hgz⟩

end Main

end SkewRibbonRecognition
