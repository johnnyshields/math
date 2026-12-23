-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryClockPoint.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryClockPoint.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryClockPoint.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryClock
import SkewRibbonRecognition.Cofaces.OrdinaryPrivateRow
import SkewRibbonRecognition.Cofaces.LambdaPointOrdSpec
import SkewRibbonRecognition.Cofaces.CohMixedPointMarkOnlyProof
import SkewRibbonRecognition.Cofaces.MixedValueRow

/-!
# The coherent mark-only ordinary point with its clock

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:source-chart`: at an
ordinary landing the structured point of `lambda_point_ord_spec` over the coherent letters, with
the coordinates beyond the waves zeroed, is an `OrdClockPoint`: its alphabet is the coherent
letters on `[0, N_J]`, every coordinate other than the outside coordinates and `R_1` lies in
`ℚ(h_0, …, h_v)` (`low_block_mem`, `fixedA_low_count`), and `R_1 = c₀ h_N + ρ`
(`ordinary_R1_clock`).

* `ordClockPoint`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

/-- The convolution of a function supported on a finite set of nonnegative integers with the
coherent letters, indexed by the antidiagonal. -/
theorem conv_antidiagonal (g : ℤ → CohField) (S : Finset ℤ) (hS : ∀ y ∈ S, 0 ≤ y)
    (hg0 : ∀ y, y ∉ S → g y = 0) (N : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, g (p.1 : ℤ) * cohH (p.2 : ℤ) =
      ∑ y ∈ S, g y * cohH ((N : ℤ) - y) := by
  classical
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  set T : Finset ℤ := (Finset.range (N + 1)).image (fun i : ℕ => (i : ℤ)) ∪ S with hT
  have hL : ∑ i ∈ Finset.range (N + 1), g (i : ℤ) * cohH ((N - i : ℕ) : ℤ) =
      ∑ y ∈ (Finset.range (N + 1)).image (fun i : ℕ => (i : ℤ)), g y * cohH ((N : ℤ) - y) := by
    rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    simp only [Nat.cast_sub (by omega : i ≤ N)]
  rw [hL]
  have h1 : ∑ y ∈ (Finset.range (N + 1)).image (fun i : ℕ => (i : ℤ)), g y * cohH ((N : ℤ) - y) =
      ∑ y ∈ T, g y * cohH ((N : ℤ) - y) := by
    refine Finset.sum_subset Finset.subset_union_left fun y hy hyn => ?_
    have hyS : y ∈ S := by
      rcases Finset.mem_union.mp hy with h | h
      · exact absurd h hyn
      · exact h
    have : (N : ℤ) < y := by
      by_contra hle
      push Not at hle
      exact hyn (Finset.mem_image.mpr ⟨y.toNat, Finset.mem_range.mpr (by have := hS y hyS; omega),
        by have := hS y hyS; omega⟩)
    rw [cohH_neg _ (by omega), mul_zero]
  have h2 : ∑ y ∈ S, g y * cohH ((N : ℤ) - y) = ∑ y ∈ T, g y * cohH ((N : ℤ) - y) := by
    refine Finset.sum_subset Finset.subset_union_right fun y hy hyn => ?_
    rw [hg0 y hyn, zero_mul]
  rw [h1, h2]

section Landing

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

set_option maxHeartbeats 1600000 in
/-- **The coherent mark-only ordinary point with its clock, with its denominator solution.** -/
def OrdClockPointG (L : LandingData) (s t : ℤ) : Prop :=
  ∃ c : LandingCoords L → CohField,
    ((chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧
    (∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
      PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries CohField) *
        (chartBaseG L c s.toNat t.toNat : PowerSeries CohField)⁻¹) = cohH n) ∧
    (∀ j : LandingCoords L, j ∉ outsideCoordSet L → j ≠ .inr (.inr (.inr 1)) →
      c j ∈ letterField (L.μ.width + 1)) ∧
    ∃ c0 ρ : CohField, c0 ∈ letterField (span L.μ.E) ∧ ρ ∈ letterField (span L.μ.E) ∧
      c0 ≠ 0 ∧ c (.inr (.inr (.inr 1))) = c0 * cohLetters (span L.μ.E) + ρ) ∧
    ∃ g : ℤ → CohField, (∀ y, y ∉ fixedColsA L.μ t → g y = 0) ∧
      (∀ x ∈ fixedRowsA L.μ s, cohH (x - t) + ∑ y ∈ fixedColsA L.μ t, g y * cohH (x - y) = 0) ∧
      c (.inr (.inr (.inr 1))) =
        ∑ y ∈ fixedColsA L.μ t, g y * cohH (L.μ.period + s - y) + cohH (L.μ.period + s - t)

set_option maxHeartbeats 1600000 in
/-- **The coherent mark-only ordinary point with its clock.** -/
theorem ordClockPointG : OrdClockPointG L s t := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp', -⟩ := ordWords hl hW hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have ht := ordinary_t_mem hl hW hc hph
  obtain ⟨g, c, hg0, hrow, hG0, hal, hlowG, hlowP, hR, hR1⟩ :=
    lambda_point_ord_spec cohH cohH_neg
      (fun {_ _ _} hξ hζ hle => coh_jtK_det_ne_zero hξ hζ hle) hc hW hph
  -- the base alphabet
  have hPe : ∀ e : ℕ, (e : ℤ) ≤ span L.μ.E →
      (chartBaseP L c s.toNat).coeff e = (chartP L c s.toNat).coeff e := fun e he => by
    rw [chartP_eq_base_add, Polynomial.coeff_add, coeff_chartWavesP_le c hspan he (by omega),
      add_zero]
  have hGe : ∀ e : ℕ, (e : ℤ) ≤ span L.μ.E →
      (chartBaseG L c s.toNat t.toNat).coeff e = (chartG L c s.toNat t.toNat).coeff e :=
    fun e he => by
    rw [chartG_eq_base_add, Polynomial.coeff_add, coeff_chartWavesG_le c hspan he (by omega),
      add_zero]
  obtain ⟨c', h1, h2, h3, h4, h5⟩ := exists_trim_point L c
  obtain ⟨eP, eG⟩ := chartBase_trim L c c' h1 h3 h4 h5 s.toNat t.toNat
  -- the low unknowns lie in the letter field
  have hS : ∀ m : ℤ, m ≤ (L.μ.width : ℤ) → cohH m ∈ letterField (L.μ.width + 1) := fun m hm =>
    cohH_mem_letterField (by omega)
  have hcardAB : (fixedColsA L.μ t).card = (fixedRowsA L.μ s).card :=
    (fixed_countsA hl hW hc hph ht).1
  have hgS : ∀ y : ℤ, y ≤ L.μ.width → g y ∈ letterField (L.μ.width + 1) := fun y hy => by
    by_cases hmem : y ∈ fixedColsA L.μ t
    · exact low_block_mem_gen cohH cohH_neg _ (L.μ.width : ℤ) hS (fixedRowsA L.μ s)
        (fixedColsA L.μ t) hcardAB (fixedColsA_nonneg hl hW hc hph)
        (fixedA_low_count hl hW hc hph ht (by omega))
        (fun hcard' => ordinary_E_ne_zero hl hW hc hph hcard') g hrow ht0 (by omega) y hmem hy
    · rw [hg0 y hmem]; exact Subfield.zero_mem _
  -- the clock
  obtain ⟨c0, ρ, hc0, hρ, hc0ne, hclock⟩ := ordinary_R1_clock hl hW hc hph g hg0 hrow
  have hR1eq : c (.inr (.inr (.inr 1))) =
      ∑ y ∈ fixedColsA L.μ t, g y * cohH (L.μ.period + s - y) + cohH (L.μ.period + s - t) := by
    have hNc : ((s.toNat + L.μ.period.toNat : ℕ) : ℤ) = L.μ.period + s := by
      push_cast; rw [hrz, hsz]; ring
    have hA : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (s.toNat + L.μ.period.toNat),
        (if p.1 = t.toNat then (1 : CohField) else 0) * cohH (p.2 : ℤ) =
        cohH (L.μ.period + s - t) := by
      rw [Finset.sum_eq_single (t.toNat, s.toNat + L.μ.period.toNat - t.toNat)]
      · simp only [if_true, one_mul]
        congr 1
        have : t.toNat ≤ s.toNat + L.μ.period.toNat := by omega
        push_cast [this]
        rw [hrz, hsz, htz]; ring
      · intro p hp hne
        have hp1 : p.1 ≠ t.toNat := fun h => hne (by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          ext
          · exact h
          · simp only; omega)
        simp [hp1]
      · intro hn
        exfalso
        apply hn
        refine Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_
        simp only; omega
    have hB := conv_antidiagonal g (fixedColsA L.μ t) (fixedColsA_nonneg hl hW hc hph) hg0
      (s.toNat + L.μ.period.toNat)
    rw [hNc] at hB
    rw [hR1]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hA, hB]; ring
  refine ⟨c', ⟨?_, ?_, ?_, c0, ρ, hc0, hρ, hc0ne, ?_⟩, g, hg0, hrow, ?_⟩
  · rw [eG, hGe 0 (by omega)]; exact hG0
  · intro n hn
    rw [eP, eG, coeff_mul_inv_congr (m := n + 1) (P₂ := (chartP L c s.toNat : PowerSeries CohField))
      (G₂ := (chartG L c s.toNat t.toNat : PowerSeries CohField))
      (fun e he => by
        rw [Polynomial.coeff_coe, Polynomial.coeff_coe]; exact hPe e (by omega))
      (fun e he => by
        rw [Polynomial.coeff_coe, Polynomial.coeff_coe]; exact hGe e (by omega)) n (by omega)]
    exact hal n (by omega)
  · intro j hj hjR
    rcases j with x | a | ((k | k) | m)
    · exfalso
      refine hj ?_
      rcases x with p | g'
      · exact ⟨Sum.inl p, rfl⟩
      · exact ⟨Sum.inr g', rfl⟩
    · rw [h2]; exact Subfield.zero_mem _
    · rw [h3]
      split_ifs with hk
      · rw [hlowP]
        refine Subfield.sum_mem _ fun p hp => Subfield.mul_mem _ (Subfield.add_mem _ ?_ ?_) ?_
        · split_ifs
          exacts [Subfield.one_mem _, Subfield.zero_mem _]
        · have := (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
          exact hgS _ (by push_cast; omega)
        · have := (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
          exact hS _ (by push_cast; omega)
      · exact Subfield.zero_mem _
    · rw [h4]
      split_ifs with hk
      · rw [hlowG]
        exact hgS _ (by push_cast; omega)
      · exact Subfield.zero_mem _
    · rw [h5, hR m (fun hm => hjR (by rw [hm]))]
      exact Subfield.zero_mem _
  · rw [h5, hR1eq, hclock]
    have e : cohLetters (span L.μ.E) = cohH (span L.μ.E) := (letterOf_natCast cohLetters _).symm
    rw [e]
  · rw [h5, hR1eq]

/-- **The coherent mark-only ordinary point with its clock.** -/
theorem ordClockPoint : OrdClockPoint L s t := by
  obtain ⟨c, h1, -⟩ := ordClockPointG hc hW hph
  exact ⟨c, h1⟩

end Landing

end SkewRibbonRecognition
