-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CohMixedPointMarkOnlyProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CohMixedPointMarkOnlyProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CohMixedPointMarkOnlyProof.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.NeutralInterfaces
import SkewRibbonRecognition.Cofaces.LandingPointSpec
import SkewRibbonRecognition.Cofaces.FixedLowMem

/-!
# The coherent mixed point can be taken mark-only away from the outside and `R_1`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): in the structured point of
`lambda_point_gen_spec` the low denominator coordinates solve the low block of the fixed-word
system (`fixed_low_mem`), so they and the low numerator coordinates, which are convolutions of
them with the letters `h_0, …, h_v`, lie in `ℚ(h_0, …, h_v)`.  The coordinates not read by the
wave-free chart are set to zero, and the returned coordinates `R_m`, `m ≠ 1`, are zero.

* `cohMixedPointMarkOnly`: `CohMixedPointMarkOnly`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

/-- Zero the coordinates the wave-free chart does not read: the waves, and the low coordinates
above `v`. -/
theorem exists_trim_point (L : LandingData) (c : LandingCoords L → CohField) :
    ∃ c' : LandingCoords L → CohField,
      (∀ x, c' (.inl x) = c (.inl x)) ∧ (∀ a, c' (.inr (.inl a)) = 0) ∧
      (∀ k : ℕ, c' (.inr (.inr (.inl (.inl k)))) =
        if k < L.μ.width + 1 then c (.inr (.inr (.inl (.inl k)))) else 0) ∧
      (∀ k : ℕ, c' (.inr (.inr (.inl (.inr k)))) =
        if k < L.μ.width + 1 then c (.inr (.inr (.inl (.inr k)))) else 0) ∧
      (∀ m : ℕ, c' (.inr (.inr (.inr m))) = c (.inr (.inr (.inr m)))) := by
  classical
  refine ⟨fun j => match j with
    | .inl x => c (.inl x)
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (.inl k))) => if k < L.μ.width + 1 then c (.inr (.inr (.inl (.inl k)))) else 0
    | .inr (.inr (.inl (.inr k))) => if k < L.μ.width + 1 then c (.inr (.inr (.inl (.inr k)))) else 0
    | .inr (.inr (.inr m)) => c (.inr (.inr (.inr m))), ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

theorem chartBase_trim (L : LandingData) (c c' : LandingCoords L → CohField)
    (h1 : ∀ x, c' (.inl x) = c (.inl x))
    (h3 : ∀ k : ℕ, c' (.inr (.inr (.inl (.inl k)))) =
        if k < L.μ.width + 1 then c (.inr (.inr (.inl (.inl k)))) else 0)
    (h4 : ∀ k : ℕ, c' (.inr (.inr (.inl (.inr k)))) =
        if k < L.μ.width + 1 then c (.inr (.inr (.inl (.inr k)))) else 0)
    (h5 : ∀ m : ℕ, c' (.inr (.inr (.inr m))) = c (.inr (.inr (.inr m)))) (s t : ℕ) :
    chartBaseP L c' s = chartBaseP L c s ∧ chartBaseG L c' s t = chartBaseG L c s t := by
  classical
  have hP : ∀ k ∈ lowPPositions L, c' (.inr (.inr (.inl (.inl k)))) =
      c (.inr (.inr (.inl (.inl k)))) := fun k hk => by
    rw [h3, if_pos]; simpa [lowPPositions] using (Finset.mem_filter.mp hk).1
  have hG : ∀ k ∈ lowGPositions L t, c' (.inr (.inr (.inl (.inr k)))) =
      c (.inr (.inr (.inl (.inr k)))) := fun k hk => by
    rw [h4, if_pos]; simpa [lowGPositions] using (Finset.mem_filter.mp hk).1
  constructor
  · unfold chartBaseP
    rw [Finset.sum_congr rfl fun k hk => by rw [hP k hk]]
    simp only [landingPC, h1, h5]
  · unfold chartBaseG
    rw [Finset.sum_congr rfl fun k hk => by rw [hG k hk]]
    simp only [landingGC, h1, h5]

/-- **The mark-only half of the column equation.** -/
theorem cohMixedPointMarkOnly : CohMixedPointMarkOnly := by
  classical
  intro L hc s t hph
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hdetW : ∀ {n' : ℤ}, n' ∈ betaY L.μ.E → n' ≤ L.μ.width →
      ∀ hcard' : (fixedCols L.μ s n').card = (fixedRows L.μ).card,
        (jtK cohH (decEnum (fixedRows L.μ) rfl) (decEnum (fixedCols L.μ s n') hcard')).det ≠ 0 :=
    fun {n'} hn _ hcard' => by
      obtain ⟨-, hcount⟩ := fixed_counts hl hc hph hn
      exact coh_jtK_det_ne_zero (decEnum_strictAnti _ _) (decEnum_strictAnti _ _)
        (decEnum_le_of_count rfl hcard' hcount)
  obtain ⟨g, c, hg0, hrow, hc0, hal, hlowG, hlowP, hR⟩ :=
    lambda_point_gen_spec cohH cohH_neg hc hph hdetW
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hPe : ∀ e : ℕ, (e : ℤ) ≤ span L.μ.E →
      (chartBaseP L c s.toNat).coeff e = (chartP L c s.toNat).coeff e := fun e he => by
    rw [chartP_eq_base_add, Polynomial.coeff_add, coeff_chartWavesP_le c hsp he (by omega),
      add_zero]
  have hGe : ∀ e : ℕ, (e : ℤ) ≤ span L.μ.E →
      (chartBaseG L c s.toNat t.toNat).coeff e = (chartG L c s.toNat t.toNat).coeff e :=
    fun e he => by
    rw [chartG_eq_base_add, Polynomial.coeff_add, coeff_chartWavesG_le c hsp he (by omega),
      add_zero]
  obtain ⟨c', h1, h2, h3, h4, h5⟩ := exists_trim_point L c
  obtain ⟨eP, eG⟩ := chartBase_trim L c c' h1 h3 h4 h5 s.toNat t.toNat
  -- the low unknowns lie in the letter field
  have hS : ∀ m : ℤ, m ≤ (L.μ.width : ℤ) → cohH m ∈ letterField (L.μ.width + 1) := fun m hm =>
    cohH_mem_letterField (by omega)
  have htY : t ∈ betaY L.μ.E := by
    have hY := mem_betaY_iff_Yw hl.1.1
    obtain ⟨-, hYt, -, -⟩ := mixed_slots hl hc hph
    exact (hY t).mpr ⟨ht0, by omega, hYt⟩
  have hgS : ∀ y : ℤ, y ≤ L.μ.width → g y ∈ letterField (L.μ.width + 1) := fun y hy => by
    by_cases hmem : y ∈ fixedCols L.μ s t
    · obtain ⟨hcard, -⟩ := fixed_counts hl hc hph htY
      exact fixed_low_mem hl hc hph cohH cohH_neg _ hS htY ht0 (by omega)
        (fun hcard' => hdetW htY (by omega) hcard') g hrow y hmem hy
    · rw [hg0 y hmem]; exact Subfield.zero_mem _
  refine ⟨c', ?_, ?_, ?_⟩
  · rw [eG, hGe 0 (by omega)]; exact hc0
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
      rcases x with p | g
      · exact ⟨Sum.inl p, rfl⟩
      · exact ⟨Sum.inr g, rfl⟩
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

end SkewRibbonRecognition
