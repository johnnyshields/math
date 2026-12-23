-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedHighBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedHighBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedHighBlock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedSetSystem
import SkewRibbonRecognition.Cofaces.MixedHighCounts
import SkewRibbonRecognition.Cofaces.LetterInvariance

/-!
# The returned coordinate is an affine function of the top letter

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): at a point of the wave-free mixed chart
whose alphabet is the coherent letters on `[0, N_J]`, the returned coordinate is the clock
`R_1 = c₀ h_N + ρ`, with `c₀ ≠ 0` and `ρ` in the field of the letters below `N = N_J`.

The rows of `J` in `[r, N_J]` form a square interlaced Jacobi-Trudi system in the columns
`(Y_J ∖ t) ∩ [r, N_J)` and `r + s`, whose entries involve only letters below `N_J` and whose
right-hand side carries `h_N` in the top row alone, with the coefficient `-G₀`.  Deleting the top
row and the returned column leaves an invertible system, so the top letter does reach `R_1`.

* `returned_clock`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

section Clock

variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
  (c : LandingCoords L → CohField)
  (hG0 : (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0)
  (hal : ∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
    PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries CohField) *
      (chartBaseG L c s.toNat t.toNat : PowerSeries CohField)⁻¹) = cohH n)
include hc hph hG0 hal

set_option maxHeartbeats 3200000 in
-- the proof assembles several finite-set identities in one context
/-- **The returned coordinate is the clock `c₀ h_N + ρ`.** -/
theorem returned_clock :
    ∃ c0 ρ : CohField, c0 ∈ letterField (span L.μ.E) ∧ ρ ∈ letterField (span L.μ.E) ∧
      c0 ≠ 0 ∧ c (.inr (.inr (.inr 1))) = c0 * cohLetters (span L.μ.E) + ρ := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨-, hYt, hYrs, -⟩ := mixed_slots hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hY : ∀ y, y ∈ betaY L.μ.E ↔ 0 ≤ y ∧ y < (span L.μ.E : ℤ) ∧ Yw L.μ.E y = 1 :=
    mem_betaY_iff_Yw hJ
  have hX : ∀ x, x ∈ betaX L.μ.E ↔ 1 ≤ x ∧ x ≤ (span L.μ.E : ℤ) ∧ Xw L.μ.E x = 1 :=
    mem_betaX_iff_Xw hJ
  have htY : t ∈ betaY L.μ.E := (hY t).2 ⟨ht0, by omega, hYt⟩
  have h0Y : (0 : ℤ) ∈ betaY L.μ.E := (hY 0).2 ⟨le_rfl, by omega, Yw_zero _⟩
  have hnY : L.μ.period + s ∉ betaY L.μ.E := fun h => by
    have := ((hY _).1 h).2.2; omega
  set n : ℕ := span L.μ.E with hn
  set N : ℤ := (n : ℤ) with hNdef
  set r : ℤ := L.μ.period with hrdef
  set R1 := c (.inr (.inr (.inr 1))) with hR1
  set g : ℤ → CohField := fun y => (chartBaseG L c s.toNat t.toNat).coeff y.toNat with hg
  set g' : ℤ → CohField := fun y => if y = t then 1 else g y with hg'
  set lowAll : Finset ℤ := (betaY L.μ.E).filter fun y => y < r with hlowAll
  have hNn : N = (span L.μ.E : ℤ) := rfl
  have hrn : r.toNat ≤ n := by omega
  -- the low coefficients lie in `letterField n`
  have hg'mem : ∀ y ∈ lowAll, g' y ∈ letterField n := by
    intro y hy
    by_cases hyt : y = t
    · simp only [hg', hyt, if_true]; exact (letterField n).one_mem
    · simp only [hg', if_neg hyt]
      have hyC : y ∈ mixLowCols L.μ t :=
        Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hyt, (Finset.mem_filter.1 hy).1⟩,
          (Finset.mem_filter.1 hy).2⟩
      exact letterField_mono hrn (low_block_mem hc hph c hG0 hal y hyC)
  have h0low : (0 : ℤ) ∈ lowAll := Finset.mem_filter.2 ⟨h0Y, by omega⟩
  set G0 : CohField := g' 0 with hG0def
  have hG0ne : G0 ≠ 0 := by
    simp only [hG0def, hg']
    by_cases ht : (0 : ℤ) = t
    · rw [if_pos ht]; exact one_ne_zero
    · rw [if_neg ht]; simpa [hg] using hG0
  -- the high system
  set RH := mixHighRows L.μ with hRH
  set Ch := mixHighCols L.μ s t with hCh
  set Ch' := mixHighCols' L.μ t with hCh'
  obtain ⟨hcard, hcount⟩ := high_counts hl hc hph
  obtain ⟨hcard', hcount'⟩ := high_minor_counts hl hc hph
  set u : ℤ → CohField := fun y => if y = r + s then - R1 else g y with hu
  have hrsCh' : r + s ∉ Ch' := fun h => by
    have := (Finset.mem_filter.1 h).1; exact hnY (Finset.mem_of_mem_erase this)
  have hNRH : N ∈ RH := Finset.mem_filter.2 ⟨(hX N).2 ⟨by omega, le_rfl, Xw_span (by omega)⟩, by omega⟩
  have hsys : ∀ x ∈ RH, ∑ y ∈ Ch, u y * cohH (x - y) =
      - ∑ y ∈ lowAll, g' y * cohH (x - y) := by
    intro x hx
    have hxX := (Finset.mem_filter.1 hx).1
    have hps : ∑ y ∈ (betaY L.μ.E).erase t, g y * cohH (x - y) + cohH (x - t) -
        R1 * cohH (x - (r + s)) = 0 :=
      point_system_mixed hc hph c cohH cohH_neg hG0 hal x hxX
    have e1 : ∑ y ∈ (betaY L.μ.E).erase t, g y * cohH (x - y) =
        ∑ y ∈ mixLowCols L.μ t, g y * cohH (x - y) + ∑ y ∈ Ch', g y * cohH (x - y) := by
      have hCh'eq : Ch' = ((betaY L.μ.E).erase t).filter (fun y => ¬ y < r) := by
        ext y; simp only [hCh', mixHighCols', Finset.mem_filter, not_lt, hrdef]
      rw [hCh'eq]
      exact (Finset.sum_filter_add_sum_filter_not ((betaY L.μ.E).erase t) (fun y => y < r)
        (fun y => g y * cohH (x - y))).symm
    have e2 : ∑ y ∈ lowAll, g' y * cohH (x - y) =
        ∑ y ∈ mixLowCols L.μ t, g y * cohH (x - y) + cohH (x - t) := by
      have : lowAll = insert t (mixLowCols L.μ t) := by
        ext y; simp only [hlowAll, mixLowCols, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hy : y = t
          · exact Or.inl hy
          · exact Or.inr ⟨⟨hy, h1⟩, h2⟩
        · rintro (rfl | ⟨⟨-, h1⟩, h2⟩)
          · exact ⟨htY, by omega⟩
          · exact ⟨h1, h2⟩
      have htn : t ∉ mixLowCols L.μ t := fun h =>
        Finset.ne_of_mem_erase (Finset.mem_filter.1 h).1 rfl
      rw [this, Finset.sum_insert htn]
      simp only [hg', if_true, one_mul]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [if_neg (Finset.ne_of_mem_erase (Finset.mem_filter.1 hy).1)]
    have e3 : ∑ y ∈ Ch, u y * cohH (x - y) =
        - R1 * cohH (x - (r + s)) + ∑ y ∈ Ch', g y * cohH (x - y) := by
      rw [hCh, mixHighCols, Finset.sum_insert hrsCh']
      simp only [hu, if_true]
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [if_neg (fun h => hrsCh' (by rw [← h]; exact hy))]
    rw [e3, e2]
    rw [e1] at hps
    linear_combination hps
  -- the data of the affine system
  set a : ℤ → CohField := fun x => - ∑ y ∈ lowAll, (if x = N ∧ y = 0 then 0 else g' y * cohH (x - y))
    with ha
  set b : ℤ → CohField := fun x => if x = N then - G0 else 0 with hb
  have hab : ∀ x ∈ RH, ∑ y ∈ Ch, u y * cohH (x - y) = a x + cohH n * b x := by
    intro x hx
    rw [hsys x hx]
    simp only [ha, hb]
    by_cases hxN : x = N
    · subst hxN
      have : ∑ y ∈ lowAll, (if N = N ∧ y = 0 then 0 else g' y * cohH (N - y)) =
          ∑ y ∈ lowAll, g' y * cohH (N - y) - G0 * cohH n := by
        rw [← Finset.sum_erase_add _ _ h0low, ← Finset.sum_erase_add (lowAll) (fun y => g' y * cohH (N - y)) h0low]
        have : ∑ y ∈ lowAll.erase 0, (if N = N ∧ y = 0 then 0 else g' y * cohH (N - y)) =
            ∑ y ∈ lowAll.erase 0, g' y * cohH (N - y) :=
          Finset.sum_congr rfl fun y hy => by
            rw [if_neg (fun h => Finset.ne_of_mem_erase hy h.2)]
        rw [this, if_pos ⟨rfl, rfl⟩]
        simp [hG0def, hNdef]
      rw [this, if_pos rfl]
      ring
    · have : ∑ y ∈ lowAll, (if x = N ∧ y = 0 then 0 else g' y * cohH (x - y)) =
          ∑ y ∈ lowAll, g' y * cohH (x - y) :=
        Finset.sum_congr rfl fun y _ => by rw [if_neg (fun h => hxN h.1)]
      rw [this, if_neg hxN]; ring
  have hRHle : ∀ x ∈ RH, x ≤ N := fun x hx => ((hX x).1 (Finset.mem_filter.1 hx).1).2.1
  have hRHge : ∀ x ∈ RH, r ≤ x := fun x hx => (Finset.mem_filter.1 hx).2
  have hChge : ∀ y ∈ Ch, r ≤ y := fun y hy => by
    rw [hCh, mixHighCols] at hy
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · omega
    · exact (Finset.mem_filter.1 hy').2
  have hF : ∀ x ∈ RH, ∀ y ∈ Ch, cohH (x - y) ∈ letterField n := fun x hx y hy =>
    cohH_mem_letterField (by have := hRHle x hx; have := hChge y hy; omega)
  have haF : ∀ x ∈ RH, a x ∈ letterField n := by
    intro x hx
    refine (letterField n).neg_mem ((letterField n).sum_mem fun y hy => ?_)
    split_ifs with h
    · exact (letterField n).zero_mem
    · refine (letterField n).mul_mem (hg'mem y hy) (cohH_mem_letterField ?_)
      have h1 := hRHle x hx
      have h2 := ((hY y).1 (Finset.mem_filter.1 hy).1).1
      by_contra hcon; push Not at hcon
      exact h ⟨by omega, by omega⟩
  have hbF : ∀ x ∈ RH, b x ∈ letterField n := fun x _ => by
    simp only [hb]; split_ifs
    · exact (letterField n).neg_mem ((hg'mem 0 h0low))
    · exact (letterField n).zero_mem
  obtain ⟨α, β, hαβ, hβsys, hsol⟩ :=
    set_system_affine RH Ch hcard hcount (letterField n) hF u a b (cohH n) haF hbF hab
  have hrsCh : r + s ∈ Ch := Finset.mem_insert_self _ _
  have hβne : β (r + s) ≠ 0 := by
    intro hz
    have hk : ∀ y ∈ Ch', β y = 0 := by
      refine set_kernel (RH.erase N) Ch' hcard' hcount' β (fun x hx => ?_)
      have hxRH := Finset.mem_of_mem_erase hx
      have := hβsys x hxRH
      rw [hCh, mixHighCols, Finset.sum_insert hrsCh', hz, zero_mul, zero_add] at this
      rw [this, hb]; simp [Finset.ne_of_mem_erase hx]
    have := hβsys N hNRH
    rw [hCh, mixHighCols, Finset.sum_insert hrsCh', hz, zero_mul, zero_add,
      Finset.sum_eq_zero fun y hy => by rw [hk y hy, zero_mul]] at this
    simp only [hb, if_true] at this
    exact hG0ne (neg_eq_zero.mp this.symm)
  refine ⟨- β (r + s), - α (r + s), ?_, ?_, neg_ne_zero.mpr hβne, ?_⟩
  · exact (letterField n).neg_mem (hαβ _ hrsCh).2
  · exact (letterField n).neg_mem (hαβ _ hrsCh).1
  · have := hsol (r + s) hrsCh
    simp only [hu, if_true] at this
    have e : cohLetters n = cohH n := (letterOf_natCast cohLetters n).symm
    rw [e]
    linear_combination -this

end Clock

end SkewRibbonRecognition
