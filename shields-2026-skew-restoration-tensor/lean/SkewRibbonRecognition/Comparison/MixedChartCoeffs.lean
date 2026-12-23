-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedChartCoeffs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedChartCoeffs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedChartCoeffs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartBaseMixed

/-!
# Coefficients of the wave-free mixed denominator at the returned positions

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart` and `ph:mixed-flags`
(mixed case): the wave-free denominator `G'` has coefficient `-R_j` at the returned position
`j r + s` for every `1 ≤ j ≤ M`, and the denominator coefficient at a position `d r + t`, `d ≥ 1`,
vanishes.  These are the inputs `hlet` (for `d ≥ 1`) and `hcoarse` of the mixed keyed current.

* `coeff_landingBaseG_block_mixed`: `[z^{j r + s}] G' = -R_j`, `1 ≤ j ≤ M`.
* `coeff_landingBaseG_tblock_mixed`: `[z^{d r + t}] G' = 0`, `d ≥ 1`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

section Blocks

variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
include hc hph

/-- **The returned positions of the mixed denominator.** -/
theorem coeff_landingBaseG_block_mixed (j : ℕ) (hj1 : 1 ≤ j) (hjM : j ≤ L.M) :
    (landingBaseG L s.toNat t.toNat).coeff (j * L.μ.period.toNat + s.toNat) =
      - landingR L j := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨-, -, hYrs, -⟩ := mixed_slots hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hr0 : 0 < L.μ.period.toNat := by omega
  have hnY : ((j * L.μ.period.toNat + s.toNat : ℕ) : ℤ) ∉ betaY L.μ.E := fun h => by
    have h2 := (mem_betaY_iff_Yw hJ _).1 h
    push_cast at h2
    rw [hsz, hrz] at h2
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have : j = 1 := by omega
      subst this
      have := h2.2.2
      rw [show ((1 : ℕ) : ℤ) * L.μ.period + s = L.μ.period + s by ring] at this
      omega
    · have : (2 : ℤ) * L.μ.period ≤ (j : ℤ) * L.μ.period :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj2) (by omega)
      omega
  have hpos : j * L.μ.period.toNat + s.toNat = s.toNat + j * L.μ.period.toNat := by ring
  have hcore := coeff_landingBaseG_core_support hc hph (j * L.μ.period.toNat + s.toNat) hnY
  rw [Polynomial.coeff_add] at hcore
  have hne : j * L.μ.period.toNat + s.toNat ≠ t.toNat := by
    have : L.μ.period.toNat ≤ j * L.μ.period.toNat := Nat.le_mul_of_pos_left _ hj1
    omega
  unfold landingBaseG
  rw [if_pos (isMixed_of_d hc), Polynomial.coeff_sub, hpos,
    coeff_returnedShift_at L.M L.μ.period.toNat s.toNat _ hr0 (Finset.mem_Icc.mpr ⟨hj1, hjM⟩),
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow, ← hpos]
  rw [if_neg hne, zero_add, hcore]
  simp [landingR]

/-- **No denominator coefficient at a shifted `t`.** -/
theorem coeff_landingBaseG_tblock_mixed (d : ℕ) (hd1 : 1 ≤ d) :
    (landingBaseG L s.toNat t.toNat).coeff (d * L.μ.period.toNat + t.toNat) = 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨-, -, -, hYrt⟩ := mixed_slots hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hr0 : 0 < L.μ.period.toNat := by omega
  have hnY : ((d * L.μ.period.toNat + t.toNat : ℕ) : ℤ) ∉ betaY L.μ.E := fun h => by
    have h2 := (mem_betaY_iff_Yw hJ _).1 h
    push_cast at h2
    rw [htz, hrz] at h2
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · have : d = 1 := by omega
      subst this
      have := h2.2.2
      rw [show ((1 : ℕ) : ℤ) * L.μ.period + t = L.μ.period + t by ring] at this
      omega
    · have : (2 : ℤ) * L.μ.period ≤ (d : ℤ) * L.μ.period :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd2) (by omega)
      omega
  have hcore := coeff_landingBaseG_core_support hc hph (d * L.μ.period.toNat + t.toNat) hnY
  rw [Polynomial.coeff_add] at hcore
  have hne : d * L.μ.period.toNat + t.toNat ≠ t.toNat := by
    have : L.μ.period.toNat ≤ d * L.μ.period.toNat := Nat.le_mul_of_pos_left _ hd1
    omega
  have hret : (returnedShift L.M L.μ.period.toNat s.toNat (landingR L)).coeff
      (d * L.μ.period.toNat + t.toNat) = 0 := by
    refine coeff_returnedShift_of_not _ _ _ _ fun j _ h => ?_
    have hts' : t.toNat < s.toNat := by omega
    have hsr : s.toNat < L.μ.period.toNat := by omega
    have := (block_eq (r := L.μ.period.toNat) (a := d) (b := j) (x := t.toNat) (y := s.toNat)
      (by omega) hsr (by rw [h]; ring)).2
    omega
  unfold landingBaseG
  rw [if_pos (isMixed_of_d hc), Polynomial.coeff_sub, hret, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_X_pow]
  rw [if_neg hne, zero_add, hcore, sub_zero]

end Blocks

end SkewRibbonRecognition
