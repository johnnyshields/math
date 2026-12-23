-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedClipSupport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedClipSupport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedClipSupport.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedCompressReturned
import SkewRibbonRecognition.Comparison.MixedActualChart

/-!
# The clipped record of the whole mixed chart lies in the source columns

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: the denominator
`G + S` of the whole mixed chart with the returned monomials beyond the source added back has all
of its support on the source columns of the record `z^{k₀ r}(G + S)`.

* `mixedClip_hcoarse`, `mixedClip_hY`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

/-- **`hcoarse` for the clipped record.** -/
theorem mixedClip_hcoarse (hc : L.μ.case = .d) {s t r : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (hr : (r : ℤ) = L.μ.period) {m : Type*} [DecidableEq m] (ky : m → ℕ)
    (hky : Function.Injective ky) (k₀ k : m) :
    shiftCoeff (((landingBaseG L s t : Polynomial F) : F⟦X⟧) + (clipSeries (landingR L) L.M r s (ky k₀) : F⟦X⟧))
        (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have e : ∀ (A B : F⟦X⟧) (c y : ℕ), shiftCoeff (A + B) c y = shiftCoeff A c y + shiftCoeff B c y :=
    fun A B c y => by unfold shiftCoeff; split_ifs <;> simp
  rw [e, landingBaseG_hcoarse_mixed (L := L) (v := 0) hc hph hr ky hky k₀ k,
    shiftCoeff_clipSeries_coarse (landingR L) L.M r s t (ky k₀) (ky k₀) (ky k) (by omega)
      (by omega) (by omega), add_zero]

/-- **`hY` for the clipped record.** -/
theorem mixedClip_hY (hc : L.μ.case = .d) {s t r v : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (σ : Fin k') (hσ : C₀ σ = s)
    {m : Type*} (ky : m → ℕ) (hky : ∀ k, ky k + 1 ≤ L.M) (k₀ : m) (n' : ℕ)
    (hn : PowerSeries.coeff n' (((landingBaseG L s t : Polynomial F) : F⟦X⟧) +
      clipSeries (landingR L) L.M r s (ky k₀)) ≠ 0) :
    ∃ z, colVal (fun k => ky k * r + t)
      (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n' := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : v < r := by omega
  have hrt' : L.μ.period.toNat = r := by omega
  rw [map_add] at hn
  by_cases hret : ∃ j, 1 ≤ j ∧ j ≤ L.M ∧ n' = s + j * r
  · obtain ⟨j, hj1, hjM, rfl⟩ := hret
    by_cases hx : ky k₀ + j ≤ L.M
    · refine ⟨.inr ⟨(⟨ky k₀ + j, by omega⟩, σ), Or.inr ((hlo σ).mpr (by omega))⟩, ?_⟩
      simp only [colVal, Sum.elim_inr]
      rw [hσ]; ring
    · exfalso
      apply hn
      have hG := coeff_landingBaseG_block_mixed (L := L) hc (s := (s : ℤ)) (t := (t : ℤ)) hph j
        hj1 hjM
      simp only [Int.toNat_natCast, hrt'] at hG
      rw [show s + j * r = j * r + s by ring, Polynomial.coeff_coe, hG, coeff_clipSeries,
        Finset.sum_eq_single j]
      · rw [if_pos rfl]; ring
      · intro ℓ hℓ hne
        rw [if_neg]
        intro h
        have : j * r = ℓ * r := by omega
        exact hne (Nat.eq_of_mul_eq_mul_right (by omega) this).symm
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjM⟩, by omega⟩) h
  · have hclip : coeff n' (clipSeries (landingR L) L.M r s (ky k₀)) = 0 := by
      rw [coeff_clipSeries]
      refine Finset.sum_eq_zero fun ℓ hℓ => ?_
      rw [if_neg]
      intro h
      exact hret ⟨ℓ, (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).2, by omega⟩
    rw [hclip, add_zero] at hn
    refine mixed_hY (L := L) t r v L.M hr hv hvr B₀ C₀ hlo hCY hCY1 ky hky k₀ n' ?_
    intro h0
    apply hn
    rw [Polynomial.coeff_coe, landingBaseG_eq_mixed s t (isMixed_of_d hc), Polynomial.coeff_sub, h0,
      coeff_returnedShift_of_not L.M L.μ.period.toNat s _ fun j hj h => hret ⟨j, ?_, ?_, ?_⟩,
      sub_zero]
    · exact (Finset.mem_Icc.mp hj).1
    · exact (Finset.mem_Icc.mp hj).2
    · rw [h, hrt']

/-- **`hnull` for the clipped record**, for any series `H`: the clipped monomials start beyond the
last raised fixed row of the record. -/
theorem mixedClip_hnull (hc : L.μ.case = .d) {s t r v : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hB : ∀ b, B₀ b < r) {m : Type*} (ky : m → ℕ) (k₀ : m) (H : F⟦X⟧) (q : FixIdx L.M v B₀)
    (hq : ky k₀ * r ≤ q.1.1.val * r + B₀ q.1.2) :
    coeff (q.1.1.val * r + B₀ q.1.2 - ky k₀ * r)
      (((landingBaseP L s : Polynomial F) : F⟦X⟧) + clipSeries (landingR L) L.M r s (ky k₀) * H)
      = 0 := by
  rw [map_add, landingBaseP_hfix_mixed (L := L) hc hph hr hv B₀ C₀ hρ hκ ky k₀ q hq, zero_add,
    coeff_clipSeries_mul]
  refine Finset.sum_eq_zero fun ℓ hℓ => ?_
  have hℓ' := (Finset.mem_filter.mp hℓ).2
  have hb := hB q.1.2
  have hj : q.1.1.val ≤ L.M := by have := q.1.1.isLt; omega
  have : q.1.1.val * r + B₀ q.1.2 - ky k₀ * r < ℓ * r + s := by
    have h1 : (q.1.1.val + 1) * r ≤ (ℓ + ky k₀) * r := Nat.mul_le_mul_right r (by omega)
    rw [add_mul] at h1
    rw [add_mul] at h1
    omega
  unfold hEntry
  rw [if_neg (by omega), mul_zero]

end SkewRibbonRecognition.Comparison
