-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC2Pulse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC2Pulse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC2Pulse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC2Fine

/-!
# The pulses of the fine series and the mate alias of the fine response

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` ("Every nonreturned positive
low coordinate has its actual high mate and `∂_low F_n = ∂_high F_{n+1}`"), on the fine series.

A coordinate of the fine series moves `H = P'/G'` by a monomial pulse: a numerator coordinate at the
position `e` sends `H` to `u^e G'^{-1}` and a denominator coordinate at `e` sends it to
`-u^e H G'^{-1}` (`serDer_partialField_fineH_P`, `serDer_partialField_fineH_G`).  A coordinate that
does not occur moves it by zero.  A low coordinate and a high coordinate whose positions differ by
the period `r` therefore move every response by the same series, the second shifted by `u`
(`partialField_fineF_alias`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlg3 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

section Coeff

theorem outP_toNat_injective : Function.Injective
    (fun p : OutsideP L.μ.E L.μ.width => p.val.toNat) := by
  intro p p' h
  have h1 : (L.μ.width : ℤ) < p.val := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1
  have h2 : (L.μ.width : ℤ) < p'.val := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p'.2).1).1
  have h0 : (0 : ℤ) ≤ L.μ.width := Int.natCast_nonneg _
  exact Subtype.ext (by simp only at h; omega)

theorem outG_toNat_injective : Function.Injective
    (fun g : OutsideG L.μ.E L.μ.width => g.val.toNat) := by
  intro p p' h
  have h1 : (L.μ.width : ℤ) < p.val := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1
  have h2 : (L.μ.width : ℤ) < p'.val := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p'.2).1).1
  have h0 : (0 : ℤ) ≤ L.μ.width := Int.natCast_nonneg _
  exact Subtype.ext (by simp only at h; omega)

theorem partial_P_lowP {k : ℕ} (hk : k ∈ lowPPositions L) (n : ℕ) :
    partialField (lowPC k : FineCoords L) ((fineNeutralP L).coeff n) = if n = k then 1 else 0 := by
  rw [der_coeff_fineNeutralP]
  simp only [partialField_coordElt, lowPC, outPC, reduceCtorEq, if_false, Sum.inr.injEq,
    Sum.inl.injEq, ite_self, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd hk h

theorem partial_P_outP (p : OutsideP L.μ.E L.μ.width) (n : ℕ) :
    partialField (outPC p : FineCoords L) ((fineNeutralP L).coeff n)
      = if n = p.val.toNat then 1 else 0 := by
  rw [der_coeff_fineNeutralP]
  simp only [partialField_coordElt, lowPC, outPC, reduceCtorEq, if_false, Sum.inr.injEq,
    Sum.inl.injEq, ite_self, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem partial_G_lowG {t k : ℕ} (hk : k ∈ lowGPositions L t) (n : ℕ) :
    partialField (lowGC k : FineCoords L) ((fineBaseG L t).coeff n) = if n = k then 1 else 0 := by
  rw [der_coeff_fineBaseG]
  simp only [partialField_coordElt, lowGC, outGC, reduceCtorEq, if_false, Sum.inr.injEq,
    Sum.inl.injEq, ite_self, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd hk h

theorem partial_G_outG {t : ℕ} (g : OutsideG L.μ.E L.μ.width) (n : ℕ) :
    partialField (outGC g : FineCoords L) ((fineBaseG L t).coeff n)
      = if n = g.val.toNat then 1 else 0 := by
  rw [der_coeff_fineBaseG]
  simp only [partialField_coordElt, lowGC, outGC, reduceCtorEq, if_false, Sum.inr.injEq,
    Sum.inl.injEq, ite_self, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single g]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The denominator coordinates: the low denominator coefficients at the present columns and the
outside denominator coefficients. -/
noncomputable def gSet (L : LandingData) (t : ℕ) : Finset (FineCoords L) :=
  (lowGPositions L t).image (fun k => (.inr (.inr (.inr k)) : FineCoords L)) ∪
    (Finset.univ : Finset (OutsideG L.μ.E L.μ.width)).image
      (fun g => (.inl (.inr g) : FineCoords L))

theorem partial_P_of_not_mem (c : FineCoords L) (hc : c ∉ eulerSet L) (n : ℕ) :
    partialField c ((fineNeutralP L).coeff n) = 0 := by
  rw [der_coeff_fineNeutralP]
  have h1 : ∀ k ∈ lowPPositions L, partialField c (coordElt (lowPC (L := L) k)) = 0 := by
    intro k hk
    rw [partialField_coordElt, if_neg]
    rintro rfl; exact hc (lowPC_mem_eulerSet hk)
  have h2 : ∀ p : OutsideP L.μ.E L.μ.width, partialField c (coordElt (outPC p)) = 0 := by
    intro p
    rw [partialField_coordElt, if_neg]
    rintro rfl; exact hc (outPC_mem_eulerSet p)
  rw [Finset.sum_eq_zero fun k hk => by rw [h1 k hk]; simp,
    Finset.sum_eq_zero fun p _ => by rw [h2 p]; simp, add_zero]

theorem partial_G_of_not_mem (t : ℕ) (c : FineCoords L) (hc : c ∉ gSet L t) (n : ℕ) :
    partialField c ((fineBaseG L t).coeff n) = 0 := by
  rw [der_coeff_fineBaseG]
  have h1 : ∀ k ∈ lowGPositions L t, partialField c (coordElt (lowGC (L := L) k)) = 0 := by
    intro k hk
    rw [partialField_coordElt, if_neg]
    rintro rfl
    exact hc (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
  have h2 : ∀ g : OutsideG L.μ.E L.μ.width, partialField c (coordElt (outGC g)) = 0 := by
    intro g
    rw [partialField_coordElt, if_neg]
    rintro rfl
    exact hc (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩))
  rw [Finset.sum_eq_zero fun k hk => by rw [h1 k hk]; simp,
    Finset.sum_eq_zero fun g _ => by rw [h2 g]; simp, add_zero]

theorem eulerSet_disjoint_gSet (t : ℕ) {c : FineCoords L} (hc : c ∈ eulerSet L) : c ∉ gSet L t := by
  unfold eulerSet gSet at *
  simp only [Finset.mem_union, Finset.mem_image] at hc ⊢
  rintro (⟨k, _, rfl⟩ | ⟨g, _, rfl⟩) <;> rcases hc with ⟨k', _, h⟩ | ⟨p, _, h⟩ <;>
    simp [lowPC, outPC] at h

end Coeff

section Pulse

variable {t : ℕ}

/-- A numerator coordinate at the position `e` moves `H = P'/G'` by `u^e G'^{-1}`. -/
theorem serDer_partialField_fineH_P (c : FineCoords L) (e : ℕ)
    (hP : ∀ n, partialField c ((fineNeutralP L).coeff n) = if n = e then 1 else 0)
    (hG : ∀ n, partialField c ((fineBaseG L t).coeff n) = 0) :
    serDer (partialField c) (fineH L t)
      = PowerSeries.X ^ e * (fineBaseG L t : PowerSeries (CoordField (FineCoords L)))⁻¹ := by
  have := serDer_kind (partialField c) true
    (fineNeutralP L : PowerSeries (CoordField (FineCoords L)))
    (fineBaseG L t : PowerSeries (CoordField (FineCoords L)))
    (fineBaseG L t : PowerSeries (CoordField (FineCoords L)))⁻¹ e (fineBaseGinv_mul t)
    (fun m => by rw [Polynomial.coeff_coe, hP]; simp)
    (fun m => by rw [Polynomial.coeff_coe, hG]; simp)
  simpa [fineH, kindS] using this

/-- A denominator coordinate at the position `e` moves `H = P'/G'` by `-u^e H G'^{-1}`. -/
theorem serDer_partialField_fineH_G (c : FineCoords L) (e : ℕ)
    (hP : ∀ n, partialField c ((fineNeutralP L).coeff n) = 0)
    (hG : ∀ n, partialField c ((fineBaseG L t).coeff n) = if n = e then 1 else 0) :
    serDer (partialField c) (fineH L t)
      = PowerSeries.X ^ e * -(fineH L t * (fineBaseG L t : PowerSeries (CoordField (FineCoords L)))⁻¹) := by
  have := serDer_kind (partialField c) false
    (fineNeutralP L : PowerSeries (CoordField (FineCoords L)))
    (fineBaseG L t : PowerSeries (CoordField (FineCoords L)))
    (fineBaseG L t : PowerSeries (CoordField (FineCoords L)))⁻¹ e (fineBaseGinv_mul t)
    (fun m => by rw [Polynomial.coeff_coe, hP]; simp)
    (fun m => by rw [Polynomial.coeff_coe, hG]; simp)
  simpa [fineH, kindS] using this

/-- A coordinate occurring in neither the numerator nor the denominator does not move `H`. -/
theorem serDer_partialField_fineH_zero (c : FineCoords L) (h1 : c ∉ eulerSet L)
    (h2 : c ∉ gSet L t) : serDer (partialField c) (fineH L t) = 0 := by
  have hP : serDer (partialField c)
      (fineNeutralP L : PowerSeries (CoordField (FineCoords L))) = 0 := by
    ext n; rw [coeff_serDer, Polynomial.coeff_coe, partial_P_of_not_mem c h1]; simp
  have hG : serDer (partialField c)
      (fineBaseG L t : PowerSeries (CoordField (FineCoords L))) = 0 := by
    ext n; rw [coeff_serDer, Polynomial.coeff_coe, partial_G_of_not_mem t c h2]; simp
  have hGi := serDer_inv_of_serDer_eq_zero (partialField c) _ _ (fineBaseGinv_mul t) hG
  unfold fineH
  rw [Derivation.leibniz, hP, hGi]
  simp

section Alias

variable {k : ℕ} {s : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **The mate alias of the fine response.**  A low coordinate at the position `p` and a high
coordinate at `r + p` move `H` by the same series, the second shifted by one period, so
`∂_high F_{n+1} = ∂_low F_n`. -/
theorem partialField_fineF_alias (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (c₀ c₁ : FineCoords L) (p : ℕ) (S : PowerSeries (CoordField (FineCoords L)))
    (h₀ : serDer (partialField c₀) (fineH L t) = PowerSeries.X ^ p * S)
    (h₁ : serDer (partialField c₁) (fineH L t) = PowerSeries.X ^ (L.μ.period.toNat + p) * S)
    (n : ℤ) (o : OutIn L) :
    partialField c₁ (fineF L t L.μ.period.toNat s δ B₀ C₀ (n + 1) o)
      = partialField c₀ (fineF L t L.μ.period.toNat s δ B₀ C₀ n o) := by
  set r := L.μ.period.toNat with hr
  have hd : ∀ m, partialField c₁ (alphabet (fineH L t) m)
      = alphabet S (m - (((1 : ℕ) : ℤ) * r + p)) := fun m => by
    rw [der_alphabet_of_serDer _ _ _ _ h₁]
    congr 1; push_cast; ring
  have hd₀ : ∀ m, partialField c₀ (alphabet (fineH L t) m) = alphabet S (m - (p : ℤ)) := fun m => by
    rw [der_alphabet_of_serDer _ _ _ _ h₀]
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  have key := serDer_kindF_alias (partialField c₁) (partialField c₀) (alphabet (fineH L t))
    (alphabet S) r 1 (p : ℤ) (s : ℤ) δ (fun m hm => alphabet_neg S hm) hd hd₀ B₀ C₀
    (fun b c' => by have := hl.hB b; have := hl.hC c'; omega)
    (fun c' => by have := hl.hs; have := hl.hC c'; omega) hD (inKind L o) (inPos L o)
    (fun hk => hin o (by simpa using hk))
    (fun hk b => by have := hl.hB b; have := hin o (by simpa using hk); omega)
    (fun hk => by have := hl.hs; have := hin o (by simpa using hk); omega)
  unfold fineF
  rw [der_coeffZ, der_coeffZ, key]
  have := coeffZ_X_pow_mul_nat (R := CoordField (FineCoords L)) 1 (n + 1)
    (serDer (partialField c₀) (kindF (inKind L o) (alphabet (fineH L t)) r (s : ℤ) δ B₀ C₀
      (inPos L o)))
  rw [this]
  congr 1
  push_cast; ring

end Alias

end Pulse


end SkewRibbonRecognition.Comparison
