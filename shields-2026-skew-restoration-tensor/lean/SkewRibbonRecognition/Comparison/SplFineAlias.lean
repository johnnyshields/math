-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplFineAlias.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplFineAlias.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplFineAlias.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC2Pulse
import SkewRibbonRecognition.Comparison.SplRowRecord

/-!
# The mate alias of the numerator-kind response at an arbitrary position

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` (the aliases of the neutral
values): for a low coordinate at the position `p` and a high coordinate at `r + p`, the variation of
the numerator-kind response `Λ_{j-δ}` at any position `j` (not only at an outside input) satisfies
`∂_high [u^{n+1}] = ∂_low [u^n]` (`partialField_fineFP_alias`).  The row record `T_n` of
`ph:row-value` is such a response (`SplRowRecord`), so its low-coordinate partials are the
high-coordinate partials of `T_{n+1}`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSFA {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **The mate alias at a numerator-kind position.** -/
theorem partialField_fineFP_alias (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (c₀ c₁ : FineCoords L) (p : ℕ) (S : PowerSeries (CoordField (FineCoords L)))
    (h₀ : serDer (partialField c₀) (fineH L t) = PowerSeries.X ^ p * S)
    (h₁ : serDer (partialField c₁) (fineH L t) = PowerSeries.X ^ (L.μ.period.toNat + p) * S)
    (n : ℕ) (j : ℤ) :
    partialField c₁ (coeffZ ((n : ℤ) + 1) (kindF true (alphabet (fineH L t)) L.μ.period.toNat
        (s : ℤ) δ B₀ C₀ j))
      = partialField c₀ (coeffZ (n : ℤ) (kindF true (alphabet (fineH L t)) L.μ.period.toNat
        (s : ℤ) δ B₀ C₀ j)) := by
  set r := L.μ.period.toNat with hr
  have hd : ∀ m, partialField c₁ (alphabet (fineH L t) m)
      = alphabet S (m - (((1 : ℕ) : ℤ) * r + p)) := fun m => by
    rw [der_alphabet_of_serDer _ _ _ _ h₁]
    congr 1; push_cast; ring
  have hd₀ : ∀ m, partialField c₀ (alphabet (fineH L t) m) = alphabet S (m - (p : ℤ)) := fun m => by
    rw [der_alphabet_of_serDer _ _ _ _ h₀]
  have key := serDer_kindF_alias (partialField c₁) (partialField c₀) (alphabet (fineH L t))
    (alphabet S) r 1 (p : ℤ) (s : ℤ) δ (fun m hm => alphabet_neg S hm) hd hd₀ B₀ C₀
    (fun b c' => by have := hl.hB b; have := hl.hC c'; have := Int.natCast_nonneg p; omega)
    (fun c' => by have := hl.hs; have := hl.hC c'; have := Int.natCast_nonneg p; omega) hD true j
    (fun hk => absurd hk (by simp)) (fun hk => absurd hk (by simp)) (fun hk => absurd hk (by simp))
  rw [der_coeffZ, der_coeffZ, key]
  have := coeffZ_X_pow_mul_nat (R := CoordField (FineCoords L)) 1 (n + 1)
    (serDer (partialField c₀) (kindF true (alphabet (fineH L t)) r (s : ℤ) δ B₀ C₀ j))
  push_cast at this
  rw [this]
  congr 1
  ring

/-- **The neutral value `T_n` as a response coefficient.**  For a row `β ∈ [0, r)`, `β ≠ s`,
`[u^n] L_β = coeffZ n (kindF true h r s δ B₀ C₀ (β + δ))`. -/
theorem rowRecord_eq_coeffZ {K : Type*} [CommRing K] (h : ℤ → K) (r : ℕ) (hr : 0 < r) (s δ : ℤ)
    (B₀ C₀ : Fin k → ℤ) {β : ℤ} (hb0 : 0 ≤ β) (hbr : β < r) (hbs : β ≠ s) (n : ℕ) :
    PowerSeries.coeff n (rowRecordAt h r s B₀ C₀ β) =
      coeffZ (n : ℤ) (kindF true h r s δ B₀ C₀ (β + δ)) := by
  have := rowRecord_coeff_eq_lambda h r hr s B₀ C₀ hb0 hbr hbs n 0
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  unfold coeffZ kindF ordinaryFP
  rw [if_pos rfl, if_neg (by omega), show β + δ - δ = β by ring]
  simpa using this

/-- **The low-to-high alias of the neutral values.**  `∂_{high} T_{n+1} = ∂_{low} T_n`. -/
theorem partialField_rowRecord_alias (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (c₀ c₁ : FineCoords L) (p : ℕ) (S : PowerSeries (CoordField (FineCoords L)))
    (h₀ : serDer (partialField c₀) (fineH L t) = PowerSeries.X ^ p * S)
    (h₁ : serDer (partialField c₁) (fineH L t) = PowerSeries.X ^ (L.μ.period.toNat + p) * S)
    (hr : 0 < L.μ.period.toNat) {β : ℤ} (hb0 : 0 ≤ β) (hbr : β < L.μ.period.toNat) (hbs : β ≠ s)
    (n : ℕ) :
    partialField c₁ (PowerSeries.coeff (n + 1)
        (rowRecordAt (alphabet (fineH L t)) L.μ.period.toNat (s : ℤ) B₀ C₀ β)) =
      partialField c₀ (PowerSeries.coeff n
        (rowRecordAt (alphabet (fineH L t)) L.μ.period.toNat (s : ℤ) B₀ C₀ β)) := by
  have e1 := rowRecord_eq_coeffZ (alphabet (fineH L t)) L.μ.period.toNat hr (s : ℤ) 0 B₀ C₀ hb0 hbr
    hbs (n + 1)
  have e0 := rowRecord_eq_coeffZ (alphabet (fineH L t)) L.μ.period.toNat hr (s : ℤ) 0 B₀ C₀ hb0 hbr
    hbs n
  rw [e1, e0]
  have := partialField_fineFP_alias (δ := 0) hl hD c₀ c₁ p S h₀ h₁ n (β + 0)
  push_cast at this ⊢
  exact this

end SkewRibbonRecognition.Comparison
