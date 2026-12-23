-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed6Alias.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed6Alias.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed6Alias.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed6Mates
import SkewRibbonRecognition.Comparison.LandingMixed3Wave
import SkewRibbonRecognition.Comparison.LandingStageC2Pulse

/-!
# The mate alias of the mixed fine response

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` ("Every nonreturned
positive low coordinate has its actual high mate and `∂_low F_n = ∂_high F_{n+1}`"), for the mixed
responses `F_{P_i} = ℓ_{i - δ}` and `F_{G_j} = -Θ_{j - δ}` of the fine series.

* `serDer_mixedKindF_alias`: two derivations moving the alphabet by the shifted letters `g`, the
  second displaced by `c` periods, move either mixed response by `u^c`.
* `partialField_fineMixedF_alias`: a low coordinate at the position `p` and a high coordinate at
  `r + p` move every mixed fine response alike, `∂_high F_{n+1} = ∂_low F_n`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgM6A {ι : Type*} :
    Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

section Response

variable {K : Type*} [Field K] [Algebra ℚ K] {k : ℕ}

/-- **The mate alias of the mixed responses.** -/
theorem serDer_mixedKindF_alias (d d₀ : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (hd₀ : ∀ m, d₀ (h m) = g (m - i))
    (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c', B₀ b - C₀ c' - i < r)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (κ : Bool) (δ j : ℤ)
    (hx : κ = false → ∀ b, B₀ b - (j - δ) - i < r) :
    serDer d (mixedKindF κ h r B₀ C₀ σ δ j)
      = X ^ c * serDer d₀ (mixedKindF κ h r B₀ C₀ σ δ j) := by
  cases κ
  · simp only [mixedKindF, Bool.false_eq_true, ite_false, mixedFG, map_neg, mul_neg]
    rw [serDer_mixedTheta_wave d d₀ h g r c i hg hd hd₀ B₀ C₀ hBC hD σ _ (hx rfl)]
  · simp only [mixedKindF, ite_true, mixedFP]
    by_cases hb : ∃ b, B₀ b = j - δ
    · simp only [dite_eq_left hb]
      exact serDer_mixedEll_wave d d₀ h g r c i hg hd hd₀ B₀ C₀ hBC hD σ _
    · simp [dite_eq_right hb]

end Response

section Fine

variable {L : LandingData} {t : ℕ} {k : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **The mate alias of the mixed fine response.**  A low coordinate at the position `p` and a high
coordinate at `r + p` move `H` by the same series, the second shifted by one period, so
`∂_high F_{n+1} = ∂_low F_n`. -/
theorem partialField_fineMixedF_alias (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (c₀ c₁ : FineCoords L) (p : ℕ) (S : PowerSeries (CoordField (FineCoords L)))
    (h₀ : serDer (partialField c₀) (fineH L t) = PowerSeries.X ^ p * S)
    (h₁ : serDer (partialField c₁) (fineH L t) = PowerSeries.X ^ (L.μ.period.toNat + p) * S)
    (σ : Fin k) (n : ℤ) (o : OutIn L) :
    partialField c₁ (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ (n + 1) o)
      = partialField c₀ (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ n o) := by
  set r := L.μ.period.toNat with hr
  have hd : ∀ m, partialField c₁ (alphabet (fineH L t) m)
      = alphabet S (m - (((1 : ℕ) : ℤ) * r + p)) := fun m => by
    rw [der_alphabet_of_serDer _ _ _ _ h₁]
    congr 1; push_cast; ring
  have hd₀ : ∀ m, partialField c₀ (alphabet (fineH L t) m) = alphabet S (m - (p : ℤ)) :=
    fun m => by rw [der_alphabet_of_serDer _ _ _ _ h₀]
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  have key := serDer_mixedKindF_alias (partialField c₁) (partialField c₀)
    (alphabet (fineH L t)) (alphabet S) r 1 (p : ℤ) (fun m hm => alphabet_neg S hm) hd hd₀ B₀ C₀
    (fun b c' => by have := hl.hB b; have := hl.hC c'; omega) hD σ (inKind L o) δ (inPos L o)
    (fun hk b => by have := hl.hB b; have := hin o hk; omega)
  unfold fineMixedF
  rw [der_coeffZ, der_coeffZ, key]
  have := coeffZ_X_pow_mul_nat (R := CoordField (FineCoords L)) 1 (n + 1)
    (serDer (partialField c₀) (mixedKindF (inKind L o) (alphabet (fineH L t)) r B₀ C₀ σ δ
      (inPos L o)))
  rw [this]
  congr 1
  push_cast; ring

end Fine

end SkewRibbonRecognition.Comparison
