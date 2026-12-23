-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChildEqualityCeiling.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChildEqualityCeiling.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChildEqualityCeiling.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChildEquality
import SkewRibbonRecognition.Cofaces.TopLetter

/-!
# Equal connected children with mark factors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: "Clear the two complete
proper denominators.  The largest connected numerator cannot divide a mark factor of ceiling at
most `v` or a proper component of smaller span.  Connected primality identifies the two actual
numerators."

If `s_S / s_A = c · (m₁ / m₂) · s_T / s_B` with `S`, `T` connected of span above `v`, every component of
`A`, `B` of smaller span than `S`, `T`, `c ∈ ℚ`, and `m₁`, `m₂` nonzero elements of `lowLetters v`
(mark factors of ceiling at most `v`), then `s_S = s_T` and `s_B m₂ = c m₁ s_A`.

* `child_equality_ceiling`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

theorem child_equality_ceiling {S T A B : Diagram} {v : ℕ} (hS : IsConnectedSkew S)
    (hT : IsConnectedSkew T) (hA : IsSkew A) (hB : IsSkew B)
    (hAspan : ∀ C ∈ edgeComponents A, span C < span S)
    (hBspan : ∀ C ∈ edgeComponents B, span C < span T) (hvS : v < span S) (hvT : v < span T)
    {m₁ m₂ : Lambda} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁v : m₁ ∈ lowLetters v)
    (hm₂v : m₂ ∈ lowLetters v) {c : ℚ}
    (h : algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur A) =
      (c : FractionRing Lambda) * (algebraMap Lambda (FractionRing Lambda) m₁ /
        algebraMap Lambda (FractionRing Lambda) m₂) *
        algebraMap Lambda (FractionRing Lambda) (cellSchur T) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur B)) :
    cellSchur S = cellSchur T ∧
      cellSchur B * m₂ = MvPolynomial.C c * (m₁ * cellSchur A) := by
  set φ := algebraMap Lambda (FractionRing Lambda)
  have hinj : Function.Injective φ := IsFractionRing.injective Lambda (FractionRing Lambda)
  have hA0 := Plan.MarkFacts.cellSchur_ne_zero hA
  have hB0 := Plan.MarkFacts.cellSchur_ne_zero hB
  have hS0 := Plan.MarkFacts.cellSchur_ne_zero hS.1
  have hT0 := Plan.MarkFacts.cellSchur_ne_zero hT.1
  have hφA : φ (cellSchur A) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hA0
  have hφB : φ (cellSchur B) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hB0
  have hφ2 : φ m₂ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hm₂
  have hcφ : (c : FractionRing Lambda) = φ (MvPolynomial.C c) := by
    rw [show (c : FractionRing Lambda) = algebraMap ℚ (FractionRing Lambda) c from
      (eq_ratCast _ c).symm]
    rw [IsScalarTower.algebraMap_apply ℚ Lambda (FractionRing Lambda)]
    rfl
  have hcross : cellSchur S * cellSchur B * m₂ =
      MvPolynomial.C c * m₁ * cellSchur T * cellSchur A := by
    apply hinj
    simp only [map_mul]
    rw [← hcφ]
    field_simp at h
    linear_combination h
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.C_0, zero_mul, zero_mul, zero_mul] at hcross
    exact mul_ne_zero (mul_ne_zero hS0 hB0) hm₂ hcross
  have hCunit : IsUnit (MvPolynomial.C c : Lambda) :=
    (Ne.isUnit hc0).map MvPolynomial.C
  have hST : cellSchur S = cellSchur T := by
    rcases le_total (span T) (span S) with hle | hle
    · have hp : Prime (cellSchur S) := (irreducible_cellSchur hS).prime
      have hd : cellSchur S ∣ MvPolynomial.C c * m₁ * cellSchur T * cellSchur A :=
        ⟨cellSchur B * m₂, by rw [← hcross]; ring⟩
      have hd' : cellSchur S ∣ cellSchur T := by
        rcases hp.dvd_or_dvd hd with h1 | h1
        · rcases hp.dvd_or_dvd h1 with h2 | h2
          · rcases hp.dvd_or_dvd h2 with h3 | h3
            · exact absurd (isUnit_of_dvd_unit h3 hCunit) hp.not_isUnit
            · exact absurd h3 (not_dvd_lowLetters hS hvS hm₁ hm₁v)
          · exact h2
        · exact absurd h1 (not_dvd_of_span_lt hS hA hAspan)
      exact cellSchur_eq_of_associated' hS.1 hT.1
        ((irreducible_cellSchur hS).associated_of_dvd (irreducible_cellSchur hT) hd')
    · have hp : Prime (cellSchur T) := (irreducible_cellSchur hT).prime
      have hd : cellSchur T ∣ cellSchur S * cellSchur B * m₂ :=
        ⟨MvPolynomial.C c * m₁ * cellSchur A, by rw [hcross]; ring⟩
      have hd' : cellSchur T ∣ cellSchur S := by
        rcases hp.dvd_or_dvd hd with h1 | h1
        · rcases hp.dvd_or_dvd h1 with h2 | h2
          · exact h2
          · exact absurd h2 (not_dvd_of_span_lt hT hB hBspan)
        · exact absurd h1 (not_dvd_lowLetters hT hvT hm₂ hm₂v)
      exact (cellSchur_eq_of_associated' hT.1 hS.1
        ((irreducible_cellSchur hT).associated_of_dvd (irreducible_cellSchur hS) hd')).symm
  refine ⟨hST, ?_⟩
  rw [← hST] at hcross
  have := mul_left_cancel₀ hS0 (by linear_combination hcross :
    cellSchur S * (cellSchur B * m₂) = cellSchur S * (MvPolynomial.C c * (m₁ * cellSchur A)))
  exact this

end SkewRibbonRecognition
