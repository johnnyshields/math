/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Two weights at unequal monics

Formalizes the two identities of the paragraph «Two weights at unequal monics»
(`subsec:marker-tests` of `shields-2026-skew-existence-ayb.tex`).  With `Z_i = 1/χ_i` and
`⟨u⟩ = (Z_1 u_1 - Z_2 u_2)/(Z_1 - Z_2)`.
-/

namespace SkewExistenceAyb.EquationsEarly

variable {K : Type*} [Field K]

/-- The average `⟨u⟩` at the two weights `1/χ₁`, `1/χ₂`. -/
def weightAvg (χ₁ χ₂ u₁ u₂ : K) : K := (χ₁⁻¹ * u₁ - χ₂⁻¹ * u₂) / (χ₁⁻¹ - χ₂⁻¹)

/-- `⟨u v⟩ = ⟨u⟩ v_1 + u_2 ⟨v⟩ - u_2 v_1`. -/
theorem weightAvg_mul {χ₁ χ₂ : K} (h₁ : χ₁ ≠ 0) (h₂ : χ₂ ≠ 0) (h : χ₁ ≠ χ₂) (u₁ u₂ v₁ v₂ : K) :
    weightAvg χ₁ χ₂ (u₁ * v₁) (u₂ * v₂)
      = weightAvg χ₁ χ₂ u₁ u₂ * v₁ + u₂ * weightAvg χ₁ χ₂ v₁ v₂ - u₂ * v₁ := by
  have hz : χ₁⁻¹ - χ₂⁻¹ ≠ 0 := sub_ne_zero.2 fun e => h (inv_injective e)
  unfold weightAvg
  field_simp
  ring

/-- `⟨∂χ⟩ = ∂χ_1 - χ_1 ∂(χ_2 - χ_1)/(χ_2 - χ_1)` for any additive `∂`. -/
theorem weightAvg_deriv (D : K →+ K) {χ₁ χ₂ : K} (h₁ : χ₁ ≠ 0) (h₂ : χ₂ ≠ 0) (h : χ₁ ≠ χ₂) :
    weightAvg χ₁ χ₂ (D χ₁) (D χ₂) = D χ₁ - χ₁ * (D (χ₂ - χ₁) / (χ₂ - χ₁)) := by
  have hd : χ₂ - χ₁ ≠ 0 := sub_ne_zero.2 h.symm
  have hz : χ₁⁻¹ - χ₂⁻¹ ≠ 0 := sub_ne_zero.2 fun e => h (inv_injective e)
  unfold weightAvg
  rw [map_sub, div_eq_iff hz]
  field_simp
  ring

end SkewExistenceAyb.EquationsEarly
