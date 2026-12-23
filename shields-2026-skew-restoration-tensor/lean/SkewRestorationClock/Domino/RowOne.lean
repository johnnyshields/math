/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/RowOne.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.UnitSignal
import SkewRestorationClock.Domino.SeatRow0

/-!
# Row `1` of the projection is the log-variation of `U_1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "Every positive log-heat derivative of `[z] log (ṽ/u)` vanishes in
the generic field: it is the first row of `1 + T` on this positive interval."

For a variation `D = D_k` the entry `(1, k)` of the `t = 0` projection of a strip is `-D (U_1)`
(`projConst_row1`).  In a mixed contrast, row `1` of `A - Ã` vanishes beyond the diagonal and has
diagonal `-κ` (`κ` the difference of the restored-output indicators), so
`D_k (U_1^S - U_1^T) = 0` for `1 < k < p` and `D_1 (U_1^S - U_1^T) = κ` (`rowOne_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix

variable {p : ℕ}

theorem coeff_one_mul {K : Type*} [CommRing K] (a b : PowerSeries K) :
    coeff 1 (a * b) = coeff 0 a * coeff 1 b + coeff 1 a * coeff 0 b := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ]
  simp

theorem derivation_inv (D : SkewRestorationClock.Ribbon.DerOn LambdaField) {x : LambdaField}
    (hx : x ≠ 0) : D x⁻¹ = -(x⁻¹ * x⁻¹ * D x) := by
  have := congrArg D (mul_inv_cancel₀ hx)
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero] at this
  calc D x⁻¹ = x⁻¹ * (x * D x⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
    _ = x⁻¹ * (-(x⁻¹ * D x)) := by rw [eq_neg_of_add_eq_zero_left this]
    _ = _ := by ring

theorem coeff_one_inv_mul_serD (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    {f : PowerSeries LambdaField} (hf : constantCoeff f ≠ 0) :
    coeff 1 (f⁻¹ * serD D f) = D (coeff 1 f * (coeff 0 f)⁻¹) := by
  have hf0 : coeff 0 f ≠ 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact hf
  have h0 : coeff 0 (f⁻¹) = (coeff 0 f)⁻¹ := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      coeff_zero_eq_constantCoeff_apply]
  have h1 : coeff 1 (f⁻¹) = -(coeff 1 f * (coeff 0 f)⁻¹ * (coeff 0 f)⁻¹) := by
    have := congrArg (coeff 1) (PowerSeries.inv_mul_cancel f hf)
    rw [coeff_one_mul, h0, coeff_one] at this
    simp only [one_ne_zero, if_false] at this
    have e : coeff 1 (f⁻¹) * coeff 0 f = -(coeff 1 f * (coeff 0 f)⁻¹) := by
      linear_combination this
    calc coeff 1 (f⁻¹) = (coeff 1 (f⁻¹) * coeff 0 f) * (coeff 0 f)⁻¹ := by field_simp
      _ = _ := by rw [e]; ring
  rw [coeff_one_mul, h0, h1, coeff_serD, coeff_serD]
  simp only [Derivation.leibniz, smul_eq_mul, derivation_inv D hf0]
  ring

theorem projConst_row1 (hp : 2 ≤ p) (D : SkewRestorationClock.Ribbon.DerOn LambdaField) (k : Fin p)
    (hvar : ∀ n, n < 2 * p → coeff n (serD D jtSeries) = coeff n (jtSeries * X ^ (k : ℕ)))
    (S : AnyStrip LambdaField p jtSeries) :
    projConst S ⟨1, by omega⟩ k = -D (coeff 1 S.U) := by
  have h := cyc_column_logvar D k hvar S.isCycSignal ⟨1, by omega⟩
  have e : projConst S ⟨1, by omega⟩ k =
      constantCoeff (cycProj S.L jtSeries S.û ⟨1, by omega⟩ k) := rfl
  rw [e, h]
  simp only [Fin.val_mk]
  rw [coeff_one_inv_mul_serD D (S.û_const_ne (by omega)), uone_eq hp S]

/-- **Row `1` of `A - Ã`.** -/
theorem rowOne_eq {r : ℕ} {PF PG : Profile (r + 1)} {χ χ' : Chart}
    {S T : AnyStrip LambdaField p jtSeries} (hC : MixedContrast PF PG χ χ' S T) :
    (∀ k : ℕ, 2 ≤ k → k < p → Dv p k (coeff 1 S.U) = Dv p k (coeff 1 T.U)) ∧
      Dv p 1 (coeff 1 S.U) - Dv p 1 (coeff 1 T.U) =
        ((if S.isInp then 0 else 1) - (if T.isInp then 0 else 1) : LambdaField) := by
  have hp : 2 ≤ p := by have := hC.p_gt; omega
  constructor
  · intro k hk2 hkp
    have hlow := hC.lower ⟨1, by omega⟩ ⟨k, hkp⟩ (Fin.lt_def.mpr (by simp; omega))
    rw [Matrix.sub_apply, projConst_row1 hp (Dv p k) ⟨k, hkp⟩ (Dv_isVariation k (by omega)) S,
      projConst_row1 hp (Dv p k) ⟨k, hkp⟩ (Dv_isVariation k (by omega)) T] at hlow
    linear_combination -hlow
  · have hd := hC.diag ⟨1, by omega⟩
    rw [Matrix.sub_apply, projConst_row1 hp (Dv p 1) ⟨1, by omega⟩ (Dv_isVariation 1 le_rfl) S,
      projConst_row1 hp (Dv p 1) ⟨1, by omega⟩ (Dv_isVariation 1 le_rfl) T] at hd
    simp only [Fin.val_mk, pow_one] at hd
    linear_combination -hd

end SkewRestorationClock.Domino
