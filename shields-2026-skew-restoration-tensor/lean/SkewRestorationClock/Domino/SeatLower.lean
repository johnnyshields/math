/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SeatLower.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SeatRow0

/-!
# `SeatMatch` from the lower triangularity of `A - Ã`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "Every positive log-heat derivative of `[z] log (ṽ/u)` vanishes in
the generic field: it is the first row of `1 + T` on this positive interval.  The coefficient has
weight one, so is zero."

In a `MixedContrast`, row `0` of `A - Ã` vanishes beyond the diagonal.  By `projConst_row0` the
log-variations `D_k log û_0` of the two strips agree for `1 ≤ k < p`.  On the subfield of the first
`p - 1` letters the weight derivation is the combination `Σ a_k D_k` of these variations
(`euler_eq_combD_of_mem`), so the two weights, minus the restored seats, agree: the seats coincide
(`seatMatch`), and with `signalInversion_of_seatMatch` the signal inversion holds for every mixed
contrast (`signalInversion`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix

/-- **The restored seats of the two strips of a mixed contrast coincide.** -/
theorem seatMatch : SeatMatch := by
  intro p r PF PG χ χ' S T hC
  have hp : 0 < p := by have := hC.p_gt; omega
  have hSc := SkewRestorationClock.Domino.IsPaddedInverse.constM hC.hS
  have hTc := SkewRestorationClock.Domino.IsPaddedInverse.constM hC.hT
  have hne : ∀ (U : AnyStrip LambdaField p jtSeries), coeff 0 U.û ≠ 0 := fun U => by
    rw [coeff_zero_eq_constantCoeff_apply]; exact U.û_const_ne hp
  have hfS := hne S
  have hfT := hne T
  have hmS := coeff_zero_mem_letterField hp S hSc
  have hmT := coeff_zero_mem_letterField hp T hTc
  have hwS := weight_coeff_zero hp S hSc
  have hwT := weight_coeff_zero hp T hTc
  have hrow : ∀ k ∈ Finset.Icc 1 (p - 1),
      Dv p k (coeff 0 S.û) * (coeff 0 S.û)⁻¹ = Dv p k (coeff 0 T.û) * (coeff 0 T.û)⁻¹ := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkp : k < p := by have := (Finset.mem_Icc.mp hk).2; omega
    have hlow := hC.lower ⟨0, hp⟩ ⟨k, hkp⟩ (Fin.lt_def.mpr (by simp; omega))
    rw [Matrix.sub_apply, sub_eq_zero] at hlow
    have hvar := Dv_isVariation (p := p) k hk1
    rw [projConst_row0 hp (Dv p k) ⟨k, hkp⟩ hvar S,
      projConst_row0 hp (Dv p k) ⟨k, hkp⟩ hvar T] at hlow
    rw [neg_inj] at hlow
    rw [mul_comm, hlow, mul_comm]
  -- the weight of each `û_0` is `Σ a_k c_k`
  have key : ∀ U : AnyStrip LambdaField p jtSeries, coeff 0 U.û ∈ letterField p →
      (∀ k ∈ Finset.Icc 1 (p - 1), Dv p k (coeff 0 U.û) * (coeff 0 U.û)⁻¹ =
        Dv p k (coeff 0 S.û) * (coeff 0 S.û)⁻¹) →
      eulerF (coeff 0 U.û) = coeff 0 U.û *
        ∑ k ∈ Finset.Icc 1 (p - 1), psum k * (Dv p k (coeff 0 S.û) * (coeff 0 S.û)⁻¹) := by
    intro U hmU hU
    rw [euler_eq_combD_of_mem hmU, combD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h0 := hne U
    rw [← hU k hk]
    field_simp
  have e1 := key S hmS (fun k _ => rfl)
  have e2 := key T hmT (fun k hk => (hrow k hk).symm)
  rw [hwS] at e1
  rw [hwT] at e2
  set W := ∑ k ∈ Finset.Icc 1 (p - 1), psum k * (Dv p k (coeff 0 S.û) * (coeff 0 S.û)⁻¹)
  have h1 : (((S.seat : Fin p) : ℕ) : LambdaField) = -W := by
    have : coeff 0 S.û * (((S.seat : Fin p) : ℕ) + W) = 0 := by linear_combination -e1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hfS
    · linear_combination h
  have h2 : (((T.seat : Fin p) : ℕ) : LambdaField) = -W := by
    have : coeff 0 T.û * (((T.seat : Fin p) : ℕ) + W) = 0 := by linear_combination -e2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hfT
    · linear_combination h
  have : (((S.seat : Fin p) : ℕ) : LambdaField) = (((T.seat : Fin p) : ℕ) : LambdaField) := by
    rw [h1, h2]
  exact Fin.ext (Nat.cast_injective this)

/-- **`SignalInversion` holds for every mixed contrast.** -/
theorem signalInversion : SignalInversion := signalInversion_of_seatMatch seatMatch

end SkewRestorationClock.Domino
