/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/UOne.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.RowOne
import SkewRestorationClock.Domino.SeatLower
import SkewRestorationClock.Domino.HeatTwistField

/-!
# `u₁ = 0` at `exp z` for the output-restoring strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "Every positive log-heat derivative of `[z] log (ṽ/u)` vanishes in
the generic field ... The coefficient has weight one, so is zero.  At `exp z` this gives `u₁ = 0`."

Let `U^X` be the finite signal of a strip `X`.  In a mixed contrast:

* `uone_sub`: `U^S_1 - U^T_1 = κ h_1`, with `κ = [S out] - [T out]`: the difference lies in the
  subfield of the first `p - 1` letters, has weight one, and its variations are given by row `1` of
  `A - Ã`; the weight derivation is `Σ a_k D_k` there, so the difference is `κ a_1 = κ h_1`.
* `uone_inversion`: `U^T_1 = ι(U^S_1) - h_1` (signal inversion).
* `uone_inv_fixed`: `ι(U^O_1) = U^O_1` for the output strip `O`.
* `uone_eval_zero`: `U^O_1` evaluates to `0` at `exp z`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix

variable {p : ℕ}

theorem coeff_mem_letterField (S : AnyStrip LambdaField p jtSeries) {C I : Finset (Fin p)}
    (hSc : IsPaddedInverse (constM (phaseMat p jtSeries)) (constM S.L) C I) {n : ℕ} (hn : n < p) :
    coeff n S.û ∈ letterField p := by
  have hL : ∀ c i, constM S.L c i ∈ letterField p :=
    paddedInverse_mem hSc (letterField p) (fun i c => mem_letterField_toep i c)
  cases S with
  | inp S =>
    change coeff n S.û ∈ letterField p
    have : coeff n S.û = (Pi.single S.s 1 - constM S.L *ᵥ (toep p jtSeries *ᵥ Pi.single S.s 1) :
        Fin p → LambdaField) ⟨n, hn⟩ := congrFun (vecOf_cycSig S.L S.s) ⟨n, hn⟩
    rw [this, Pi.sub_apply]
    refine Subfield.sub_mem _ (single_mem _ _ _) (mulVec_mem hL (fun j => ?_) _)
    exact mulVec_mem (fun i c => mem_letterField_toep i c) (fun l => single_mem _ _ _) j
  | out S =>
    change coeff n S.û ∈ letterField p
    have : coeff n S.û = (constM S.L *ᵥ Pi.single S.r 1 : Fin p → LambdaField) ⟨n, hn⟩ :=
      congrFun (vecOf_cycSigOut S.L S.r) ⟨n, hn⟩
    rw [this]
    exact mulVec_mem hL (fun j => single_mem _ _ _) _

theorem uone_mem_letterField (hp : 2 ≤ p) (S : AnyStrip LambdaField p jtSeries)
    {C I : Finset (Fin p)}
    (hSc : IsPaddedInverse (constM (phaseMat p jtSeries)) (constM S.L) C I) :
    coeff 1 S.U ∈ letterField p := by
  rw [← uone_eq hp S]
  exact Subfield.mul_mem _ (coeff_mem_letterField S hSc (by omega))
    (Subfield.inv_mem _ (coeff_mem_letterField S hSc (by omega)))

theorem psum_one : psum 1 = coeff 1 (jtSeries : PowerSeries LambdaField) := by
  have h0 : coeff 0 ((jtSeries : PowerSeries LambdaField)⁻¹) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, constantCoeff_jtSeries]
    simp
  rw [psum, powerSumSeries, coeff_one_mul, h0, coeff_mk, coeff_mk]
  simp

/-- **`U^S_1 - U^T_1 = κ h_1`.** -/
theorem uone_sub {r : ℕ} {PF PG : Profile (r + 1)} {χ χ' : Chart}
    {S T : AnyStrip LambdaField p jtSeries} (hC : MixedContrast PF PG χ χ' S T) :
    coeff 1 S.U - coeff 1 T.U =
      ((if S.isInp then 0 else 1) - (if T.isInp then 0 else 1) : LambdaField) *
        coeff 1 (jtSeries : PowerSeries LambdaField) := by
  have hp : 2 ≤ p := by have := hC.p_gt; omega
  have hSc := SkewRestorationClock.Domino.IsPaddedInverse.constM hC.hS
  have hTc := SkewRestorationClock.Domino.IsPaddedInverse.constM hC.hT
  obtain ⟨hk2, hk1⟩ := rowOne_eq hC
  set h := coeff 1 S.U - coeff 1 T.U with hh
  have hmem : h ∈ letterField p :=
    Subfield.sub_mem _ (uone_mem_letterField hp S hSc) (uone_mem_letterField hp T hTc)
  have hE : eulerF h = h := by
    rw [hh, map_sub, eulerF_coeff_anyU hp S (by omega), eulerF_coeff_anyU hp T (by omega)]
    simp
  have hD : ∀ k ∈ Finset.Icc 1 (p - 1), Dv p k h =
      if k = 1 then ((if S.isInp then 0 else 1) - (if T.isInp then 0 else 1) : LambdaField)
        else 0 := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    by_cases h1 : k = 1
    · subst h1; simpa [hh, map_sub] using hk1
    · rw [if_neg h1, hh, map_sub, hk2 k (by omega) (by omega), sub_self]
  have hcomb := euler_eq_combD_of_mem hmem
  rw [hE, combD, Finset.sum_congr rfl (fun k hk => by rw [hD k hk])] at hcomb
  rw [Finset.sum_eq_single 1] at hcomb
  · rw [if_pos rfl, psum_one] at hcomb
    rw [hcomb]; ring
  · intro k _ hk1'
    rw [if_neg hk1', mul_zero]
  · intro hn
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hn

theorem invertHeatField_invertHeatField (x : LambdaField) :
    invertHeatField (invertHeatField x) = x := by
  have : invertHeatField.comp invertHeatField = RingHom.id LambdaField := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors Lambda) (RingHom.ext fun a => ?_)
    simp [invertHeatField_algebraMap, invertHeat_invertHeat]
  exact congrArg (fun g : LambdaField →+* LambdaField => g x) this

theorem invertHeatField_coeff_one :
    invertHeatField (coeff 1 (jtSeries : PowerSeries LambdaField)) =
      -coeff 1 (jtSeries : PowerSeries LambdaField) := by
  have h := congrArg (coeff 1) map_jtSeries
  rw [coeff_map] at h
  rw [h]
  have h0 : coeff 0 ((jtSeries : PowerSeries LambdaField)⁻¹) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, constantCoeff_jtSeries]
    simp
  have hH : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
    simp [constantCoeff_jtSeries]
  have := congrArg (coeff 1) (PowerSeries.inv_mul_cancel (jtSeries : PowerSeries LambdaField) hH)
  rw [coeff_one_mul, h0, coeff_one] at this
  have hj0 : coeff 0 (jtSeries : PowerSeries LambdaField) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_jtSeries]
  rw [hj0] at this
  simp only [one_ne_zero, if_false] at this
  linear_combination this

/-- **`U^T_1 = ι(U^S_1) - h_1`.** -/
theorem uone_inversion {r : ℕ} {PF PG : Profile (r + 1)} {χ χ' : Chart}
    {S T : AnyStrip LambdaField p jtSeries} (hC : MixedContrast PF PG χ χ' S T) :
    coeff 1 T.U = invertHeatField (coeff 1 S.U) - coeff 1 (jtSeries : PowerSeries LambdaField) := by
  have hp : 2 ≤ p := by have := hC.p_gt; omega
  obtain ⟨c, hc, hcoef⟩ := signalInversion p r PF PG χ χ' S T hC
  have hj0 : coeff 0 (jtSeries : PowerSeries LambdaField) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_jtSeries]
  have hu0 := S.û_const_ne (by omega)
  rw [← coeff_zero_eq_constantCoeff_apply] at hu0
  have hT0 := T.û_const_ne (by omega)
  rw [← coeff_zero_eq_constantCoeff_apply] at hT0
  have v0 : coeff 0 (jtSeries * S.û) = coeff 0 S.û := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_jtSeries, one_mul,
      ← coeff_zero_eq_constantCoeff_apply]
  have v1 : coeff 1 (jtSeries * S.û) =
      coeff 1 S.û + coeff 1 (jtSeries : PowerSeries LambdaField) * coeff 0 S.û := by
    rw [coeff_one_mul, hj0, one_mul]
  have t0 := hcoef 0 (by omega)
  have t1 := hcoef 1 (by omega)
  rw [v0] at t0
  rw [v1] at t1
  have hι0 : invertHeatField (coeff 0 S.û) ≠ 0 := by
    intro h; exact hu0 ((map_eq_zero_iff _ invertHeatField.injective).mp h)
  rw [← uone_eq hp T, ← uone_eq hp S, t0, t1]
  have : coeff 1 S.û + coeff 1 (jtSeries : PowerSeries LambdaField) * coeff 0 S.û =
      (coeff 1 S.û * (coeff 0 S.û)⁻¹ + coeff 1 (jtSeries : PowerSeries LambdaField)) *
        coeff 0 S.û := by field_simp
  rw [this, map_mul, map_add, invertHeatField_coeff_one]
  have hc' : c * invertHeatField (coeff 0 S.û) ≠ 0 := mul_ne_zero hc hι0
  rw [map_mul, map_inv₀]
  field_simp
  ring

/-- **`ι(U^O_1) = U^O_1` for the output strip.** -/
theorem uone_inv_fixed {r : ℕ} {PF PG : Profile (r + 1)} {χ χ' : Chart}
    {S T : AnyStrip LambdaField p jtSeries} (hC : MixedContrast PF PG χ χ' S T) :
    (S.isInp = false → invertHeatField (coeff 1 S.U) = coeff 1 S.U) ∧
      (T.isInp = false → invertHeatField (coeff 1 T.U) = coeff 1 T.U) := by
  have hsub := uone_sub hC
  have hinv := uone_inversion hC
  have hk := hC.kinds_ne
  constructor
  · intro hS
    have hT : T.isInp = true := by
      cases hT' : T.isInp <;> simp_all
    rw [hS, hT] at hsub
    simp only [Bool.false_eq_true, if_false, if_true] at hsub
    linear_combination -(hsub + hinv)
  · intro hT
    have hS : S.isInp = true := by
      cases hS' : S.isInp <;> simp_all
    rw [hS, hT] at hsub
    simp only [Bool.false_eq_true, if_false, if_true] at hsub
    have h2 := congrArg invertHeatField hinv
    rw [map_sub, invertHeatField_invertHeatField, invertHeatField_coeff_one] at h2
    linear_combination h2 + hsub

/-- **`u₁ = 0` at `exp z`** for a strip whose input is not restored. -/
theorem uone_eval_zero {r : ℕ} {PF PG : Profile (r + 1)} {χ χ' : Chart}
    {S T : AnyStrip LambdaField p jtSeries} (hC : MixedContrast PF PG χ χ' S T) :
    (S.isInp = false → Evaluates (coeff 1 S.U) 0) ∧
      (T.isInp = false → Evaluates (coeff 1 T.U) 0) := by
  have hfix := uone_inv_fixed hC
  have key : ∀ X : AnyStrip LambdaField p jtSeries, invertHeatField (coeff 1 X.U) = coeff 1 X.U →
      Evaluates (coeff 1 X.U) 0 := by
    intro X hX
    obtain ⟨hσ, r', hr⟩ := goodSeries_anyU X 1
    have h2 := hr.invertHeat_of_twist 1 hσ
    rw [hX] at h2
    have := hr.unique h2
    have hr0 : r' = 0 := by linarith
    rw [hr0] at hr
    exact hr
  exact ⟨fun h => key S (hfix.1 h), fun h => key T (hfix.2 h)⟩

end SkewRestorationClock.Domino
