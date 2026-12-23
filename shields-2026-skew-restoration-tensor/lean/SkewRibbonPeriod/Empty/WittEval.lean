-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/WittEval.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/WittEval.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/WittEval.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.WittCurrent

/-!
# Evaluating the endpoint current

Supports `prop:empty-exit` in `shields-2026-skew-ribbon-period.tex` (`app:empty`), the case
`μ = 1`: the annihilator `𝓛_s f = 0` is an identity over the fraction field of `Λ`; the contact
data live over the Hahn series field at `h_k = hr k`, `h_0 = ν`.  There is no ring homomorphism out
of the fraction field, so the identity is cleared of denominators with the adjugate: the endpoint
coframes are `(det)⁻¹` times polynomial coframes over `Λ`, and the current is `(det)⁻²` times the
polynomial `Pcur`.  For any ring homomorphism `e : Λ → K` into a field with `e (det) ≠ 0`, the
current built from `e`-images is `(e det)⁻²` times `e Pcur`; so `𝓛_s f = 0` gives the vanishing of
the evaluated current.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial Matrix Polynomial

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ) (s : ℕ)

/-- The adjugate numerator of `u = A⁻¹ b`. -/
noncomputable def adjU : Fin n → Lambda := (jtMatrix I C).adjugate *ᵥ (fun i => hh (I i))

/-- The adjugate numerator of `v = w A⁻¹`. -/
noncomputable def adjV : Fin n → Lambda := (fun j => hh (N - C j)) ᵥ* (jtMatrix I C).adjugate

/-- The polynomial right coframe, `det · R`. -/
noncomputable def Rt : Polynomial Lambda :=
  Polynomial.C (jtMatrix I C).det - ∑ j, Polynomial.C (adjU I C j) * Polynomial.X ^ (C j).toNat

/-- The polynomial left coframe, `det · L`. -/
noncomputable def Lt : Polynomial Lambda :=
  Polynomial.C (jtMatrix I C).det -
    ∑ i, Polynomial.C (adjV I C N i) * Polynomial.X ^ (N - I i).toNat

/-- The polynomial current, `det² ·` the endpoint current. -/
noncomputable def Pcur : Lambda :=
  ∑ k ∈ Finset.Icc 1 N.toNat, (((k : ℤ) - N : ℤ) : Lambda) * hh ((k : ℤ) - s) *
    (Rt I C * Lt I C N).coeff (N - (k : ℤ)).toNat

section Eval

variable {K : Type*} [Field K] (e : Lambda →+* K)

/-- `u` after evaluation. -/
noncomputable def evU : Fin n → K :=
  ((jtMatrix I C).map e)⁻¹ *ᵥ (fun i => e (hh (I i)))

/-- `v` after evaluation. -/
noncomputable def evV : Fin n → K :=
  (fun j => e (hh (N - C j))) ᵥ* ((jtMatrix I C).map e)⁻¹

/-- The evaluated right coframe. -/
noncomputable def evR : Polynomial K :=
  1 - ∑ j, Polynomial.C (evU I C e j) * Polynomial.X ^ (C j).toNat

/-- The evaluated left coframe. -/
noncomputable def evL : Polynomial K :=
  1 - ∑ i, Polynomial.C (evV I C N e i) * Polynomial.X ^ (N - I i).toNat

/-- The evaluated endpoint current. -/
noncomputable def evSum : K :=
  ∑ k ∈ Finset.Icc 1 N.toNat, (((k : ℤ) - N : ℤ) : K) * e (hh ((k : ℤ) - s)) *
    (evR I C e * evL I C N e).coeff (N - (k : ℤ)).toNat

theorem inv_map_eq (hd : e (jtMatrix I C).det ≠ 0) :
    ((jtMatrix I C).map e)⁻¹ = (e (jtMatrix I C).det)⁻¹ • ((jtMatrix I C).adjugate).map e := by
  have h1 : ((jtMatrix I C).map e).det = e (jtMatrix I C).det := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det e (jtMatrix I C)).symm
  have h2 : ((jtMatrix I C).map e).adjugate = ((jtMatrix I C).adjugate).map e := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_adjugate e (jtMatrix I C)).symm
  rw [Matrix.inv_def, h1, h2, Ring.inverse_eq_inv']

theorem evU_eq (hd : e (jtMatrix I C).det ≠ 0) (j : Fin n) :
    evU I C e j = (e (jtMatrix I C).det)⁻¹ * e (adjU I C j) := by
  unfold evU adjU
  rw [inv_map_eq I C e hd, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  have := RingHom.map_mulVec e ((jtMatrix I C).adjugate) (fun i => hh (I i)) j
  simp [Matrix.mulVec, dotProduct] at this ⊢

theorem evV_eq (hd : e (jtMatrix I C).det ≠ 0) (i : Fin n) :
    evV I C N e i = (e (jtMatrix I C).det)⁻¹ * e (adjV I C N i) := by
  unfold evV adjV
  rw [inv_map_eq I C e hd, Matrix.vecMul_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  simp [Matrix.vecMul, dotProduct, map_sum, map_mul]

theorem evR_eq (hd : e (jtMatrix I C).det ≠ 0) :
    evR I C e = Polynomial.C (e (jtMatrix I C).det)⁻¹ * (Rt I C).map e := by
  unfold evR Rt
  simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, mul_sub, Finset.mul_sum]
  rw [← Polynomial.C_mul, inv_mul_cancel₀ hd, Polynomial.C_1]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evU_eq I C e hd, Polynomial.C_mul]
  ring

theorem evL_eq (hd : e (jtMatrix I C).det ≠ 0) :
    evL I C N e = Polynomial.C (e (jtMatrix I C).det)⁻¹ * (Lt I C N).map e := by
  unfold evL Lt
  simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, mul_sub, Finset.mul_sum]
  rw [← Polynomial.C_mul, inv_mul_cancel₀ hd, Polynomial.C_1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evV_eq I C N e hd, Polynomial.C_mul]
  ring

/-- **The evaluated current is `(e det)⁻²` times `e Pcur`.** -/
theorem evSum_eq (hd : e (jtMatrix I C).det ≠ 0) :
    evSum I C N s e = ((e (jtMatrix I C).det)⁻¹) ^ 2 * e (Pcur I C N s) := by
  unfold evSum Pcur
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evR_eq I C e hd, evL_eq I C N e hd]
  have : Polynomial.C (e (jtMatrix I C).det)⁻¹ * (Rt I C).map e *
      (Polynomial.C (e (jtMatrix I C).det)⁻¹ * (Lt I C N).map e) =
      Polynomial.C (((e (jtMatrix I C).det)⁻¹) ^ 2) * ((Rt I C * Lt I C N).map e) := by
    rw [Polynomial.map_mul, Polynomial.C_pow]; ring
  rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_map]
  simp only [map_mul, map_intCast]
  ring

end Eval

theorem evSum_iota_eq (hs : 1 ≤ s) (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) : evSum I C N s iota = wittK N s (srcF I C N) := by
  rw [wittK_srcF_current I C N hs hκ hC hI]
  unfold evSum
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ((((k : ℤ) - N : ℤ) : ℚ) • iota (hh ((k : ℤ) - s))) =
      (((k : ℤ) - N : ℤ) : LamK) * iota (hh ((k : ℤ) - s)) := by
    rw [Algebra.smul_def]
    congr 1
    exact map_intCast (algebraMap ℚ LamK) _
  rw [this]
  rfl

/-- **Vanishing of the evaluated current.**  If `𝓛_s f_S = 0`, then for every ring homomorphism
`e : Λ → K` into a field with `e det ≠ 0` the evaluated current vanishes. -/
theorem evSum_eq_zero_of_witt {K : Type*} [Field K] (e : Lambda →+* K) {s : ℕ} (hs : 1 ≤ s)
    (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j) (hI : ∀ i, I i ≤ N)
    (hW : wittK N s (srcF I C N) = 0) (hd : e (jtMatrix I C).det ≠ 0) :
    evSum I C N s e = 0 := by
  have h1 := evSum_iota_eq I C N s hs hκ hC hI
  rw [hW] at h1
  have hdι : iota (jtMatrix I C).det ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hκ
  rw [evSum_eq I C N s iota hdι] at h1
  have h2 : iota (Pcur I C N s) = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.mp h) (inv_ne_zero hdι)
    · exact h
  have h3 : Pcur I C N s = 0 := (map_eq_zero_iff _ (IsFractionRing.injective Lambda LamK)).mp h2
  rw [evSum_eq I C N s e hd, h3, map_zero, mul_zero]

end SkewRibbonPeriod.Response
