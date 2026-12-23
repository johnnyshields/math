-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/WeightSeries.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/WeightSeries.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/WeightSeries.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC2Kind

/-!
# The weight grading of the responses

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` ("Its actual weight
`nr + s + δ - i`"), at the level of the alphabet.

A derivation `d` with `d h_m = m h_m` (the grading in which the letter `h_m` has weight `m`) is
extended to power series in `u` by `serDerW d r`, which also gives `u` the weight `-r`, so that the
series `ℋ_e(u) = ∑ h_{n r + e} u^n` has weight `e`.

* `serDerW`: the extended derivation; `coeff_serDerW`: its coefficients.
* `serDerW_respSeries`: `ℋ_e` has weight `e`.
* `serDerW_leftRecord`: the component `L_b` of the left record has weight `s - B₀ b`.
* `serDerW_thetaSeries`, `serDerW_lambdaSeries`: the residual `Θ_d` and the extended row record
  `Λ_b` have weight `s - d`, `s - b`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Weight

variable {K : Type*} [CommRing K] [Algebra ℚ K] {k : ℕ}

/-- The coefficientwise derivation twisted by `-r` times the degree in `u`. -/
noncomputable def serDerW (d : Derivation ℚ K K) (r : ℕ) : Derivation ℚ K⟦X⟧ K⟦X⟧ :=
  Derivation.mk'
    { toFun := fun f => PowerSeries.mk fun n => d (coeff n f) - ((r * n : ℕ) : K) * coeff n f
      map_add' := fun f g => by ext n; simp only [coeff_mk, map_add]; ring
      map_smul' := fun q f => by
        ext n
        simp only [coeff_mk, RingHom.id_apply, LinearMap.map_smul_of_tower]
        rw [d.map_smul, mul_smul_comm, smul_sub] }
    fun f g => by
      ext n
      simp only [smul_eq_mul]
      rw [mul_comm g]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, smul_eq_mul, map_add, coeff_mul,
        map_sum, Derivation.leibniz, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have : ((r * n : ℕ) : K) = ((r * p.1 : ℕ) : K) + ((r * p.2 : ℕ) : K) := by
        rw [← hp']; push_cast; ring
      rw [this]
      ring

@[simp]
theorem coeff_serDerW (d : Derivation ℚ K K) (r : ℕ) (f : K⟦X⟧) (n : ℕ) :
    coeff n (serDerW d r f) = d (coeff n f) - ((r * n : ℕ) : K) * coeff n f := by
  simp [serDerW]

theorem serDerW_X_pow (d : Derivation ℚ K K) (r q : ℕ) :
    serDerW d r ((X : K⟦X⟧) ^ q) = PowerSeries.C (-((r * q : ℕ) : K)) * X ^ q := by
  ext n
  rw [coeff_serDerW, coeff_X_pow, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · subst h; simp
  · simp

theorem serDerW_X_pow_mul (d : Derivation ℚ K K) (r q : ℕ) (f : K⟦X⟧) :
    serDerW d r ((X : K⟦X⟧) ^ q * f)
      = PowerSeries.C (-((r * q : ℕ) : K)) * (X ^ q * f) + X ^ q * serDerW d r f := by
  rw [Derivation.leibniz, serDerW_X_pow]
  simp only [smul_eq_mul]
  ring

/-- The weight-`w` series: `ℋ_e(u)` below. -/
theorem serDerW_respSeries (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = (m : K) * h m)
    (r : ℕ) (e : ℤ) :
    serDerW d r (respSeries h r e) = PowerSeries.C (e : K) * respSeries h r e := by
  ext n
  rw [coeff_serDerW, coeff_C_mul]
  simp only [respSeries, coeff_mk]
  rw [hE]
  push_cast
  ring

theorem derMatrix_fixedBlock_weight (d : Derivation ℚ K K) (h : ℤ → K)
    (hE : ∀ m, d (h m) = (m : K) * h m) (r : ℕ) (B₀ C₀ : Fin k → ℤ) :
    derMatrix (serDerW d r) (fixedBlock h r B₀ C₀)
      = Matrix.diagonal (fun b => PowerSeries.C ((B₀ b : ℤ) : K)) * fixedBlock h r B₀ C₀
        - fixedBlock h r B₀ C₀ * Matrix.diagonal (fun c => PowerSeries.C ((C₀ c : ℤ) : K)) := by
  ext b c
  simp only [derMatrix, Matrix.map_apply, fixedBlock, Matrix.of_apply, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, serDerW_respSeries d h hE r]
  push_cast
  rw [map_sub]
  ring

/-- **The left record has weight `s - B₀ b`.** -/
theorem serDerW_leftRecord (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = (m : K) * h m)
    (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : Fin k) :
    serDerW d r (leftRecord h r s B₀ C₀ b)
      = PowerSeries.C ((s - B₀ b : ℤ) : K) * leftRecord h r s B₀ C₀ b := by
  set D := fixedBlock h r B₀ C₀ with hDdef
  set Bm : Matrix (Fin k) (Fin k) K⟦X⟧ := Matrix.diagonal (fun b => PowerSeries.C ((B₀ b : ℤ) : K))
  set Cm : Matrix (Fin k) (Fin k) K⟦X⟧ := Matrix.diagonal (fun c => PowerSeries.C ((C₀ c : ℤ) : K))
  have hinv : derMatrix (serDerW d r) D⁻¹ = -(D⁻¹ * Bm) + Cm * D⁻¹ := by
    rw [derivation_inv _ D hD, derMatrix_fixedBlock_weight d h hE r B₀ C₀]
    have h1 : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD
    have h2 : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD
    have : D⁻¹ * (Bm * D - D * Cm) * D⁻¹ = D⁻¹ * Bm - Cm * D⁻¹ := by
      calc D⁻¹ * (Bm * D - D * Cm) * D⁻¹
          = D⁻¹ * Bm * (D * D⁻¹) - (D⁻¹ * D) * Cm * D⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = D⁻¹ * Bm - Cm * D⁻¹ := by rw [h1, h2]; simp
    rw [this]; abel
  have hρ : ∀ c, serDerW d r (respSeries h r (s - C₀ c))
      = PowerSeries.C ((s - C₀ c : ℤ) : K) * respSeries h r (s - C₀ c) :=
    fun c => serDerW_respSeries d h hE r _
  have hent : ∀ c, serDerW d r (D⁻¹ c b)
      = PowerSeries.C ((C₀ c : ℤ) : K) * D⁻¹ c b - D⁻¹ c b * PowerSeries.C ((B₀ b : ℤ) : K) := by
    intro c
    have := congrFun (congrFun hinv c) b
    simp only [derMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.neg_apply, Cm, Bm,
      Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    rw [this]; ring
  unfold leftRecord
  rw [← hDdef]
  simp only [Matrix.vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, hρ, hent]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  rw [map_sub, map_sub]
  ring

/-- **The residual `Θ_x` has weight `s - x`.** -/
theorem serDerW_thetaSeries (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = (m : K) * h m)
    (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (x : ℤ) :
    serDerW d r (thetaSeries h r s B₀ C₀ x)
      = PowerSeries.C ((s - x : ℤ) : K) * thetaSeries h r s B₀ C₀ x := by
  unfold thetaSeries
  simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul,
    serDerW_leftRecord d h hE r s B₀ C₀ hD, serDerW_respSeries d h hE]
  rw [show ∑ b, (leftRecord h r s B₀ C₀ b * (PowerSeries.C ((B₀ b - x : ℤ) : K) *
      respSeries h r (B₀ b - x)) + respSeries h r (B₀ b - x) *
      (PowerSeries.C ((s - B₀ b : ℤ) : K) * leftRecord h r s B₀ C₀ b))
      = ∑ b, PowerSeries.C ((s - x : ℤ) : K) *
        (leftRecord h r s B₀ C₀ b * respSeries h r (B₀ b - x)) from
    Finset.sum_congr rfl fun b _ => by
      have : ((s - x : ℤ) : K) = ((B₀ b - x : ℤ) : K) + ((s - B₀ b : ℤ) : K) := by
        push_cast; ring
      rw [this, map_add]; ring]
  rw [mul_sub, Finset.mul_sum]

/-- **The row record at a value has weight `s - β`.** -/
theorem serDerW_rowRecordAt (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = (m : K) * h m)
    (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (β : ℤ) :
    serDerW d r (rowRecordAt h r s B₀ C₀ β)
      = PowerSeries.C ((s - β : ℤ) : K) * rowRecordAt h r s B₀ C₀ β := by
  classical
  unfold rowRecordAt
  by_cases hβ : ∃ b, B₀ b = β
  · rw [dif_pos hβ, serDerW_leftRecord d h hE r s B₀ C₀ hD, hβ.choose_spec]
  · rw [dif_neg hβ]; simp

/-- **The extended row record `Λ_b` has weight `s - b`.** -/
theorem serDerW_lambdaSeries (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = (m : K) * h m)
    (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : ℤ) :
    serDerW d r (lambdaSeries h r s B₀ C₀ b)
      = PowerSeries.C ((s - b : ℤ) : K) * lambdaSeries h r s B₀ C₀ b := by
  unfold lambdaSeries
  split_ifs with hb
  · simp
  · rw [serDerW_X_pow_mul]
    have hb0 : (((b / (r : ℤ)).toNat : ℕ) : ℤ) = b / (r : ℤ) := by
      apply Int.toNat_of_nonneg
      rcases Nat.eq_zero_or_pos r with hr | hr
      · simp [hr]
      · exact Int.ediv_nonneg (by omega) (by exact_mod_cast hr.le)
    have hbe : (r : ℤ) * (b / (r : ℤ)) + b % (r : ℤ) = b := Int.mul_ediv_add_emod b r
    have hw : serDerW d r (lambdaBase h r s B₀ C₀ (b % (r : ℤ)))
        = PowerSeries.C ((s - b % (r : ℤ) : ℤ) : K) * lambdaBase h r s B₀ C₀ (b % (r : ℤ)) := by
      unfold lambdaBase
      split_ifs with hs
      · rw [Derivation.map_neg, Derivation.map_one_eq_zero, hs]; simp
      · exact serDerW_rowRecordAt d h hE r s B₀ C₀ hD _
    rw [hw]
    have hc : ((s - b : ℤ) : K) = -((r * (b / (r : ℤ)).toNat : ℕ) : K) + ((s - b % (r : ℤ) : ℤ) : K) := by
      have : (s - b : ℤ) = -((r * (b / (r : ℤ)).toNat : ℕ) : ℤ) + (s - b % (r : ℤ)) := by
        push_cast; rw [hb0]; linarith
      rw [this]; push_cast; ring
    rw [hc, map_add]
    ring

/-- **The response of either kind has weight `s - (i - δ)`.** -/
theorem serDerW_kindF (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = (m : K) * h m)
    (κ : Bool) (r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (i : ℤ) :
    serDerW d r (kindF κ h r s δ B₀ C₀ i)
      = PowerSeries.C ((s - (i - δ) : ℤ) : K) * kindF κ h r s δ B₀ C₀ i := by
  cases κ
  · simp only [kindF, Bool.false_eq_true, ite_false, ordinaryFG]
    exact serDerW_thetaSeries d h hE r s B₀ C₀ hD _
  · simp only [kindF, ite_true, ordinaryFP]
    exact serDerW_lambdaSeries d h hE r s B₀ C₀ hD _

end Weight

end SkewRibbonRecognition.Comparison
