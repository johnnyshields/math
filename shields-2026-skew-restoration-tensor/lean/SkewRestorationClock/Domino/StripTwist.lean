/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/StripTwist.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.GoodMatrix
import SkewRestorationClock.Domino.PaddedEval
import SkewRestorationClock.Domino.HeatTwistField

/-!
# The projection of a strip is twisted and evaluable

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): the projection `A = M_{1/u} L M_{𝓗u}` of a strip has entries
homogeneous of the weight `i - j` and evaluable at `𝓗 = exp z`.

The finite strip signal `U = 1 - L_fin 𝓗` has homogeneous evaluable coefficients
(`goodSeries_unitU`) and constant term `1`.  The cyclic projection depends on the normalized signal only through its
first `p` coefficients, which are a nonzero multiple of those of `U`; hence it equals
`M_{1/U} L M_{𝓗U}` (`projA_eq`), a product of good matrices (`projA_good`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries Finset

variable {p : ℕ}

theorem isPaddedInverse_univ {n : ℕ} {X Y : Matrix (Fin n) (Fin n) LambdaField}
    (h1 : X * Y = 1) (h2 : Y * X = 1) : IsPaddedInverse X Y Finset.univ Finset.univ := by
  refine ⟨fun c hc => absurd (Finset.mem_univ c) hc, fun c i hi => absurd (Finset.mem_univ i) hi,
    fun c _ c' _ => ?_, fun i _ i' _ => ?_⟩
  · have := congrFun (congrFun h2 c) c'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  · have := congrFun (congrFun h1 i) i'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this

/-- The inverse of a good matrix with unit diagonal and lower triangular is good. -/
theorem good_inv_of_lower {n : ℕ} {X Y : Matrix (Fin n) (Fin n) LambdaField} (hX : Good X)
    (h1 : X * Y = 1) (h2 : Y * X = 1) (hlow : IsLower X) (hdiag : ∀ i, X i i = 1) : Good Y := by
  refine ⟨SkewRestorationClock.Domino.IsPaddedInverse.twisted hX.1 (isPaddedInverse_univ h1 h2),
    fun u v => ?_⟩
  choose r hr using hX.2
  have hdiagq : ∀ i, r i i = 1 := fun i => by
    have := (hr i i).unique (by rw [hdiag i]; exact Evaluates.one); exact this
  have hlowq : ∀ i j : Fin n, i < j → r i j = 0 := fun i j hij => by
    have := (hr i j).unique (by rw [hlow i j hij]; exact Evaluates.zero); exact this
  set Nq : Matrix (Fin n) (Fin n) ℚ := Matrix.of r with hNq
  have hdet : Nq.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular Nq (fun i j hij => hlowq i j hij)]
    simp [hNq, hdiagq]
  exact ⟨_, Evaluates.inverse_entry (Nq := Nq) (fun i j => hr i j) hdet h1 u v⟩

theorem coeff_unitU_of_lt {m : ℕ} (Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) {k : ℕ}
    (hk : k < m + 1) :
    coeff k (unitU m Lf jtSeries) =
      (if k = 0 then 1 else 0) - ∑ j : Fin (m + 1), Lf ⟨k, hk⟩ j * coeff (j : ℕ) jtSeries := by
  unfold unitU
  rw [map_sub, coeff_one, coeff_ofVec_of_lt _ hk]
  simp [Matrix.mulVec, dotProduct, coeffVec]

theorem coeff_unitU_of_ge {m : ℕ} (Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) {k : ℕ}
    (hk : ¬ k < m + 1) : coeff k (unitU m Lf jtSeries) = 0 := by
  unfold unitU
  rw [map_sub, coeff_one, coeff_ofVec_of_not_lt _ hk, if_neg (by omega), sub_zero]

theorem goodSeries_unitU {m : ℕ} {Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {Cf If : Finset (Fin (m + 1))} (hLf : IsPaddedInverse (mulMat m jtSeries) Lf Cf If) :
    GoodSeries (unitU m Lf jtSeries) := by
  have hM : ∀ i c : Fin (m + 1), mulMat m jtSeries i c =
      if (c : ℕ) ≤ i then coeff ((i : ℕ) - c) jtSeries else 0 := fun i c => rfl
  have hMg : Good (mulMat m jtSeries) := good_of_toeplitz goodSeries_jt hM
  have hLtw : IsTwisted Lf := SkewRestorationClock.Domino.IsPaddedInverse.twisted hMg.1 hLf
  intro k
  by_cases hk : k < m + 1
  · rw [coeff_unitU_of_lt Lf hk]
    constructor
    · rw [map_sub, map_sum, mul_sub, mul_sum]
      congr 1
      · by_cases h0 : k = 0
        · subst h0; simp
        · simp [h0]
      · refine sum_congr rfl fun j _ => ?_
        rw [map_mul, hLtw ⟨k, hk⟩ j, (goodSeries_jt (j : ℕ)).1]
        calc (-1 : LambdaField) ^ (((⟨k, hk⟩ : Fin (m + 1)) : ℕ) + j) * Lf ⟨k, hk⟩ j *
              ((-1) ^ (j : ℕ) * coeff (j : ℕ) jtSeries)
            = (-1) ^ k * ((-1) ^ (j : ℕ) * (-1) ^ (j : ℕ)) *
                (Lf ⟨k, hk⟩ j * coeff (j : ℕ) jtSeries) := by
              simp only [pow_add]; ring
          _ = _ := by rw [negOne_pow_mul_self, mul_one]
    · have h1 : Evaluates (if k = 0 then (1 : LambdaField) else 0) (if k = 0 then 1 else 0) := by
        by_cases h0 : k = 0
        · simpa [h0] using Evaluates.one
        · simpa [h0] using Evaluates.zero
      have h2 : ∀ j : Fin (m + 1), ∃ r, Evaluates (Lf ⟨k, hk⟩ j * coeff (j : ℕ) jtSeries) r :=
        fun j => by
          obtain ⟨r, hr⟩ := paddedInverse_evaluable hLf hM ⟨k, hk⟩ j
          exact ⟨_, hr.mul (evaluates_jtSeries_coeff (j : ℕ))⟩
      choose g hg using h2
      exact ⟨_, h1.sub (Evaluates.sum _ fun j _ => hg j)⟩
  · rw [coeff_unitU_of_ge Lf hk]
    exact ⟨by simp, 0, Evaluates.zero⟩

theorem constantCoeff_unitU {m : ℕ} {Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {Cf If : Finset (Fin (m + 1))} (hLf : IsPaddedInverse (mulMat m jtSeries) Lf Cf If)
    (h0 : (0 : Fin (m + 1)) ∉ Cf) : constantCoeff (unitU m Lf jtSeries) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_unitU_of_lt Lf (Nat.succ_pos m)]
  simp [hLf.row_eq_zero 0 h0]

/-- **The projection of a strip is good.** -/
theorem projA_good {m : ℕ} {Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {Cf If : Finset (Fin (m + 1))} (hLf : IsPaddedInverse (mulMat m jtSeries) Lf Cf If)
    (h0 : (0 : Fin (m + 1)) ∉ Cf) {L : Matrix (Fin p) (Fin p) (PowerSeries LambdaField)}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p jtSeries) L C I)
    {û : PowerSeries LambdaField} {a : LambdaField} (ha : a ≠ 0)
    (hU : ∀ k, k < p → coeff k (unitU m Lf jtSeries) = a * coeff k û)
    (hû : constantCoeff û ≠ 0) :
    Good (toep p û⁻¹ * constM L * toep p (jtSeries * û)) := by
  set U := unitU m Lf jtSeries with hUdef
  have hU1 : constantCoeff U = 1 := constantCoeff_unitU hLf h0
  have hUg : GoodSeries U := goodSeries_unitU hLf
  have hUne : constantCoeff U ≠ 0 := by rw [hU1]; exact one_ne_zero
  have hũ : toep p û = a⁻¹ • toep p U := by
    have : toep p û = toep p (PowerSeries.C a⁻¹ * U) := toep_congr fun k hk => by
      rw [coeff_C_mul, hU k hk, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    rw [this, toep_mul, toep_C, Matrix.smul_mul, Matrix.one_mul]
  have hX : toep p U * toep p (U⁻¹) = 1 := by
    rw [← toep_mul, PowerSeries.mul_inv_cancel _ hUne, toep_one]
  have hY : toep p (U⁻¹) * toep p U = 1 := by
    rw [← toep_mul, PowerSeries.inv_mul_cancel _ hUne, toep_one]
  have hP : toep p û⁻¹ = a • toep p (U⁻¹) := by
    have h1 : toep p û⁻¹ * toep p û = 1 := by
      rw [← toep_mul, PowerSeries.inv_mul_cancel _ hû, toep_one]
    rw [hũ, Matrix.mul_smul] at h1
    have hPX : toep p û⁻¹ * toep p U = a • (1 : Matrix (Fin p) (Fin p) LambdaField) := by
      have := congrArg (fun M => a • M) h1
      simpa [smul_smul, ha] using this
    calc toep p û⁻¹ = toep p û⁻¹ * (toep p U * toep p (U⁻¹)) := by rw [hX, Matrix.mul_one]
      _ = (toep p û⁻¹ * toep p U) * toep p (U⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = a • toep p (U⁻¹) := by rw [hPX, Matrix.smul_mul, Matrix.one_mul]
  have hV : toep p (jtSeries * û) = a⁻¹ • (toep p jtSeries * toep p U) := by
    rw [toep_mul, hũ, Matrix.mul_smul]
  have hAeq : toep p û⁻¹ * constM L * toep p (jtSeries * û) =
      toep p (U⁻¹) * constM L * (toep p jtSeries * toep p U) := by
    rw [hP, hV]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [hAeq]
  have hXg : Good (toep p U) := toep_good hUg
  have hJg : Good (toep p jtSeries) := toep_good goodSeries_jt
  have hYg : Good (toep p (U⁻¹)) := by
    refine good_inv_of_lower hXg hX hY (isLower_constM_phaseMat U) (fun i => ?_)
    rw [toep, constM_phaseMat_diag, hU1]
  have hL0 : Good (constM L) := by
    have hM := SkewRestorationClock.Domino.IsPaddedInverse.constM hL
    refine ⟨SkewRestorationClock.Domino.IsPaddedInverse.twisted (toep_good goodSeries_jt).1 hM,
      fun c i => ?_⟩
    exact paddedInverse_evaluable hM (fun i c => by rw [constM_phaseMat]) c i
  exact (hYg.mul hL0).mul (hJg.mul hXg)

end SkewRestorationClock.Domino
