-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/NuOrder.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/NuOrder.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/NuOrder.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Orders in `ν⁻¹` and the inverse of `νI + E`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`) and section "The complete scalar and its second channel" (`sec:response`),
the expansion at `ν = ∞` of rational functions of `ν` used in `lem:boolean` and
`lem:first-response`.

Expansions in `ν` at infinity are Laurent series in `t = ν⁻¹` over a field `K`.  `Small s x` says
`x = O(ν^{-s})`.  For a constant matrix `E`, the matrix `νI + E` is invertible with inverse
`ν⁻¹ I + O(ν⁻²)`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open HahnSeries PowerSeries

variable {K : Type*} [Field K]

/-- `x = O(ν^{-s})`: the coefficients of `t^j = ν^{-j}` vanish for `j < s`. -/
def Small (s : ℤ) (x : HahnSeries ℤ K) : Prop := ∀ j : ℤ, j < s → x.coeff j = 0

theorem Small.zero (s : ℤ) : Small s (0 : HahnSeries ℤ K) := fun _ _ => by simp

theorem Small.add {s : ℤ} {x y : HahnSeries ℤ K} (hx : Small s x) (hy : Small s y) :
    Small s (x + y) := fun j hj => by rw [coeff_add, hx j hj, hy j hj, add_zero]

theorem Small.neg {s : ℤ} {x : HahnSeries ℤ K} (hx : Small s x) : Small s (-x) := fun j hj => by
  rw [coeff_neg, hx j hj, neg_zero]

theorem Small.sub {s : ℤ} {x y : HahnSeries ℤ K} (hx : Small s x) (hy : Small s y) :
    Small s (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem Small.mono {s s' : ℤ} {x : HahnSeries ℤ K} (hx : Small s x) (h : s' ≤ s) : Small s' x :=
  fun j hj => hx j (lt_of_lt_of_le hj h)

theorem small_iff {s : ℤ} {x : HahnSeries ℤ K} : Small s x ↔ (s : WithTop ℤ) ≤ x.orderTop :=
  ⟨fun h => le_orderTop_iff_forall.mpr fun j hj => h j (by exact_mod_cast hj),
    fun h j hj => le_orderTop_iff_forall.mp h j (by exact_mod_cast hj)⟩

theorem Small.mul {a b : ℤ} {x y : HahnSeries ℤ K} (hx : Small a x) (hy : Small b y) :
    Small (a + b) (x * y) := by
  rw [small_iff] at *
  calc ((a + b : ℤ) : WithTop ℤ) = (a : WithTop ℤ) + (b : WithTop ℤ) := by push_cast; rfl
    _ ≤ x.orderTop + y.orderTop := add_le_add hx hy
    _ ≤ (x * y).orderTop := orderTop_add_le_mul

/-- `ν⁻¹`. -/
noncomputable def tinv : HahnSeries ℤ K := single 1 1

/-- `ν`. -/
noncomputable def nuS : HahnSeries ℤ K := single (-1) 1

theorem nuS_mul_tinv : (nuS : HahnSeries ℤ K) * tinv = 1 := by
  unfold nuS tinv
  rw [single_mul_single]; simp

theorem small_tinv : Small 1 (tinv : HahnSeries ℤ K) := fun j hj => by
  unfold tinv; rw [coeff_single, if_neg (by omega)]

/-- A power series is `O(1)` as a Laurent series. -/
theorem small_coe (p : PowerSeries K) : Small 0 ((p : LaurentSeries K) : HahnSeries ℤ K) :=
  fun j hj => by rw [PowerSeries.coeff_coe, if_pos hj]

/-- A power series with zero constant coefficient is `O(ν⁻¹)`. -/
theorem small_coe_of_constantCoeff {p : PowerSeries K} (h : constantCoeff p = 0) :
    Small 1 ((p : LaurentSeries K) : HahnSeries ℤ K) := fun j hj => by
  rw [PowerSeries.coeff_coe]
  by_cases h0 : j < 0
  · rw [if_pos h0]
  · have : j = 0 := by omega
    subst this
    rw [if_neg (by omega)]
    simpa [coeff_zero_eq_constantCoeff_apply] using h

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `νI + E` for a constant matrix `E`, as a matrix of Laurent series. -/
noncomputable def nuAdd (E : Matrix n n K) : Matrix n n (HahnSeries ℤ K) :=
  (nuS : HahnSeries ℤ K) • (1 : Matrix n n (HahnSeries ℤ K)) + E.map (HahnSeries.C)

/-- The inverse of `νI + E` is `ν⁻¹ I + O(ν⁻²)`. -/
theorem exists_inv_nuAdd (E : Matrix n n K) :
    ∃ N : Matrix n n (HahnSeries ℤ K), N * nuAdd E = 1 ∧ nuAdd E * N = 1 ∧
      (∀ i j, Small 1 (N i j)) ∧
      (∀ i j, Small 2 (N i j - if i = j then (tinv : HahnSeries ℤ K) else 0)) := by
  classical
  let Q : Matrix n n (PowerSeries K) :=
    1 + (PowerSeries.X : PowerSeries K) • E.map (PowerSeries.C)
  have hQ0 : (PowerSeries.constantCoeff).mapMatrix Q = 1 := by
    ext i j
    simp [Q, Matrix.one_apply]
  have hdet : IsUnit Q.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have := RingHom.map_det PowerSeries.constantCoeff Q
    rw [this, hQ0, Matrix.det_one]; exact isUnit_one
  let Qi : Matrix n n (PowerSeries K) := Q⁻¹
  have h1 : Q * Qi = 1 := Matrix.mul_nonsing_inv Q hdet
  have h2 : Qi * Q = 1 := Matrix.nonsing_inv_mul Q hdet
  have hQi0 : (PowerSeries.constantCoeff).mapMatrix Qi = 1 := by
    have := congrArg (PowerSeries.constantCoeff).mapMatrix h1
    rwa [map_mul, hQ0, one_mul, map_one] at this
  let ι : PowerSeries K →+* HahnSeries ℤ K := HahnSeries.ofPowerSeries ℤ K
  let N : Matrix n n (HahnSeries ℤ K) :=
    (tinv : HahnSeries ℤ K) • (ι.mapMatrix Qi)
  have hM : nuAdd E = (nuS : HahnSeries ℤ K) • ι.mapMatrix Q := by
    ext i j
    simp only [nuAdd, Q, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      RingHom.mapMatrix_apply, smul_eq_mul, map_add, map_mul, Matrix.one_apply]
    have hX : ι PowerSeries.X = (tinv : HahnSeries ℤ K) := HahnSeries.ofPowerSeries_X
    have hC : ι (PowerSeries.C (E i j)) = HahnSeries.C (E i j) := HahnSeries.ofPowerSeries_C _
    rw [hX, hC]
    have := nuS_mul_tinv (K := K)
    by_cases hij : i = j
    · subst hij
      simp only [if_true, mul_add, mul_one, map_one]
      rw [← mul_assoc, this, one_mul]
    · simp only [if_neg hij, mul_zero, zero_add, map_zero]
      rw [← mul_assoc, this, one_mul]
  have hnt := nuS_mul_tinv (K := K)
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · rw [hM]
    change ((tinv : HahnSeries ℤ K) • ι.mapMatrix Qi) * ((nuS : HahnSeries ℤ K) • ι.mapMatrix Q) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, hnt, one_smul, ← map_mul, h2, map_one]
  · rw [hM]
    change ((nuS : HahnSeries ℤ K) • ι.mapMatrix Q) * ((tinv : HahnSeries ℤ K) • ι.mapMatrix Qi) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hnt, one_smul, ← map_mul, h1, map_one]
  · intro i j
    change Small 1 ((tinv : HahnSeries ℤ K) * ι (Qi i j))
    have := small_tinv.mul (small_coe (K := K) (Qi i j))
    simpa using this
  · intro i j
    have e : N i j - (if i = j then (tinv : HahnSeries ℤ K) else 0)
        = (tinv : HahnSeries ℤ K) * ι (Qi i j - if i = j then 1 else 0) := by
      change (tinv : HahnSeries ℤ K) * ι (Qi i j) - _ = _
      by_cases hij : i = j
      · simp [hij, mul_sub]
      · simp [hij]
    rw [e]
    have hc : constantCoeff (Qi i j - if i = j then 1 else 0) = 0 := by
      have := congrFun (congrFun hQi0 i) j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply] at this
      by_cases hij : i = j
      · simp [hij] at this ⊢; linear_combination this
      · simp [hij] at this ⊢; linear_combination this
    have := small_tinv.mul (small_coe_of_constantCoeff hc)
    simpa using this

end SkewRibbonPeriod.Response
