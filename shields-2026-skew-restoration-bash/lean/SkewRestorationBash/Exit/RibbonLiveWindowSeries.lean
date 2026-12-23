/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveCapTensor
import SkewRestorationBash.PhysicalRawShift

/-!
# The unit gauge series and its Toeplitz matrices

The inverse of a unit power series with constant coefficient one has the reciprocal coefficients
of the Toeplitz gauge, so the Toeplitz matrix of the gauge acts on a coefficient column as
multiplication by the series.
-/

open scoped Matrix

namespace SkewRestorationBash

section Series

variable {L : Type*} [CommRing L]

/-- The coefficients of the inverse of a normalized unit series are the reciprocal coefficients. -/
theorem unitInv_coeff (g : (PowerSeries L)ˣ) (hg : PowerSeries.constantCoeff (g : PowerSeries L) = 1)
    (k : ℕ) :
    PowerSeries.coeff k (↑g⁻¹ : PowerSeries L) =
      Shields.recipCoeff (fun k => PowerSeries.coeff k (g : PowerSeries L)) k := by
  set a : ℕ → L := fun k => PowerSeries.coeff k (g : PowerSeries L) with ha
  have ha0 : a 0 = 1 := by simpa [ha, PowerSeries.coeff_zero_eq_constantCoeff_apply] using hg
  let gr : PowerSeries L := PowerSeries.mk (Shields.recipCoeff a)
  have hprod : gr * (g : PowerSeries L) = 1 := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i gr * PowerSeries.coeff j (g : PowerSeries L)) n]
    have h := congrFun (Shields.convCoeff_recipCoeff ha0) n
    simp only [Shields.convCoeff] at h
    simp only [gr, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm]
  have : gr = ↑g⁻¹ := Units.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hprod)
  rw [← this]
  simp [gr]

/-- The reciprocal Toeplitz matrix acts on a coefficient column as multiplication by the inverse
series. -/
theorem toeplitz_recip_mulVec_eq_coeff (g : (PowerSeries L)ˣ)
    (hg : PowerSeries.constantCoeff (g : PowerSeries L) = 1) {w : ℕ} (uh : Fin (w + 1) → L)
    (i : Fin (w + 1)) :
    (Shields.toeplitzLower (Shields.recipCoeff (fun k => PowerSeries.coeff k (g : PowerSeries L)))
        (w + 1) *ᵥ uh) i =
      PowerSeries.coeff i.val ((↑g⁻¹ : PowerSeries L) * PowerSeries.mk
        (fun k => if hk : k < w + 1 then uh ⟨k, hk⟩ else 0)) := by
  classical
  set a : ℕ → L := fun k => PowerSeries.coeff k (g : PowerSeries L) with ha
  rw [mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => PowerSeries.coeff x (PowerSeries.mk
        (fun k => if hk : k < w + 1 then uh ⟨k, hk⟩ else 0)) *
        PowerSeries.coeff y (↑g⁻¹ : PowerSeries L)) i.val]
  simp only [PowerSeries.coeff_mk, unitInv_coeff g hg]
  simp only [Matrix.mulVec, dotProduct, Shields.toeplitzLower_apply]
  let f : ℕ → L := fun x => (if x ≤ i.val then Shields.recipCoeff a (i.val - x) else 0) *
    (if hk : x < w + 1 then uh ⟨x, hk⟩ else 0)
  have h1 : ∑ b : Fin (w + 1), (if b.val ≤ i.val then Shields.recipCoeff a (i.val - b.val) else 0) *
      uh b = ∑ x ∈ Finset.range (w + 1), f x := by
    rw [← Fin.sum_univ_eq_sum_range f (w + 1)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [f, dif_pos b.isLt]
  have h2 : ∑ x ∈ Finset.range (w + 1), f x = ∑ x ∈ Finset.range (i.val + 1), f x := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by have := i.isLt; omega)) ?_
    intro x _ hx
    have : ¬ x ≤ i.val := fun h => hx (Finset.mem_range.mpr (by omega))
    simp [f, this]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun x hx => ?_
  have : x ≤ i.val := by have := Finset.mem_range.mp hx; omega
  simp only [f, this, if_true, mul_comm]
  rfl

end Series

end SkewRestorationBash
