/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/HeadAdmission.lean (cited tensor)
import SkewRestorationTensor.ClosedPath
import SkewRestorationTensor.PrefixSeatDimensions

/-!
# Terminal-head admission

The projected comparison in `eq:admission` gives inclusion of both terminal masks. The
gauged terminal vectors lie in the kernel of the top-coefficient functional by the opposite
input or output hole; the argument does not need a comparison on the remaining pivot.
-/

namespace SkewRestorationTensor

open SkewRestorationClock.Operators PowerSeries
open scoped Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- The reversal used to express the coefficient pairing with the paired head weight. -/
noncomputable def headCoefficientWeight (W : K⟦X⟧) (w : ℕ) : ClosedPath.Coeff K w :=
  fun i => coeff (w - i.val) W

/-- Pairing a gauged seat column with a product weight cancels its own gauge. Thus a zero
opposite coefficient puts that seat column in the radical of the projected test. -/
theorem rho_gauged_seat (U V : K⟦X⟧) (hU : constantCoeff U ≠ 0) (r : Fin (w + 1)) :
    ClosedPath.rho (headCoefficientWeight (U * V) w)
      (mulMat w U⁻¹ *ᵥ (Pi.single r 1 : ClosedPath.Coeff K w)) = coeff (w - r.val) V := by
  change ClosedPath.rho (fun i => coeffVec w (U * V) ⟨w - i.val, by omega⟩)
    (mulMat w U⁻¹ *ᵥ (Pi.single r 1 : ClosedPath.Coeff K w)) = _
  rw [ClosedPath.rho_eq_top_product]
  have hmul : ClosedPath.multiplication (coeffVec w (U * V)) = mulMat w (U * V) := by
    ext i j
    simp only [ClosedPath.multiplication, mulMat_apply, coeffVec_apply]
    rfl
  rw [hmul, Matrix.mulVec_mulVec, ← mulMat_mul]
  have he : (U * V) * U⁻¹ = V := by
    rw [mul_comm U V, mul_assoc, PowerSeries.mul_inv_cancel U hU, mul_one]
  rw [he, Matrix.mulVec_single_one]
  change mulMat w V (Fin.last w) r = _
  rw [mulMat_apply, ite_eq_left (Fin.le_def.mp (Fin.le_last r)), Fin.val_last]

private theorem seat_mem_of_gauged_basis {n : ℕ} (G : (Fin n → K) ≃ₗ[K] (Fin n → K))
    {S : Set (Fin n)} {i : Fin n}
    (h : G (Pi.basisFun K (Fin n) i) ∈ (Pi.spanSubset K S).map G.toLinearMap) : i ∈ S := by
  obtain ⟨v, hv, he⟩ := h
  have hEq : v = Pi.basisFun K (Fin n) i := G.injective he
  subst v
  by_contra hn
  have hzero := (Pi.mem_spanSubset_iff.mp hv) i hn
  simp only [Pi.basisFun_apply, Pi.single_eq_same, one_ne_zero] at hzero

/-- Projected terminal admission implies inclusion of the terminal input and output masks in the
full initial masks, when the terminal gauge columns pass the opposite-hole tests. -/
theorem terminal_masks_subset_of_projected_admission
    (A T : ClosedPath.Coeff K w →ₗ[K] ClosedPath.Coeff K w)
    (U V : ClosedPath.Coeff K w ≃ₗ[K] ClosedPath.Coeff K w)
    (CI CO EI EO : Set (Fin (w + 1))) (weight : ClosedPath.Coeff K w)
    (hin : ∀ x, A x ∈ (Pi.spanSubset K CI).map U.toLinearMap)
    (hout : ∀ x, x - A x ∈ (Pi.spanSubset K CO).map V.toLinearMap)
    (hsin : (Pi.single 0 1 : ClosedPath.Coeff K w) ∈ (Pi.spanSubset K CI).map U.toLinearMap)
    (hsout : (Pi.single 0 1 : ClosedPath.Coeff K w) ∈ (Pi.spanSubset K CO).map V.toLinearMap)
    (htin : ∀ i ∈ EI, T (U (Pi.basisFun K (Fin (w + 1)) i)) = U (Pi.basisFun K (Fin (w + 1)) i) ∧
        ClosedPath.rho weight (U (Pi.basisFun K (Fin (w + 1)) i)) = 0)
    (htout : ∀ i ∈ EO, T (V (Pi.basisFun K (Fin (w + 1)) i)) = 0 ∧
        ClosedPath.rho weight (V (Pi.basisFun K (Fin (w + 1)) i)) = 0)
    (projected : ∀ x, ClosedPath.rho weight x = 0 → ∃ a : K, A x - T x = a • Pi.single 0 1) :
    EI ⊆ CI ∧ EO ⊆ CO := by
  constructor
  · intro i hi
    let x := U (Pi.basisFun K (Fin (w + 1)) i)
    obtain ⟨hTx, hρ⟩ := htin i hi
    obtain ⟨a, hA⟩ := projected x hρ
    change T x = x at hTx
    rw [hTx] at hA
    have hel : x = A x - a • Pi.single 0 1 := by rw [← hA, sub_sub_cancel]
    apply seat_mem_of_gauged_basis U
    change x ∈ (Pi.spanSubset K CI).map U.toLinearMap
    rw [hel]
    exact Submodule.sub_mem _ (hin x) (Submodule.smul_mem _ a hsin)
  · intro i hi
    let x := V (Pi.basisFun K (Fin (w + 1)) i)
    obtain ⟨hTx, hρ⟩ := htout i hi
    obtain ⟨a, hA⟩ := projected x hρ
    change T x = 0 at hTx
    rw [hTx, sub_zero] at hA
    have hel : x = (x - A x) + a • Pi.single 0 1 := by rw [← hA, sub_add_cancel]
    apply seat_mem_of_gauged_basis V
    change x ∈ (Pi.spanSubset K CO).map V.toLinearMap
    rw [hel]
    exact Submodule.add_mem _ (hout x) (Submodule.smul_mem _ a hsout)

/-- Polarization for the two-start admission test. If the quadratic factor vanishes identically,
its symmetric bilinear form vanishes, so the kernel implication supplies the conclusion. Otherwise
two opposite translates of any zero of the quadratic factor suffice. -/
theorem projected_eq_zero_of_symmetric_quadratic {E F : Type*} [CharZero K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (L : E →ₗ[K] F) (B : E →ₗ[K] E →ₗ[K] K)
    (symmetric : ∀ u v, B u v = B v u)
    (kernel : ∀ u, (∀ v, B u v = 0) → L u = 0)
    (observed : ∀ u, (B u u) • L u = 0) : L = 0 := by
  ext x
  change L x = 0
  have of_nonzero (u : E) (hu : B u u ≠ 0) : L u = 0 :=
    (smul_eq_zero.mp (observed u)).resolve_left hu
  by_cases h : ∃ u, B u u ≠ 0
  · obtain ⟨u, hu⟩ := h
    have hLu := of_nonzero u hu
    by_cases hx : B x x = 0
    · have hsum : B (u + x) (u + x) + B (u - x) (u - x) = 2 * B u u := by
        simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hx]
        ring
      by_cases hplus : B (u + x) (u + x) = 0
      · have hminus : B (u - x) (u - x) ≠ 0 := fun he => by
          rw [hplus, he, add_zero] at hsum
          exact mul_ne_zero (by norm_num : (2 : K) ≠ 0) hu hsum.symm
        have hL := of_nonzero (u - x) hminus
        rwa [map_sub, hLu, zero_sub, neg_eq_zero] at hL
      · have hL := of_nonzero (u + x) hplus
        rwa [map_add, hLu, zero_add] at hL
    · exact of_nonzero x hx
  · have hzero : ∀ u, B u u = 0 := fun u => not_not.mp (fun hu => h ⟨u, hu⟩)
    apply kernel x
    intro y
    have he := hzero (x + y)
    simp only [map_add, LinearMap.add_apply, hzero x, hzero y, zero_add, add_zero] at he
    rw [← symmetric x y, ← two_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)

end SkewRestorationTensor
