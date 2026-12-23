/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.FrameTurnGauge
import SkewRestorationBash.PureCellZeroPairAU

/-!
# The marked multiplier of the terminal column of a turned reference

If the frame turn of a matrix `Zo` is `Zr`, the terminal column of `Zr`, taken as a moving column
and multiplied into the cap-product row, is the initial row of `Zo`.

Sorry-free.
-/

-- TODO-COPIED: `zero_pair_reverse_action` of `PureCellZeroPairAU.lean` and
-- `power_series_toeplitz_row_last` of `PhysicalPoleTensor.lean`, where they are private.

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Comp

variable {w : ℕ}

private theorem comp_reverse_action (A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (v : Fin (w + 1) → CohField) :
    (A *ᵥ v) ∘ Fin.rev = (v ∘ Fin.rev) ᵥ* ordinaryCapTurn A := by
  funext i
  change (A *ᵥ v) i.rev = ((v ∘ Fin.rev) ᵥ* ordinaryCapTurn A) i
  rw [Matrix.mulVec, Matrix.vecMul, dotProduct, dotProduct]
  refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin (w + 1))) _ _ fun j => ?_
  simp only [ordinaryCapTurn, Matrix.submatrix_apply, Matrix.transpose_apply,
    Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev]
  exact mul_comm _ _

private theorem comp_toeplitz_row_last (p : PowerSeries CohField) :
    Pi.single (Fin.last w) 1 ᵥ* powerSeriesToeplitz w p = coframeRow w p := by
  rw [Matrix.single_one_vecMul]
  funext j
  have hj : j.val ≤ w := Nat.lt_succ_iff.mp j.isLt
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k p) (w + 1) (Fin.last w) j =
    PowerSeries.coeff j.rev.val p
  rw [Shields.toeplitzLower_apply, Fin.val_last, ite_eq_left hj]
  simp only [Fin.val_rev]
  exact congrArg (fun t => PowerSeries.coeff t p) (by omega)

private theorem comp_toeplitz_last_column (p : PowerSeries CohField)
    (h0 : PowerSeries.constantCoeff p = 1) :
    powerSeriesToeplitz w p *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) =
      Pi.single (Fin.last w) 1 := by
  rw [Matrix.mulVec_single_one]
  funext i
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k p) (w + 1) i (Fin.last w) =
    (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) i
  rw [Shields.toeplitzLower_apply]
  by_cases hi : i = Fin.last w
  · subst hi
    have hle : (Fin.last w).val ≤ (Fin.last w).val := le_rfl
    simp only [hle, if_true, Nat.sub_self, Pi.single_eq_same,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  · have hlt : i.val < w := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
      (fun h => hi (Fin.ext (by simpa using h)))
    rw [Pi.single_eq_of_ne hi, ite_eq_right]
    simp only [Fin.val_last]
    omega

/-- **The terminal column of a turned reference, multiplied into the cap-product row, is the
initial row of the other.** -/
theorem frame_turn_comp (g h : (PowerSeries CohField)ˣ)
    (hg : PowerSeries.constantCoeff (g : PowerSeries CohField) = 1)
    (hh : PowerSeries.constantCoeff (h : PowerSeries CohField) = 1)
    (Zo Zr : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hψ : ordinaryCapFrameTurn g h Zo = Zr) :
    coframeRow w ((g : PowerSeries CohField) * (h : PowerSeries CohField)) ᵥ*
        balancedMarkedMultiplier (Zr *ᵥ Pi.single (Fin.last w) 1) =
      (Pi.single 0 1 : Fin (w + 1) → CohField) ᵥ* Zo := by
  set s : PowerSeries CohField := ((h * g : (PowerSeries CohField)ˣ) : PowerSeries CohField)
    with hsdef
  have hs : (g : PowerSeries CohField) * (h : PowerSeries CohField) = s := by
    rw [hsdef, Units.val_mul, mul_comm]
  have hs0 : PowerSeries.constantCoeff s = 1 := by
    rw [hsdef, Units.val_mul, map_mul, hh, hg, one_mul]
  set v : Fin (w + 1) → CohField := Zr *ᵥ Pi.single (Fin.last w) 1 with hv
  have hrow := zero_pair_weighted_row (w := w) s v
  dsimp only at hrow
  rw [hs, ← comp_toeplitz_row_last, hrow]
  -- the terminal column of `Zr`
  set G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField := powerSeriesToeplitz w s with hG
  set Gi : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    powerSeriesToeplitz w (((h * g)⁻¹ : (PowerSeries CohField)ˣ) : PowerSeries CohField) with hGi
  have hGGi : Gi * G = 1 := by
    rw [hGi, hG, ← map_mul, hsdef, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hZr : Zr = Gi * ordinaryCapTurn Zo * G := hψ.symm
  have hGe : G *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) = Pi.single (Fin.last w) 1 :=
    comp_toeplitz_last_column (w := w) s hs0
  have hv' : v = Gi *ᵥ (fun i => (Pi.single 0 1 ᵥ* Zo) i.rev) := by
    rw [hv, hZr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hGe]
    congr 1
    funext i
    rw [Matrix.mulVec_single_one]
    simp [ordinaryCapTurn, Matrix.vecMul, dotProduct, Pi.single_apply]
  have hTi : ordinaryCapTurn Gi = Gi := frame_turn_toeplitz _
  have hvr : v ∘ Fin.rev = ((Pi.single 0 1 : Fin (w + 1) → CohField) ᵥ* Zo) ᵥ* Gi := by
    have hrr : ((fun i => ((Pi.single 0 1 : Fin (w + 1) → CohField) ᵥ* Zo) i.rev) ∘ Fin.rev) =
        (Pi.single 0 1 : Fin (w + 1) → CohField) ᵥ* Zo := by
      funext i
      simp
    rw [hv', comp_reverse_action, hTi, hrr]
  rw [hvr, Matrix.vecMul_vecMul, hGGi, Matrix.vecMul_one]

end Comp

end SkewRestorationBash
