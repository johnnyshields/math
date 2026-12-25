/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Kernel

/-!
# The inverse of the whole square

Formalizes `shields-2026-skew-existence-ayb.tex`, `eq:border`: before specializing `h_N` the
inverse of the whole square `T[X_A, Y_A]`, padded by zero, is
`L_A + χ_A^{-1} U_A (J U_{A*})^t`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N : ℕ}

/-- `J U_{A*}`: the turned input read at `N - x`. -/
noncomputable def wRev {A : Diagram} (hA : IsConnectedSkew A) (N : ℕ) : Fin (N + 1) → HField :=
  fun x => vec N (uS (isConnectedSkew_rotate hA)) x.rev

/-- The bordered matrix of `eq:border`. -/
noncomputable def borderM {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  lM hA hN + (chi hA)⁻¹ • vecMulVec (vec N (uS hA)) (wRev hA N)

theorem chi_rotate {A : Diagram} (hA : IsConnectedSkew A) :
    chi (isConnectedSkew_rotate hA) = chi hA := by
  have : lastLetter (isConnectedSkew_rotate hA) = lastLetter hA :=
    Subtype.ext (span_rotate (D := A))
  unfold chi
  rw [this, cellSchur_rotate]

theorem chi_ne_zero {A : Diagram} (hA : IsConnectedSkew A) : chi hA ≠ 0 := by
  obtain ⟨S⟩ := nonempty_seats hA
  have inj := IsFractionRing.injective Lambda HField
  exact div_ne_zero ((map_ne_zero_iff _ inj).mpr S.cellSchur_ne_zero)
    ((map_ne_zero_iff _ inj).mpr (S.pderiv_cellSchur_ne_zero hA))

theorem vec_uS_apply {A : Diagram} (hA : IsConnectedSkew A) (y : Fin (N + 1)) :
    vec N (uS hA) y = uA hA y.val := by
  simp [vec, uS]

theorem wRev_apply {A : Diagram} (hA : IsConnectedSkew A) (x : Fin (N + 1)) :
    wRev hA N x = uA (isConnectedSkew_rotate hA) (N - x.val) := by
  have : x.rev.val = N - x.val := by rw [Fin.val_rev]; omega
  rw [wRev, vec_uS_apply, this]

theorem wRev_eq_zero {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) {x : Fin (N + 1)}
    (hx : x.val ∉ boundaryX A) : wRev hA N x = 0 := by
  rw [wRev_apply]
  refine (isInput_uA (isConnectedSkew_rotate hA)).support _ fun h => hx ?_
  have := ((mem_boundaryY_rotate hA).mp h).2
  rwa [hN, show N - (N - x.val) = x.val by omega] at this

/-- The turned input pairs with the columns of `T`: the residual at column `0` is `χ_A`, every
proper column vanishes. -/
theorem wRev_vecMul {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) (y : Fin (N + 1))
    (hy : y.val ∈ boundaryY A) :
    (wRev hA N ᵥ* toep N hS) y = if y = 0 then chi hA else 0 := by
  have hA' := isConnectedSkew_rotate hA
  have e : (wRev hA N ᵥ* toep N hS) y = vA hA' (N - y.val) := by
    have h1 : (wRev hA N ᵥ* toep N hS) y = (toep N hS *ᵥ vec N (uS hA')) y.rev := by
      simp only [vecMul, mulVec, dotProduct]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
      rw [Fin.revPerm_apply, toep_rev, wRev, mul_comm]
    have : y.rev.val = N - y.val := by rw [Fin.val_rev]; omega
    rw [h1, toep_mulVec_vec, vec, coeff_hS_mul_uS, this]
  rw [e]
  have hyN : y.val < N := by
    obtain ⟨S⟩ := nonempty_seats hA
    obtain ⟨j, hj⟩ := S.mem_boundaryY.mp hy
    rw [← hj, ← hN]; exact S.y_lt j
  split_ifs with h0
  · have : span (rotate A) = N := span_rotate.trans hN
    rw [h0, Fin.val_zero, Nat.sub_zero, ← this, vA_span, chi_rotate]
  · have h0' : y.val ≠ 0 := fun c => h0 (Fin.ext c)
    refine vA_test hA' ((mem_boundaryX_rotate hA).mpr ⟨by omega, ?_⟩) (by rw [span_rotate]; omega)
    rwa [hN, show N - (N - y.val) = y.val by omega]

private theorem toep_mulVec_uS {A : Diagram} (hA : IsConnectedSkew A) (x : Fin (N + 1)) :
    (toep N hS *ᵥ vec N (uS hA)) x = vA hA x.val := by
  rw [toep_mulVec_vec, vec, coeff_hS_mul_uS]

/-- **`eq:border`**, right inverse on the tests. -/
theorem toep_mul_borderM {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    {x x' : Fin (N + 1)} (hx : x.val ∈ boundaryX A) (hx' : x'.val ∈ boundaryX A) :
    (toep N hS * borderM hA hN) x x' = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) x x' := by
  have h := isProperInv_lM hA hN
  set L := lM hA hN with hL
  set T := toep N hS with hT
  set u := vec N (uS hA) with hu
  set w := wRev hA N with hw
  have e : (T * borderM hA hN) x x' = (T * L) x x' + (chi hA)⁻¹ * ((T *ᵥ u) x * w x') := by
    rw [borderM, Matrix.mul_add, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_apply,
      mul_vecMulVec, vecMulVec_apply, smul_eq_mul]
  have hxN : ∀ z : Fin (N + 1), z.val = N → z = Fin.last N := fun z hz => Fin.ext hz
  have hwN : w (Fin.last N) = 1 := by
    rw [hw, wRev_apply, Fin.val_last, Nat.sub_self, uA_zero]
  have hcol : ∀ z, (T * L) z (Fin.last N) = 0 := fun z => by
    rw [mul_apply]
    exact Finset.sum_eq_zero fun y _ => by rw [h.col_eq_zero (x := Fin.last N) (by simp), mul_zero]
  rw [e, toep_mulVec_uS]
  by_cases hxl : x.val = N
  · have hchi : vA hA x.val = chi hA := by rw [hxl, ← hN, vA_span]
    rw [hchi, ← mul_assoc, inv_mul_cancel₀ (chi_ne_zero hA), one_mul, hxN x hxl]
    by_cases hxl' : x'.val = N
    · rw [hxN x' hxl', hcol, hwN, zero_add, one_apply_eq]
    · have hne : (Fin.last N) ≠ x' := fun c => hxl' (by rw [← c, Fin.val_last])
      rw [one_apply_ne hne]
      -- pair the turned input with `T L`
      have h0 : (w ᵥ* (T * L)) x' = 0 := by
        rw [← vecMul_vecMul, vecMul, dotProduct]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy : y.val ∈ boundaryY A ∧ y.val ≠ 0
        · rw [hw, hT, wRev_vecMul hA hN y hy.1,
            ite_eq_right fun c => hy.2 (by rw [c, Fin.val_zero]), zero_mul]
        · rw [h.row_eq_zero hy, mul_zero]
      have h1 : (w ᵥ* (T * L)) x' = w x' * 1 + w (Fin.last N) * (T * L) (Fin.last N) x' := by
        rw [vecMul, dotProduct, Finset.sum_eq_add x' (Fin.last N) hne.symm]
        · rw [h.right x' x' hx' hxl' hx' hxl', one_apply_eq]
        · intro z _ hz
          by_cases hzX : z.val ∈ boundaryX A
          · have hzN : z.val ≠ N := fun c => hz.2 (hxN z c)
            rw [h.right z x' hzX hzN hx' hxl', one_apply_ne hz.1, mul_zero]
          · rw [hw, wRev_eq_zero hA hN hzX, zero_mul]
        · simp
        · simp
      rw [h0, mul_one, hwN, one_mul, add_comm] at h1
      exact h1.symm
  · rw [vA_test hA hx (hN ▸ hxl), zero_mul, mul_zero, add_zero]
    by_cases hxl' : x'.val = N
    · have hne : x ≠ x' := fun c => hxl (by rw [c, hxl'])
      rw [hxN x' hxl', hcol, one_apply_ne (hxN x' hxl' ▸ hne)]
    · exact h.right x x' hx hxl hx' hxl'

/-- **`eq:border`**, left inverse on the inputs. -/
theorem borderM_mul_toep {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    {y y' : Fin (N + 1)} (hy : y.val ∈ boundaryY A) (hy' : y'.val ∈ boundaryY A) :
    (borderM hA hN * toep N hS) y y' = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) y y' := by
  have h := isProperInv_lM hA hN
  have e : (borderM hA hN * toep N hS) y y' = (lM hA hN * toep N hS) y y'
      + (chi hA)⁻¹ * (vec N (uS hA) y * (wRev hA N ᵥ* toep N hS) y') := by
    rw [borderM, Matrix.add_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply,
      vecMulVec_mul, vecMulVec_apply, smul_eq_mul]
  rw [e, wRev_vecMul hA hN y' hy']
  by_cases hy0' : y' = 0
  · -- column `0`: `(L T)_{y0} = (L H)_y = δ_{y0} - U_A(y)`
    rw [ite_eq_left hy0', mul_left_comm, inv_mul_cancel₀ (chi_ne_zero hA), mul_one, hy0']
    have hL : (lM hA hN * toep N hS) y 0 = (lM hA hN *ᵥ vec N hS) y := by
      have : (fun z => toep N hS z 0) = vec N hS := by
        funext z
        rw [toep_apply_col, Fin.val_zero, pow_zero, mul_one]
      rw [mul_apply, mulVec, dotProduct, ← this]
    have hu := congrFun (vec_uS hA hN) y
    rw [Pi.sub_apply] at hu
    have he : eVec N 0 y = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) y 0 := by
      simp only [eVec, vec, pow_zero, PowerSeries.coeff_one, one_apply, Fin.ext_iff, Fin.val_zero]
    rw [hL, hu, he]; ring
  · rw [ite_eq_right hy0', mul_zero, mul_zero, add_zero]
    have hy0v : y'.val ≠ 0 := fun c => hy0' (Fin.ext c)
    by_cases hy0 : y.val = 0
    · have hyy : y ≠ y' := fun c => hy0v (by rw [← c]; exact hy0)
      rw [one_apply_ne hyy, mul_apply]
      exact Finset.sum_eq_zero fun z _ => by
        rw [h.row_eq_zero (y := y) fun c => c.2 hy0, zero_mul]
    · exact h.left y y' hy hy0 hy' hy0v

end SkewExistenceAyb
