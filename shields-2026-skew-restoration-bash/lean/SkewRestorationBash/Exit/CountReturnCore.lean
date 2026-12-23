/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllocationRemainder

/-!
# The algebraic core of the count return (`a18local:count-return`)

With both earlier pairs native, the three-band equation reduces to the right-operator equation
`X (T_a D̄_t + M_{D̄_s e_a}) = 0` for `0 ≤ a ≤ w`, where `D̄_i = D_0 + d_i E`, `E = δ e_0 ρ`,
`ρ_w = 1`, and the minor difference `D_0` has zero top-right entry.  If `d_s + d_t ≠ 0` and
`δ ≠ 0`, then `X = 0`.  This module proves that implication only; the reduction of the physical
identity to the right-operator equation is not part of it.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

/-- A row supported at indices `≤ a` meets `T_a D` only in its entry at `a`. -/
theorem vecMul_strideShift_mul (a : Fin (w + 1)) (y : Fin (w + 1) → CohField)
    (hy : ∀ k, a < k → y k = 0) (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (c : Fin (w + 1)) :
    (y ᵥ* (ordinaryStrideShift CohField (w + 1) a.val * D)) c = y a * D 0 c := by
  have h1 : y ᵥ* ordinaryStrideShift CohField (w + 1) a.val = Pi.single 0 (y a) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, ordinaryStrideShift, Matrix.of_apply, Pi.single_apply]
    by_cases hj : j = 0
    · subst hj
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hk
        have h' : ¬ k.val = (0 : Fin (w + 1)).val + a.val := fun h => hk (Fin.ext (by
          simp only [Fin.val_zero] at h; omega))
        rw [ite_eq_right_iff.mpr (fun h => absurd h h'), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hj)]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val = j.val + a.val
      · have : a < k := by
          have : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
          exact Fin.lt_def.mpr (by omega)
        simp [hy k this]
      · simp [hk]
  rw [← Matrix.vecMul_vecMul, h1]
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- A row supported at indices `≤ b` meets a multiplication matrix at column `b` in `y_b v_0`. -/
theorem vecMul_connMat_at (b : Fin (w + 1)) (y : Fin (w + 1) → CohField)
    (hy : ∀ k, b < k → y k = 0) (v : Fin (w + 1) → CohField) :
    (y ᵥ* connMat v) b = y b * v 0 := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single b]
  · congr 1
    have hb : b.val < w + 1 := b.isLt
    simp only [connMat, Shields.toeplitzLower_apply, columnCoefficients]
    simp
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · have : ¬ b.val ≤ k.val := fun h' => absurd (Fin.lt_def.mpr h) (not_lt.mpr (Fin.le_def.mpr h'))
      simp [connMat, Shields.toeplitzLower_apply, this]
    · simp [hy k h]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The core of the count return** (`a18local:count-return`).  The right-operator equation
`X (T_a D̄_t + M_{D̄_s e_a}) = 0` for all `a`, with top-right entries `(D̄_i)_{0w} = d_i δ`, forces
`X = 0` when `d_s + d_t ≠ 0`. -/
theorem count_return_core (D0 X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField) (δ ds dt : CohField)
    (hρ : ρ (Fin.last w) = 1) (hD0 : D0 0 (Fin.last w) = 0) (hδ : δ ≠ 0) (hd : ds + dt ≠ 0)
    (hX : ∀ a : Fin (w + 1), X * (ordinaryStrideShift CohField (w + 1) a.val *
        (D0 + dt • allocGap δ ρ) + connMat (fun k => (D0 + ds • allocGap δ ρ) k a)) = 0) :
    X = 0 := by
  classical
  -- top-row entries of the two operators
  have hDt : ∀ j, (D0 + dt • allocGap δ ρ) 0 j = D0 0 j + dt * (δ * ρ j) := by
    intro j; simp [allocGap, Matrix.vecMulVec_apply]
  have hDs : ∀ j, (D0 + ds • allocGap δ ρ) 0 j = D0 0 j + ds * (δ * ρ j) := by
    intro j; simp [allocGap, Matrix.vecMulVec_apply]
  have hDtl : (D0 + dt • allocGap δ ρ) 0 (Fin.last w) = dt * δ := by
    rw [hDt, hD0, hρ]; ring
  have hDsl : (D0 + ds • allocGap δ ρ) 0 (Fin.last w) = ds * δ := by
    rw [hDs, hD0, hρ]; ring
  ext i c0
  by_contra hne
  set y : Fin (w + 1) → CohField := X i with hy
  have hy0 : y ≠ 0 := fun h => hne (by simpa using congrFun h c0)
  have hrow : ∀ a c, (y ᵥ* (ordinaryStrideShift CohField (w + 1) a.val *
        (D0 + dt • allocGap δ ρ) + connMat (fun k => (D0 + ds • allocGap δ ρ) k a))) c = 0 :=
    fun a c => congrFun (congrFun (hX a) i) c
  -- the largest index in the support of `y`
  have hne' : (Finset.univ.filter fun k => y k ≠ 0).Nonempty := by
    by_contra h
    apply hy0
    funext k
    by_contra hk
    exact h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩⟩
  set b := (Finset.univ.filter fun k => y k ≠ 0).max' hne' with hb
  have hbne : y b ≠ 0 := by
    have := Finset.max'_mem _ hne'
    simpa [hb] using this
  have hbig : ∀ k, b < k → y k = 0 := by
    intro k hk
    by_contra h
    have : k ≤ b := Finset.le_max' _ k (by simpa using h)
    exact absurd hk (not_lt.mpr this)
  have hvac : ∀ k : Fin (w + 1), Fin.last w < k → y k = 0 := fun k hk =>
    absurd hk (not_lt.mpr (Fin.le_last k))
  have key1 := hrow (Fin.last w) b
  rw [Matrix.vecMul_add, Pi.add_apply, vecMul_strideShift_mul _ y hvac,
    vecMul_connMat_at b y hbig] at key1
  by_cases hbl : b = Fin.last w
  · rw [hbl] at key1 hbne
    rw [hDtl] at key1
    have h2 : y (Fin.last w) * ((ds + dt) * δ) = 0 := by
      have e : y (Fin.last w) * (dt * δ) +
          y (Fin.last w) * (D0 + ds • allocGap δ ρ) 0 (Fin.last w) = 0 := key1
      rw [hDsl] at e
      linear_combination e
    exact hbne ((mul_eq_zero.mp h2).resolve_right (mul_ne_zero hd hδ))
  · have hl : y (Fin.last w) = 0 := hbig _ (lt_of_le_of_ne (Fin.le_last b) hbl)
    rw [hl, zero_mul, zero_add] at key1
    have hs : ds = 0 := by
      have e : y b * ((D0 + ds • allocGap δ ρ) 0 (Fin.last w)) = 0 := key1
      rw [hDsl] at e
      have : y b * (ds * δ) = 0 := e
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hbne
      · exact (mul_eq_zero.mp h).resolve_right hδ
    have key2 := hrow b (Fin.last w)
    rw [Matrix.vecMul_add, Pi.add_apply, vecMul_strideShift_mul b y hbig,
      vecMul_connMat_at (Fin.last w) y hvac, hl, zero_mul, add_zero, hDtl] at key2
    have ht : dt = 0 := by
      have : y b * (dt * δ) = 0 := key2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hbne
      · exact (mul_eq_zero.mp h).resolve_right hδ
    exact hd (by rw [hs, ht, add_zero])

end SkewRestorationBash
