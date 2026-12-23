/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.TruncSeries

/-!
# Basis convolution with nilpotent variables

The weighted basis vectors multiply by adding their row indices and exponents.
When the two variables satisfy square or cube relations, products outside the
exponent box vanish before the scalar coefficient calculation.
-/

namespace SkewRibbonTensor.FirstColumn

open SkewRibbonTensor

/-- Standard basis vector `t^d` in `Trunc m R`. -/
def basisVec (m d : ℕ) {R : Type*} [CommRing R] : Trunc m R :=
  fun r => if r.val = d then 1 else 0

lemma smul_tMul {m : ℕ} {R : Type*} [CommRing R] (c : R) (f g : Trunc m R) :
    tMul (c • f) g = c • tMul f g := by
  ext r; simp only [tMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> ring

lemma tMul_smul {m : ℕ} {R : Type*} [CommRing R] (f : Trunc m R) (c : R) (g : Trunc m R) :
    tMul f (c • g) = c • tMul f g := by rw [tMul_comm, smul_tMul, tMul_comm]

private lemma tMul_basisVec_of_right_lt {m a b : ℕ} {R : Type*} [CommRing R] (hb : b < m) :
    tMul (basisVec m a : Trunc m R) (basisVec m b) = basisVec m (a + b) := by
  ext r; simp only [tMul, basisVec]; rw [Finset.sum_eq_single ⟨b, hb⟩]
  · by_cases hle : b ≤ r.val
    · rw [dite_eq_left hle]
      by_cases hr : r.val = a + b <;> [simp [hr]; simp [show r.val - b ≠ a by omega, hr]]
    · rw [dite_eq_right hle]; simp [show r.val ≠ a + b by omega]
  · intro q _ hqb; have hqb' : q.val ≠ b := fun h => hqb (Fin.ext h); simp [hqb']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tMul_basisVec {m a b : ℕ} {R : Type*} [CommRing R] (hab : a + b < m) :
    tMul (basisVec m a : Trunc m R) (basisVec m b) = basisVec m (a + b) :=
  tMul_basisVec_of_right_lt (by omega)

namespace BoxConvolution

/-- The weighted monomial `c x^p y^q t^d`. -/
def boxVec {R : Type*} [CommRing R] (m d p q : ℕ) (x y c : R) : Trunc m R :=
  (c * x ^ p * y ^ q) • (basisVec m d : Trunc m R)

private lemma tMul_boxVec {R : Type*} [CommRing R] {m d e p q u v : ℕ} (he : e < m)
    (x y c c' : R) :
    tMul (boxVec m d p q x y c) (boxVec m e u v x y c') =
      boxVec m (d + e) (p + u) (q + v) x y (c * c') := by
  unfold boxVec
  rw [smul_tMul, tMul_smul, tMul_basisVec_of_right_lt he, smul_smul]
  congr 1
  rw [pow_add, pow_add]
  ring

private lemma boxVec_x_zero {R : Type*} [CommRing R] {m d p q n : ℕ} {x y c : R}
    (hx : x ^ n = 0) (hp : n ≤ p) : boxVec m d p q x y c = 0 := by
  have hx' : x ^ p = 0 := by rw [← Nat.add_sub_of_le hp, pow_add, hx, zero_mul]
  simp [boxVec, hx']

private lemma boxVec_y_zero {R : Type*} [CommRing R] {m d p q n : ℕ} {x y c : R}
    (hy : y ^ n = 0) (hq : n ≤ q) : boxVec m d p q x y c = 0 := by
  have hy' : y ^ q = 0 := by rw [← Nat.add_sub_of_le hq, pow_add, hy, zero_mul]
  simp [boxVec, hy']

/-- The four monomials retained modulo `x², y²`, placed at their corresponding rows. -/
def boxVec2 {R : Type*} [CommRing R] (m i j k : ℕ) (x y f0 fu fv fuv : R) : Trunc m R :=
  boxVec m 0 0 0 x y f0 + boxVec m i 1 0 x y fu + boxVec m j 0 1 x y fv +
    boxVec m k 1 1 x y fuv

lemma tMul_boxVec2 {R : Type*} [CommRing R] {m i j k : ℕ}
    (hk : k < m) (hk_eq : k = i + j) {x y : R} (hx : x ^ 2 = 0) (hy : y ^ 2 = 0)
    (f0 fu fv fuv g0 gu gv guv : R) :
    tMul (boxVec2 m i j k x y f0 fu fv fuv) (boxVec2 m i j k x y g0 gu gv guv) =
      boxVec2 m i j k x y (f0 * g0) (f0 * gu + fu * g0) (f0 * gv + fv * g0)
        (f0 * guv + fuv * g0 + fu * gv + fv * gu) := by
  have hi : i < m := by omega
  have hj : j < m := by omega
  have hm : 0 < m := by omega
  have hji : j + i = k := by omega
  simp only [boxVec2, add_tMul, tMul_add, tMul_boxVec (R := R) hm, tMul_boxVec (R := R) hi,
    tMul_boxVec (R := R) hj, tMul_boxVec (R := R) hk, ← hk_eq, hji, Nat.reduceAdd,
    boxVec_x_zero hx (Nat.le_refl 2), boxVec_y_zero hy (Nat.le_refl 2), zero_add, add_zero]
  funext r
  simp only [boxVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The six monomials retained modulo `x³, y²`, placed at their corresponding rows. -/
def boxVec3 {R : Type*} [CommRing R] (m s j c k l : ℕ)
    (x y f0 fx fY fx2 fxY fx2Y : R) : Trunc m R :=
  boxVec m 0 0 0 x y f0 + boxVec m s 1 0 x y fx + boxVec m j 0 1 x y fY +
    boxVec m c 2 0 x y fx2 + boxVec m k 1 1 x y fxY + boxVec m l 2 1 x y fx2Y

lemma tMul_boxVec3 {R : Type*} [CommRing R] {m s j c k l : ℕ} (hl : l < m)
    (hc_eq : c = 2 * s) (hk_eq : k = j + s) (hl_eq : l = j + 2 * s)
    {x y : R} (hx : x ^ 3 = 0) (hy : y ^ 2 = 0) (f0 fx fY fx2 fxY fx2Y g0 gx gY gx2 gxY gx2Y : R) :
    tMul (boxVec3 m s j c k l x y f0 fx fY fx2 fxY fx2Y)
      (boxVec3 m s j c k l x y g0 gx gY gx2 gxY gx2Y) =
        boxVec3 m s j c k l x y (f0 * g0) (f0 * gx + fx * g0) (f0 * gY + fY * g0)
          (f0 * gx2 + fx2 * g0 + fx * gx) (f0 * gxY + fxY * g0 + fx * gY + fY * gx)
          (f0 * gx2Y + fx2Y * g0 + fx * gxY + fxY * gx + fY * gx2 + fx2 * gY) := by
  have hm : 0 < m := by omega
  have hs : s < m := by omega
  have hj : j < m := by omega
  have hc : c < m := by omega
  have hk : k < m := by omega
  have hss : s + s = c := by omega
  have hsj : s + j = k := by omega
  have hsk : s + k = l := by omega
  have hks : k + s = l := by omega
  have hcj : c + j = l := by omega
  have hjc : j + c = l := by omega
  simp only [boxVec3, add_tMul, tMul_add, tMul_boxVec (R := R) hm, tMul_boxVec (R := R) hs,
    tMul_boxVec (R := R) hj, tMul_boxVec (R := R) hc, tMul_boxVec (R := R) hk,
    tMul_boxVec (R := R) hl, Nat.reduceAdd, hss, hsj, ← hk_eq, hsk, hks, hcj, hjc,
    boxVec_x_zero hx (Nat.le_refl 3), boxVec_x_zero hx (by decide : 3 ≤ 4),
    boxVec_y_zero hy (Nat.le_refl 2), zero_add, add_zero]
  funext r
  simp only [boxVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end BoxConvolution

end SkewRibbonTensor.FirstColumn
