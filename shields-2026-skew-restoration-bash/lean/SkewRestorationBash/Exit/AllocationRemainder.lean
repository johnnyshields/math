/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEnterTd
import SkewRestorationBash.Exit.CellsSameIndexZero

/-!
# The remainder identity of native allocation (`a19allocation:remainder`)

On the closed local coordinates `0, …, w` let `D_0` be the normalized native minor difference and
`E = δ e_0 ρ` the common normalized native gap.  The native weighted-skew identity gives
`ρ (T_a D_0 + M_{D_0 e_a}) = 0`.  Let the actual earlier pairs at the grids `s`, `t` be native
with bit differences `e'`, `f'`, the original pairs have bit differences `e`, `f`, and put
`d` for the original difference at the target `m = s + t`, so that the actual target difference is
`D_0 + d E + 2 X`.  The three-band equation of the mixed observation then gives

`2 X R_a = -δ K ρ_a E`, with `R_a = T_a D_0 + M_{D_0 e_a} + f' δ e_a ρ + e' δ ρ_a I` and
`K = d (e' + f' - e - f) - e' f' + e f`.

The ring-level identity is proved first, and then specialized to the matrices `T_a`, `M_v` and the
head windows.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The mixed expression is affine in the three native bits `x, y, z` of the source, plain and
target differences, given the three native identities for `E`. -/
theorem allocation_mixed_native (D0 E T M0 : A) (c x y z : R)
    (hETD : E * (T * D0) = -(E * M0)) (hDTE : D0 * (T * E) = M0 * E)
    (hETE : E * (T * E) = c • E) :
    (D0 + z • E) * T * (D0 + y • E) + (D0 + z • E) * (M0 + (x * c) • 1) -
        (M0 + (x * c) • 1) * (D0 + y • E) =
      (D0 * T * D0 + D0 * M0 - M0 * D0) + (c * (z * y + x * (z - y))) • E := by
  simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc,
    smul_add, mul_one, one_mul, smul_smul, hETD, hDTE, hETE]
  module

/-- **The remainder identity** (`a19allocation:remainder`) over a general algebra. -/
theorem allocation_remainder_ring (D0 E T M0 X : A) (c e f d e' f' : R)
    (hETD : E * (T * D0) = -(E * M0)) (hDTE : D0 * (T * E) = M0 * E)
    (hETE : E * (T * E) = c • E)
    (hTB : (D0 + d • E + 2 • X) * T * (D0 + f' • E) +
        (D0 + d • E + 2 • X) * (M0 + (e' * c) • 1) - (M0 + (e' * c) • 1) * (D0 + f' • E) =
      (D0 + d • E) * T * (D0 + f • E) + (D0 + d • E) * (M0 + (e * c) • 1) -
        (M0 + (e * c) • 1) * (D0 + f • E)) :
    2 • (X * (T * D0 + M0 + f' • (T * E) + (e' * c) • 1)) =
      -((c * (d * (e' + f' - e - f) - e' * f' + e * f)) • E) := by
  have h1 := allocation_mixed_native D0 E T M0 c e' f' d hETD hDTE hETE
  have h2 := allocation_mixed_native D0 E T M0 c e f d hETD hDTE hETE
  have h3 : (D0 + d • E + 2 • X) * T * (D0 + f' • E) +
        (D0 + d • E + 2 • X) * (M0 + (e' * c) • 1) - (M0 + (e' * c) • 1) * (D0 + f' • E) =
      ((D0 + d • E) * T * (D0 + f' • E) + (D0 + d • E) * (M0 + (e' * c) • 1) -
        (M0 + (e' * c) • 1) * (D0 + f' • E)) +
      2 • (X * (T * D0 + M0 + f' • (T * E) + (e' * c) • 1)) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc,
      smul_add, mul_one, one_mul, nsmul_eq_mul]
    module
  rw [h3, h1, h2] at hTB
  have h5 : 2 • (X * (T * D0 + M0 + f' • (T * E) + (e' * c) • 1)) =
      (c * (d * f + e * (d - f))) • E - (c * (d * f' + e' * (d - f'))) • E := by
    rw [← sub_eq_zero] at hTB ⊢
    rw [← hTB]; abel
  rw [h5]
  module

end Ring

section Concrete

variable {w : ℕ}

/-- The common normalized native gap `E = δ e_0 ρ`. -/
noncomputable def allocGap (δ : CohField) (ρ : Fin (w + 1) → CohField) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  δ • Matrix.vecMulVec (Pi.single 0 1) ρ

/-- The bit combination `K` of the remainder identity. -/
noncomputable def allocK (d e f e' f' : CohField) : CohField :=
  d * (e' + f' - e - f) - e' * f' + e * f

/-- The operator `R_a = T_a D_0 + M_{D_0 e_a} + f' δ e_a ρ + e' δ ρ_a I` multiplying `X`. -/
noncomputable def allocRemainderOp (a : Fin (w + 1))
    (D0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (ρ : Fin (w + 1) → CohField)
    (δ e' f' : CohField) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  ordinaryStrideShift CohField (w + 1) a.val * D0 + connMat (fun k => D0 k a) +
    (f' * δ) • Matrix.vecMulVec (Pi.single a 1) ρ + (e' * δ * ρ a) • 1

theorem stride_shift_mulVec_zero (a : Fin (w + 1)) :
    ordinaryStrideShift CohField (w + 1) a.val *ᵥ (Pi.single 0 1 : Fin (w + 1) → CohField) =
      Pi.single a 1 := by
  funext i
  simp only [ordinaryStrideShift, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single (0 : Fin (w + 1))]
  · simp [Fin.ext_iff]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem connMat_mulVec_single_zero (v : Fin (w + 1) → CohField) :
    connMat v *ᵥ (Pi.single 0 1 : Fin (w + 1) → CohField) = v := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (0 : Fin (w + 1))]
  · have hi : i.val < w + 1 := i.isLt
    have hc : columnCoefficients v i.val = v i := by
      unfold columnCoefficients; simp [hi]
    simp [connMat, hc]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem allocGap_shift (a : Fin (w + 1)) (δ : CohField) (ρ : Fin (w + 1) → CohField) :
    ordinaryStrideShift CohField (w + 1) a.val * allocGap δ ρ =
      δ • Matrix.vecMulVec (Pi.single a 1) ρ := by
  rw [allocGap, Matrix.mul_smul, Matrix.mul_vecMulVec, stride_shift_mulVec_zero]

theorem allocGap_mul_self (a : Fin (w + 1)) (δ : CohField) (ρ : Fin (w + 1) → CohField) :
    allocGap δ ρ * (ordinaryStrideShift CohField (w + 1) a.val * allocGap δ ρ) =
      (δ * ρ a) • allocGap δ ρ := by
  rw [allocGap_shift, allocGap, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec]
  simp only [dotProduct_single_one, smul_smul, Matrix.vecMulVec_smul]
  congr 1
  ring

theorem connMat_gap_column (a : Fin (w + 1)) (D0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (δ : CohField) (ρ : Fin (w + 1) → CohField) (x : CohField) :
    connMat (fun k => (D0 + x • allocGap δ ρ) k a) =
      connMat (fun k => D0 k a) +
        (x * (δ * ρ a)) • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) := by
  have hv : (fun k => (D0 + x • allocGap δ ρ) k a) =
      (fun k => D0 k a) + (x * (δ * ρ a)) • (Pi.single 0 1 : Fin (w + 1) → CohField) := by
    funext k
    simp only [allocGap, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : connMat (Pi.single 0 1 : Fin (w + 1) → CohField) =
      (1 : CohField) • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) := by
    have := connMat_single_zero (w := w) (Pi.single 0 1) (fun j hj => by simp [hj])
    simpa using this
  rw [hv, connMat_add, connMat_smul, h1, one_smul]

/-- **The remainder identity** (`a19allocation:remainder`).  The native weighted-skew identity
`ρ (T_a D_0 + M_{D_0 e_a}) = 0` and the three-band equation, with the earlier actual pairs native
(`D_0 + e' E`, `D_0 + f' E`), the original pairs `D_0 + e E`, `D_0 + f E`, `D_0 + d E` and the
actual target difference `D_0 + d E + 2 X`, give `2 X R_a = -δ K ρ_a E`. -/
theorem allocation_remainder (a : Fin (w + 1))
    (D0 X Ds Dt Dm Dbs Dbt Dbm : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField) (δ e f d e' f' : CohField)
    (hskew : Matrix.vecMul ρ (ordinaryStrideShift CohField (w + 1) a.val * D0 +
      connMat (fun k => D0 k a)) = 0)
    (hDs : Ds = D0 + e' • allocGap δ ρ) (hDt : Dt = D0 + f' • allocGap δ ρ)
    (hDm : Dm = D0 + d • allocGap δ ρ + (2 : ℕ) • X)
    (hDbs : Dbs = D0 + e • allocGap δ ρ) (hDbt : Dbt = D0 + f • allocGap δ ρ)
    (hDbm : Dbm = D0 + d • allocGap δ ρ)
    (hTB : Dm * ordinaryStrideShift CohField (w + 1) a.val * Dt + Dm * connMat (fun k => Ds k a) -
        connMat (fun k => Ds k a) * Dt =
      Dbm * ordinaryStrideShift CohField (w + 1) a.val * Dbt +
        Dbm * connMat (fun k => Dbs k a) - connMat (fun k => Dbs k a) * Dbt) :
    (2 : ℕ) • (X * allocRemainderOp a D0 ρ δ e' f') =
      -((δ * allocK d e f e' f' * ρ a) • allocGap δ ρ) := by
  set T := ordinaryStrideShift CohField (w + 1) a.val with hT
  set E := allocGap δ ρ with hE
  set M0 := connMat (fun k => D0 k a) with hM0
  have hETD' : E * (T * D0 + M0) = 0 := by
    rw [hE, allocGap, Matrix.smul_mul, Matrix.vecMulVec_mul, hskew]
    simp
  have hETD : E * (T * D0) = -(E * M0) := by
    rw [mul_add] at hETD'
    exact eq_neg_of_add_eq_zero_left hETD'
  have hDTE : D0 * (T * E) = M0 * E := by
    rw [hT, hE, allocGap_shift, Matrix.mul_smul, Matrix.mul_vecMulVec, allocGap, Matrix.mul_smul,
      Matrix.mul_vecMulVec, hM0, connMat_mulVec_single_zero]
    have : D0 *ᵥ (Pi.single a 1 : Fin (w + 1) → CohField) = fun k => D0 k a := by
      funext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [this]
  have hETE := allocGap_mul_self (w := w) a δ ρ
  rw [hDs, hDt, hDm, hDbs, hDbt, hDbm, connMat_gap_column a D0 δ ρ e',
    connMat_gap_column a D0 δ ρ e] at hTB
  have key := allocation_remainder_ring (R := CohField) D0 E T M0 X (δ * ρ a) e f d e' f' hETD hDTE
    hETE hTB
  have hR : allocRemainderOp a D0 ρ δ e' f' =
      T * D0 + M0 + f' • (T * E) + (e' * (δ * ρ a)) • 1 := by
    rw [hT, hE, allocGap_shift, allocRemainderOp, smul_smul, mul_assoc]
  rw [hR, key]
  congr 1
  rw [allocK]
  ring_nf

/-- **The remainder identity for the head windows.**  The three-band equation of the head windows
at the grids `s`, `t`, `m = s + t` (`ThreeBandEquation`) in the native bit coordinates gives
`2 X R_a = -δ K ρ_a E`. -/
theorem allocation_remainder_headWin {F H : Diagram} {n p s t : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (a : Fin (w + 1))
    (hTB : ThreeBandEquation hFT hFrT hHT hHrT p w s t a)
    (D0 X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField) (δ e f d e' f' : CohField)
    (hskew : Matrix.vecMul ρ (ordinaryStrideShift CohField (w + 1) a.val * D0 +
      connMat (fun k => D0 k a)) = 0)
    (hDs : headWin hHT p w s - headWin hHrT p w s = D0 + e' • allocGap δ ρ)
    (hDt : headWin hHT p w t - headWin hHrT p w t = D0 + f' • allocGap δ ρ)
    (hDm : headWin hHT p w (s + t) - headWin hHrT p w (s + t) =
      D0 + d • allocGap δ ρ + (2 : ℕ) • X)
    (hDbs : headWin hFT p w s - headWin hFrT p w s = D0 + e • allocGap δ ρ)
    (hDbt : headWin hFT p w t - headWin hFrT p w t = D0 + f • allocGap δ ρ)
    (hDbm : headWin hFT p w (s + t) - headWin hFrT p w (s + t) = D0 + d • allocGap δ ρ) :
    (2 : ℕ) • (X * allocRemainderOp a D0 ρ δ e' f') =
      -((δ * allocK d e f e' f' * ρ a) • allocGap δ ρ) := by
  unfold ThreeBandEquation at hTB
  dsimp only at hTB
  exact allocation_remainder a D0 X _ _ _ _ _ _ ρ δ e f d e' f' hskew hDs hDt hDm hDbs hDbt hDbm hTB

end Concrete

end SkewRestorationBash
