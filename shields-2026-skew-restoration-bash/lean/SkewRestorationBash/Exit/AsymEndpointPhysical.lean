/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymEndpointProject
import SkewRestorationBash.OrdinaryNoTails

/-!
# The projected derivative of the physical whole onto the terminal block

The physical derivative of the normalized whole inverse at the raw `h_(ell+q)`, restricted to the
terminal block of width `db` and the first block of width `da`, is the rectangular path edge
`B_b T B_a + B_b 𝒲 - 𝒲 B_a`, where `B_a`, `B_b` are the diagonal blocks of the whole and `𝒲`
is the rectangular Toeplitz block of the driver column.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- **The projected derivative of the physical whole onto a narrower terminal block.** -/
theorem endpoint_project_physical (D : Diagram) {n : ℕ}
    (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {a da db ell q : ℕ}
    (hdb : db ≤ da) (ha : a + da ≤ n + 1) (hb : a + ell + db ≤ n + 1)
    (hend : a + ell + db = n + 1) (hq0 : 0 < ell + q) (hq1 : ell + q < n + 1)
    (cL : HasPhysicalSquareCutBefore D a) (cU : HasPhysicalSquareCutBefore D ell) :
    let Q := emptyRibbonPhysicalQ D hD
    let u : Fin (n + 1) := ⟨ell + q, hq1⟩
    let c := columnCoefficients (Q *ᵥ Pi.single u 1)
    (matrixDerivative (rawLetterDerivation (ell + q)) Q).submatrix
        (strideWindow hb) (strideWindow ha) =
      Q.submatrix (strideWindow hb) (strideWindow hb) * rectShift CohField db da q *
          Q.submatrix (strideWindow ha) (strideWindow ha) +
        Q.submatrix (strideWindow hb) (strideWindow hb) *
          rectConn (fun r => c (ell + r)) db da -
        rectConn (fun r => c (ell + r)) db da *
          Q.submatrix (strideWindow ha) (strideWindow ha) := by
  intro Q u c
  let P := (cellProfile D).2
  have hl := no_tail_normalized_cut D hD cL
  have hd := no_tail_normalized_cut D hD cU
  have hEq := (physical_embedded_inverse_identities (wholeProperRows P hD) (wholeProperCols P hD)
    (wholeProperInverse P) (whole_proper_cols_ne_zero P hD) u (by simpa [u] using hq0)
    (whole_proper_inverse_laws P hD).1 (whole_proper_inverse_laws P hD).2).2.2.1
  have hshift : physicalShift (n + 1) u.val = ordinaryStrideShift CohField (n + 1) u.val := by
    apply Matrix.ext
    intro i j
    exact physical_shift_apply u.val i j
  rw [hshift, ← add_sub_assoc] at hEq
  have hEq' : matrixDerivative (rawLetterDerivation (ell + q)) Q =
      Q * ordinaryStrideShift CohField (n + 1) (ell + q) * Q +
        Q * Shields.toeplitzLower c (n + 1) - Shields.toeplitzLower c (n + 1) * Q := hEq
  rw [hEq']
  have hLeft : ∀ (k : Fin (n + 1)) (j : Fin da), k.val < a → Q k (strideWindow ha j) = 0 :=
    fun k j hk => hl k _ hk (by change a ≤ a + j.val; omega)
  have hRight : ∀ (i : Fin db) (k : Fin (n + 1)), a + ell + db ≤ k.val →
      Q (strideWindow hb i) k = 0 := fun i k hk => absurd k.isLt (by omega)
  have hcut : ∀ i : Fin (n + 1), i.val < ell → Q i u = 0 :=
    fun k hk => hd k u hk (by change ell ≤ ell + q; omega)
  exact rect_stride_project Q c q ha hb hdb hLeft hRight
    (ordinary_stride_driver_prefix Q u hcut)

end SkewRestorationBash
