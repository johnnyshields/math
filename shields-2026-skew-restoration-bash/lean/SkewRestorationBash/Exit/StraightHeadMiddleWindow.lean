/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadWindowProduct
import SkewRestorationBash.Exit.StraightHeadKappa
import SkewRestorationBash.IndividualMiddle

/-!
# The central window of the proper square is the middle of the proper cap

The window `[w + 1, p)` of the proper physical square of a profile has the determinant of the
actual middle of its proper weak cap.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField letterOf)

theorem properWindowDet_eq_middle {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (p w : ℕ) (hpn : p ≤ n + 1) :
    properWindowDet P hT (w + 1) p =
      completeIntoCohField (middleWeakCap (profileProperCap P) p w).detA := by
  classical
  set B := profileProperCap P with hB
  set mid := middleWeakCap B p w with hmid
  have hb : ∀ i, mid.X i < ((n + 1 : ℕ) : ℤ) := by
    intro i
    have : mid.X i < (p : ℤ) := (Finset.mem_filter.mp
      (Finset.orderEmbOfFin_mem (middleSlots B p w) rfl i)).2
    have h2 : p ≤ n + 1 := hpn
    omega
  rw [← weakCapRawSubmatrix_det_eq mid hb]
  have hmem : ∀ i, i ∈ middleSlots B p w ↔
      (w + 1 ≤ (wholeProperRows P hT i).val ∧ (wholeProperRows P hT i).val < p) := by
    intro i
    have h := whole_proper_row_int P hT i
    simp only [middleSlots, Finset.mem_filter, Finset.mem_univ, true_and]
    have hX : B.X i = wholeProperRowFlags P i := rfl
    rw [hX]
    omega
  let e : Fin (middleSlots B p w).card ≃
      {i : Fin r // w + 1 ≤ (wholeProperRows P hT i).val ∧ (wholeProperRows P hT i).val < p} :=
    ((middleSlots B p w).orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight (fun i => hmem i))
  unfold properWindowDet blockDet
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.toSquareBlockProp,
    weakCapRawSubmatrix, physical_raw_matrix_apply, weak_cap_row_embedding_int,
    weak_cap_col_embedding_int]
  have h1 := whole_proper_row_int P hT (e i).1
  have h2 := whole_proper_col_int P hT (e j).1
  change letterOf physicalLetters (((wholeProperRows P hT (e i).1).val : ℤ) -
    ((wholeProperCols P hT (e j).1).val : ℤ)) = _
  rw [h1, h2]
  rfl

end SkewRestorationBash
