/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCapPair
import SkewRestorationBash.Exit.StraightHeadWindowSets

/-!
# The proper determinant of a connected diagram is `κ`

The proper physical square of a connected diagram is the actual raw square of its proper weak
cap, so its determinant is the image of the complete Jacobi–Trudi determinant `detA`, and
coequal diagrams have the same one.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.CapRecognition (WeakCap)

theorem proper_cap_bound {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (i : Fin r) :
    (profileProperCap P).X i < ((n + 1 : ℕ) : ℤ) := by
  have h := P.xi_strictAnti (Fin.succ_pos i)
  rw [hT] at h
  exact h

theorem wholeProperRows_eq_weakCap {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    wholeProperRows P hT = weakCapRowEmbedding (profileProperCap P) (proper_cap_bound P hT) := by
  ext i
  have h1 := whole_proper_row_int P hT i
  have h2 := weak_cap_row_embedding_int (profileProperCap P) (proper_cap_bound P hT) i
  change (wholeProperRows P hT i).val = (weakCapRowEmbedding (profileProperCap P)
    (proper_cap_bound P hT) i).val
  have : ((wholeProperRows P hT i).val : ℤ) = ((weakCapRowEmbedding (profileProperCap P)
    (proper_cap_bound P hT) i).val : ℤ) := h1.trans h2.symm
  exact_mod_cast this

theorem wholeProperCols_eq_weakCap {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    wholeProperCols P hT = weakCapColEmbedding (profileProperCap P) (proper_cap_bound P hT) := by
  ext i
  have h1 := whole_proper_col_int P hT i
  have h2 := weak_cap_col_embedding_int (profileProperCap P) (proper_cap_bound P hT) i
  change (wholeProperCols P hT i).val = (weakCapColEmbedding (profileProperCap P)
    (proper_cap_bound P hT) i).val
  have : ((wholeProperCols P hT i).val : ℤ) = ((weakCapColEmbedding (profileProperCap P)
    (proper_cap_bound P hT) i).val : ℤ) := h1.trans h2.symm
  exact_mod_cast this

/-- The proper physical square of a profile is the actual raw square of its proper cap. -/
theorem proper_square_det_eq_detA {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    ((physicalRawMatrix (n + 1)).submatrix (wholeProperRows P hT) (wholeProperCols P hT)).det =
      completeIntoCohField (profileProperCap P).detA := by
  rw [wholeProperRows_eq_weakCap P hT, wholeProperCols_eq_weakCap P hT]
  exact weakCapRawSubmatrix_det_eq (profileProperCap P) (proper_cap_bound P hT)

/-- Coequal connected diagrams have the same proper physical determinant `κ`. -/
theorem proper_square_det_eq_of_cellSchur_eq {D E : Diagram} {n m : ℕ} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (h : cellSchur D = cellSchur E)
    (hTD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTE : (cellProfile E).2.xi 0 = ((m + 1 : ℕ) : ℤ)) :
    ((physicalRawMatrix (n + 1)).submatrix (wholeProperRows (cellProfile D).2 hTD)
        (wholeProperCols (cellProfile D).2 hTD)).det =
      ((physicalRawMatrix (m + 1)).submatrix (wholeProperRows (cellProfile E).2 hTE)
        (wholeProperCols (cellProfile E).2 hTE)).det := by
  rw [proper_square_det_eq_detA, proper_square_det_eq_detA,
    (properCap_detA_eq_of_cellSchur_eq hD hE h).2]

end SkewRestorationBash
