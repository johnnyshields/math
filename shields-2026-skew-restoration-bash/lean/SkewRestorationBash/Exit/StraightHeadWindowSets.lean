/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadProperWindows

/-!
# Window determinants of the proper physical square as flag-set determinants

A window `[a, b)` of the proper physical square of a profile whose row and column flags are
balanced there has the determinant of the gap square on the sorted flags inside the window.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField letterOf)

open scoped Classical in
/-- The row flags of the proper square lying in `[a, b)`. -/
noncomputable def properWindowRows {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a b : ℕ) : Finset (Fin (n + 1)) :=
  (Finset.univ.filter fun i : Fin r => a ≤ (wholeProperRows P hT i).val ∧
    (wholeProperRows P hT i).val < b).image (wholeProperRows P hT)

open scoped Classical in
/-- The column flags of the proper square belonging to the same positions as the rows in
`[a, b)`. -/
noncomputable def properWindowCols {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a b : ℕ) : Finset (Fin (n + 1)) :=
  (Finset.univ.filter fun i : Fin r => a ≤ (wholeProperRows P hT i).val ∧
    (wholeProperRows P hT i).val < b).image (wholeProperCols P hT)

theorem wholeProperRows_strictAnti {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    StrictAnti fun i => (wholeProperRows P hT i).val := by
  intro i j hij
  have h := P.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hij)
  have h1 := whole_proper_row_int P hT i
  have h2 := whole_proper_row_int P hT j
  change wholeProperRowFlags P j < wholeProperRowFlags P i at h
  show (wholeProperRows P hT j).val < (wholeProperRows P hT i).val
  omega

theorem wholeProperCols_strictAnti {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    StrictAnti fun i => (wholeProperCols P hT i).val := by
  intro i j hij
  have h := P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hij)
  have h1 := whole_proper_col_int P hT i
  have h2 := whole_proper_col_int P hT j
  change wholeProperColFlags P j < wholeProperColFlags P i at h
  show (wholeProperCols P hT j).val < (wholeProperCols P hT i).val
  omega

open scoped Classical in
/-- A balanced window of the proper physical square is the sorted flag-set determinant. -/
theorem proper_window_det_eq_setDetK {r n : ℕ} (P : Profile r)
    (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (a b : ℕ)
    (hcw : ∀ i, (a ≤ (wholeProperRows P hT i).val ∧ (wholeProperRows P hT i).val < b) ↔
      (a ≤ (wholeProperCols P hT i).val ∧ (wholeProperCols P hT i).val < b)) :
    ∃ (k : ℕ) (hR : (properWindowRows P hT a b).card = k)
      (hC : (properWindowCols P hT a b).card = k),
      blockDet (Matrix.of fun i j : Fin r =>
          letterOf physicalLetters (((wholeProperRows P hT i).val : ℤ) -
            ((wholeProperCols P hT j).val : ℤ)))
        (fun i => a ≤ (wholeProperRows P hT i).val ∧ (wholeProperRows P hT i).val < b) =
      setDetK (properWindowRows P hT a b) (properWindowCols P hT a b) k hR hC := by
  have hinjR : Function.Injective (wholeProperRows P hT) := (wholeProperRows P hT).injective
  have hinjC : Function.Injective (wholeProperCols P hT) := (wholeProperCols P hT).injective
  have hR : ((windowSet (fun i => (wholeProperRows P hT i).val) a b).image
      (wholeProperRows P hT)).card = (windowSet (fun i => (wholeProperRows P hT i).val) a b).card :=
    Finset.card_image_of_injective _ hinjR
  have hC : ((windowSet (fun i => (wholeProperRows P hT i).val) a b).image
      (wholeProperCols P hT)).card = (windowSet (fun i => (wholeProperRows P hT i).val) a b).card :=
    Finset.card_image_of_injective _ hinjC
  have := blockDet_window_setDetK (wholeProperRows P hT) (wholeProperCols P hT)
    (wholeProperRows_strictAnti P hT) (wholeProperCols_strictAnti P hT) a b hcw hR hC
  exact ⟨_, hR, hC, this⟩

end SkewRestorationBash
