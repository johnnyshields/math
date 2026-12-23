/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsZeroRow

/-!
# A zero first row excludes the actual initial port

Use the original northeast rank increment at the physical start. Earlier
outputs and later inputs are excluded by the two actual cuts, not by a
putative local chart. A paired zero row therefore removes the original flag.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField colPos colPos_cast)
open SkewAreaInduction (profileBetaDiagram)

/-- A complete zero first row on the actual marked window implies that its
original initial column flag is absent. This holds even for a split panel. -/
theorem ordinary_no_tail_actual_first_column_absent {n a d : ℕ} (D : NoTailRead n)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (hd : 0 < d)
    (h : a + d ≤ n + 1)
    (cL : HasPhysicalSquareCutBefore D.diagram a)
    (cR : HasPhysicalSquareCutBefore D.diagram (a + d))
    (hz : ∀ j : Fin d, D.Q (strideWindow h ⟨0, hd⟩) (strideWindow h j) = 0) :
    Yw D.diagram (a : ℤ) = 0 := by
  let P := (cellProfile D.diagram).2
  let rows := wholeProperRows P D.top
  let cols := wholeProperCols P D.top
  let B := wholeProperInverse P
  let H := physicalRawMatrix (n + 1)
  let g := wholeCreationCoefficients P D.top
  have hg : g 0 = 1 := embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P D.top)
  let G := toeplitzGaugeUnit (n + 1) hg
  let c : Fin (n + 1) := strideWindow h ⟨0, hd⟩
  have hc : c.val = a := by
    change a + 0 = a
    exact Nat.add_zero a
  have hQ (i j : Fin (n + 1)) (hi : i ≤ c) (hj : c ≤ j) : D.Q i j = 0 := by
    rcases lt_or_eq_of_le hi with hi | rfl
    · exact no_tail_normalized_cut D.diagram D.top cL i j
        (by have ht := Fin.lt_def.mp hi; omega)
        (by have ht := Fin.le_def.mp hj; omega)
    · by_cases ht : j.val < a + d
      · have hlow : a ≤ j.val := by have he := Fin.le_def.mp hj; omega
        let q : Fin d := ⟨j.val - a, by omega⟩
        have hq : strideWindow h q = j := by
          apply Fin.ext
          change a + (j.val - a) = j.val
          omega
        rw [← hq]
        exact hz q
      · exact no_tail_normalized_cut D.diagram D.top cR c j (by omega) (by omega)
  have hNE : D.Q.toBlock (· ≤ c) (c ≤ ·) = 0 := by
    apply Matrix.ext
    intro i j
    exact hQ _ _ i.property j.property
  have hH : H.IsLowerTriangular := by
    intro i j hij
    change Shields.toeplitzLower physicalLetters (n + 1) i j = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  have hG : (G : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).IsLowerTriangular := by
    intro i j hij
    change Shields.toeplitzLower g (n + 1) i j = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  have hInc := normalized_embedded_output_rank_increment rows cols H hH B
    (whole_proper_inverse_laws P D.top).2 G hG c
  change (D.Q.toBlock (· ≤ c) (c ≤ ·)).rank - (D.Q.toBlock (· < c) (c ≤ ·)).rank =
    if c ∈ Set.range cols then 1 else 0 at hInc
  have habs : c ∉ Set.range cols := by
    intro hi
    rw [hNE, Matrix.rank_zero, Nat.zero_sub, ite_eq_left hi] at hInc
    omega
  have haN : a ≤ span D.diagram := by
    have he := (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
    exact_mod_cast (show (a : ℤ) ≤ (span D.diagram : ℤ) by rw [he]; omega)
  rcases Yw_bit hD (by positivity : (0 : ℤ) ≤ a) (by exact_mod_cast haN) with he | he
  · exact he
  · have hExists := (proper_column_exists_iff_closed_word hD ha haN).mpr he
    obtain ⟨i, hi⟩ := hExists
    change colPos (profileBetaDiagram P) i = a at hi
    have hInt := colPos_cast (profileBetaDiagram P) i
    change (colPos (profileBetaDiagram P) i : ℤ) =
      wholeProperColFlags P i - P.zeta (Fin.last _) at hInt
    rw [P.zeta_last, sub_zero, hi] at hInt
    have hVal : (cols i).val = a := by
      exact_mod_cast (whole_proper_col_int P D.top i).trans hInt.symm
    exact (habs ⟨i, Fin.ext (hVal.trans hc.symm)⟩).elim

end SkewRestorationBash
