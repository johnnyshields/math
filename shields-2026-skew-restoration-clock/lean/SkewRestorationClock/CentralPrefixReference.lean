/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.PrefixSquare
import SkewRestorationClock.CentralGapBoardWindow
import SkewRestorationClock.CentralPhysicalEnergy

/-!
# The paired reference on exact physical prefixes

The four prefix gauges are actual creation solves. A connected whole
observation identifies their paired products at the already proved cuts.
The resulting normalized sum includes the zeroth column, which is obtained
from the fixed unit rather than a zeroth raw derivative.
-/

open scoped Matrix

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

private theorem prefix_pair_coefficients {D : Diagram} {p : ℕ}
    (cD : HasPhysicalSquareCutBefore D (p + 1))
    (cDr : HasPhysicalSquareCutBefore (rotate D) (p + 1))
    (i : Fin (p + 1)) :
    let A := prefixPhysicalCap (chartBeta D) (profileBetaDiagram_connected _) cD
    let B := prefixPhysicalCap (chartBeta (rotate D)) (profileBetaDiagram_connected _) cDr
    truncatedMul (coframeCoefficients B.gauge) (coframeCoefficients A.gauge) i =
      positiveRawEmbedding
        ((cellPhysicalCoframe (rotate D) * cellPhysicalCoframe D).coeff i.val) := by
  dsimp only
  have hA : coframeCoefficients
      (prefixPhysicalCap (chartBeta D) (profileBetaDiagram_connected _) cD).gauge =
        fun j => ((cellPhysicalCoframe D).map positiveRawEmbedding).coeff j.val := by
    funext j
    rw [Polynomial.coeff_map]
    exact prefix_physical_cap_coframe (chartBeta D) _ cD j
  have hB : coframeCoefficients
      (prefixPhysicalCap (chartBeta (rotate D)) (profileBetaDiagram_connected _) cDr).gauge =
        fun j => ((cellPhysicalCoframe (rotate D)).map positiveRawEmbedding).coeff j.val := by
    funext j
    rw [Polynomial.coeff_map]
    exact prefix_physical_cap_coframe (chartBeta (rotate D)) _ cDr j
  rw [hA, hB, truncated_mul_polynomial_coeff, ← Polynomial.map_mul, Polynomial.coeff_map]

/-- The complete normalized sum on the two true prefix squares is paired
by the connected whole observation. Here the cuts are supplied separately
from the coframe observation and all literal prefix flags are retained. -/
theorem original_paired_prefix_normalized_eq {D E : Diagram} {p : ℕ}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (hwhole : cellSchur D = cellSchur E)
    (hp : p + 1 ≤ span D)
    (cD : HasPhysicalSquareCutBefore D (p + 1))
    (cDr : HasPhysicalSquareCutBefore (rotate D) (p + 1))
    (cE : HasPhysicalSquareCutBefore E (p + 1))
    (cEr : HasPhysicalSquareCutBefore (rotate E) (p + 1)) :
    let A := prefixPhysicalCap (chartBeta D) (profileBetaDiagram_connected _) cD
    let B := prefixPhysicalCap (chartBeta (rotate D)) (profileBetaDiagram_connected _) cDr
    let U := prefixPhysicalCap (chartBeta E) (profileBetaDiagram_connected _) cE
    let V := prefixPhysicalCap (chartBeta (rotate E)) (profileBetaDiagram_connected _) cEr
    B.normalized + A.normalized = V.normalized + U.normalized := by
  dsimp only
  apply normalized_pair_eq_of_truncated_product
  funext i
  rw [prefix_pair_coefficients cD cDr i, prefix_pair_coefficients cE cEr i]
  exact congrArg positiveRawEmbedding
    (original_paired_coframe_product_before_cut hD hE hwhole hp i.val i.isLt).symm

/-- The two complete physical flag sets determine the actual weak inverse. -/
theorem gap_board_eq_of_complete_flags {d : ℕ}
    (A B : OrdinaryGapBoard (physicalRawMatrix (d + 1)))
    (hr : A.rows = B.rows) (hc : A.cols = B.cols) : A = B := by
  obtain ⟨ar, ac, av, aright, aleft⟩ := A
  obtain ⟨br, bc, bv, bright, bleft⟩ := B
  change ar = br at hr
  change ac = bc at hc
  subst br
  subst bc
  let R := (physicalRawMatrix (d + 1)).submatrix
    (Subtype.val : ↥ar → Fin (d + 1)) (Subtype.val : ↥ac → Fin (d + 1))
  have hrb : R * bv = 1 := bright
  have hla : av * R = 1 := aleft
  have he : av = bv := by
    calc
      _ = av * 1 := (Matrix.mul_one av).symm
      _ = av * (R * bv) := by rw [hrb]
      _ = _ := by rw [← Matrix.mul_assoc, hla, Matrix.one_mul]
  subst bv
  rfl

private theorem prefix_cut_matches_original_ordinals {D : Diagram} {n a : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hA : HasPhysicalSquareCutBefore D a) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hTop i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hTop i).val) a := by
  intro i
  change (wholeProperRows (cellProfile D).2 hTop i).val < a ↔
    (wholeProperCols (cellProfile D).2 hTop i).val < a
  rw [grid_row_coordinates, grid_col_coordinates]
  exact hA i

/-- The actual physical p-cap is precisely the complete p-window of the
true proper inverse. Equality of inverse matrices is obtained from equality
of both entire flag lists at that window, not by matching determinant or rank. -/
theorem prefix_negative_inverse_eq_original_cut {D : Diagram} {n p : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hw : 0 + (p + 1) ≤ n + 1)
    (cD : HasPhysicalSquareCutBefore D (p + 1)) :
    let A := prefixPhysicalCap (chartBeta D) (profileBetaDiagram_connected _) cD
    let G := wholePhysicalCoframeCap (cellProfile D).2 hTop
    A.negativeInverse = G.negativeInverse.submatrix (strideWindow hw) (strideWindow hw) := by
  let A := prefixPhysicalCap (chartBeta D) (profileBetaDiagram_connected _) cD
  let P := (cellProfile D).2
  let r := wholeProperRows P hTop
  let c := wholeProperCols P hTop
  have c₀ : HasPhysicalSquareCutBefore D 0 := fun _ => by simp
  have c₁ : HasPhysicalSquareCutBefore D (0 + (p + 1)) := by simpa only [Nat.zero_add] using cD
  have h := whole_proper_inverse_laws P hTop
  obtain ⟨B, hB, hr, hc⟩ := central_gap_board_of_physical_cuts hw r c
    (wholeProperInverse P) h.1 h.2 (prefix_cut_matches_original_ordinals hTop c₀)
    (prefix_cut_matches_original_ordinals hTop c₁)
  let V : OrdinaryGapBoard (physicalRawMatrix (p + 1)) :=
    ⟨A.rows, A.cols, A.inverse, A.raw_mul_inverse, A.inverse_mul_raw⟩
  have hr' (j : Fin (p + 1)) :
      strideWindow hw j ∈ Set.range r ↔ j.val ∈ Set.range (rowPos (chartBeta D)) := by
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hx := congrArg Fin.val hi
      change (r i).val = 0 + j.val at hx
      rw [show (r i).val = rowPos (chartBeta D) i from grid_row_coordinates P hTop i,
        Nat.zero_add] at hx
      exact hx
    · rintro ⟨i, hi⟩
      refine ⟨i, Fin.ext ?_⟩
      change (r i).val = 0 + j.val
      rw [show (r i).val = rowPos (chartBeta D) i from grid_row_coordinates P hTop i,
        Nat.zero_add]
      exact hi
  have hc' (j : Fin (p + 1)) :
      strideWindow hw j ∈ Set.range c ↔ j.val ∈ Set.range (colPos (chartBeta D)) := by
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hx := congrArg Fin.val hi
      change (c i).val = 0 + j.val at hx
      rw [show (c i).val = colPos (chartBeta D) i from grid_col_coordinates P hTop i,
        Nat.zero_add] at hx
      exact hx
    · rintro ⟨i, hi⟩
      refine ⟨i, Fin.ext ?_⟩
      change (c i).val = 0 + j.val
      rw [show (c i).val = colPos (chartBeta D) i from grid_col_coordinates P hTop i,
        Nat.zero_add]
      exact hi
  have hrows : V.rows = B.rows := by
    ext j
    exact (prefix_flag_membership (chartBeta D) (profileBetaDiagram_connected _) cD j).1.trans
      ((hr j).trans (hr' j)).symm
  have hcols : V.cols = B.cols := by
    ext j
    exact (prefix_flag_membership (chartBeta D) (profileBetaDiagram_connected _) cD j).2.trans
      ((hc j).trans (hc' j)).symm
  have hV : V = B := gap_board_eq_of_complete_flags V B hrows hcols
  change V.physicalInverse = (wholePhysicalCoframeCap P hTop).negativeInverse.submatrix
    (strideWindow hw) (strideWindow hw)
  rw [hV, grid_whole_inverse_eq P hTop]
  exact hB

/-- An actual earlier square cut remains a physical inverse cut of the
original p-cap. The p-cap is not reconstructed from a central-only solve. -/
theorem prefix_negative_inverse_cut_of_original {D : Diagram} {n p a : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hw : 0 + (p + 1) ≤ n + 1)
    (cD : HasPhysicalSquareCutBefore D (p + 1)) (cA : HasPhysicalSquareCutBefore D a) :
    let A := prefixPhysicalCap (chartBeta D) (profileBetaDiagram_connected _) cD
    HasPhysicalInverseCut A.negativeInverse a := by
  let A := prefixPhysicalCap (chartBeta D) (profileBetaDiagram_connected _) cD
  let P := (cellProfile D).2
  have h := whole_proper_inverse_laws P hTop
  have he := physical_embedded_inverse_has_cut (wholeProperRows P hTop) (wholeProperCols P hTop)
    (wholeProperInverse P) a (prefix_cut_matches_original_ordinals hTop cA) h.1 h.2
  change HasPhysicalInverseCut A.negativeInverse a
  rw [prefix_negative_inverse_eq_original_cut hTop hw cD, grid_whole_inverse_eq]
  intro i j hi hj
  exact he (strideWindow hw i) (strideWindow hw j)
    (by change 0 + i.val < a; simpa only [Nat.zero_add] using hi)
    (by change a ≤ 0 + j.val; simpa only [Nat.zero_add] using hj)

end SkewRestorationClock
