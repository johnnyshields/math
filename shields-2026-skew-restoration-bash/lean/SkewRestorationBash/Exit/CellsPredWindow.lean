/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEndBlock
import SkewRestorationBash.Exit.CellsTerminalHead
import SkewRestorationBash.Exit.CellsKerEdge

/-!
# The head window at a grid where a full cell ends, on the kernel of its input row

If a full cell of the read occupies `c + [0, p + w]` with `c + p = t p`, the head window of the read at
grid `t` acts on a vector `v` with `Σ_j [z^{w-j}]T · v_j = 0` as the normalized terminal proper block
of the cell, in the gauge of the first `w + 1` coefficients of the whole coframe.  The mate and the
source, with equal terminal proper blocks and equal whole coefficients through `w`, therefore have the
same head window on that kernel.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The window of a Toeplitz unit is the Toeplitz unit of the shorter length. -/
theorem toeplitz_window_eq {S p w : ℕ} (hpw : p + w = S) (g : PowerSeries CohField)
    (hlow : (powerSeriesToeplitz (R := CohField) S g).IsLowerTriangular) :
    (powerSeriesToeplitz (R := CohField) S g).submatrix
        (strideWindow (a := p) (by omega : p + (w + 1) ≤ S + 1))
        (strideWindow (a := p) (by omega : p + (w + 1) ≤ S + 1)) =
      powerSeriesToeplitz (R := CohField) w g := by
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n g) (S + 1) (strideWindow _ i)
      (strideWindow _ j) = Shields.toeplitzLower (fun n => PowerSeries.coeff n g) (w + 1) i j
  simp only [Shields.toeplitzLower_apply, strideWindow]
  by_cases h : j.val ≤ i.val
  · rw [if_pos (by omega), if_pos h]
    congr 2
    omega
  · rw [if_neg (by omega), if_neg h]

theorem lower_of_toeplitz_ps {S : ℕ} (g : PowerSeries CohField) :
    (powerSeriesToeplitz (R := CohField) S g).IsLowerTriangular := by
  intro i j hij
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n g) (S + 1) i j = 0
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]

/-- The head window at grid `t`, where the cell of the receipt ends, on the kernel of the input row of
the cell. -/
theorem receipt_pred_window_ker {η : MarkedInner} {D : Diagram} {n c t : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := η.period.toNat) hTop hw)
    (hct : c + η.period.toNat = t * η.period.toNat)
    (hk : t * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (v : Fin (η.width + 1) → CohField)
    (hρ : ∑ j : Fin (η.width + 1),
      PowerSeries.coeff (η.width - j.val) (centralNativeCellProduct η) * v j = 0)
    (hpw : η.width < η.period.toNat) (i : Fin (η.width + 1)) :
    ∑ j : Fin (η.width + 1), headWin hTop η.period.toNat η.width t i j * v j =
      ∑ j : Fin (η.width + 1), normalizedInverse
        (Units.map (powerSeriesToeplitz (η.width)).toMonoidHom
          (gridCoframeUnit (wholePhysicalCoframeCap (cellProfile D).2 hTop)))
        (A.cell.window.proper.submatrix
          (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
            η.period.toNat + η.width + 1))
          (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
            η.period.toNat + η.width + 1))) i j * v j := by
  set W := wholePhysicalCoframeCap (cellProfile D).2 hTop with hW
  set g := gridCoframeUnit W with hg
  -- the input row of the cell
  have hown : ∀ i < η.period.toNat, PowerSeries.coeff i (g : PowerSeries CohField) =
      PowerSeries.coeff i A.cell.forward := by
    intro i hi
    change PowerSeries.coeff i (PowerSeries.mk W.coefficients) = _
    rw [PowerSeries.coeff_mk]
    exact A.cell.own_prefix i hi
  have hin : ∀ j < η.period.toNat, PowerSeries.coeff j (A.cell.backward * (g : PowerSeries CohField)) =
      PowerSeries.coeff j (centralNativeCellProduct η) := by
    intro j hj
    have h1 : PowerSeries.coeff j (A.cell.backward * (g : PowerSeries CohField)) =
        PowerSeries.coeff j (A.cell.backward * A.cell.forward) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [hown _ (by omega)]
    rw [h1, mul_comm]
    exact A.cell.paired_product j hj
  have hρ' : ∑ j : Fin (η.width + 1),
      PowerSeries.coeff (η.width - j.val) (A.cell.backward * (g : PowerSeries CohField)) * v j = 0 := by
    rw [← hρ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hin _ (by omega)]
  have hGl : (W.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).IsLowerTriangular := by
    intro a b hab
    change Shields.toeplitzLower W.coefficients (n + 1) a b = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show a.val < b.val from hab))]
  have h1 := end_block_ker (c := c) (p := η.period.toNat) (w := η.width) (l := η.period.toNat) hw A.cell.window W.gauge g hGl
    (grid_window_gauge hw W) v hρ' i
  -- the window
  have e1 : ∀ j : Fin (η.width + 1), headWin hTop η.period.toNat η.width t i j =
      normalizedInverse W.gauge W.negativeInverse ⟨c + η.period.toNat + i.val, by omega⟩
        ⟨c + η.period.toNat + j.val, by omega⟩ := by
    intro j
    unfold headWin
    rw [cellsWin_pos hTop hk]
    simp only [Matrix.submatrix_apply]
    change normalizedInverse W.gauge W.negativeInverse _ _ = _
    congr 1 <;> exact Fin.ext (by simp only [strideWindow]; omega)
  simp only [e1]
  refine h1.trans ?_
  -- restrict the proper board to the terminal window
  have hU : ((Units.map (powerSeriesToeplitz (η.period.toNat + η.width)).toMonoidHom g :
      (Matrix (Fin (η.period.toNat + η.width + 1)) (Fin (η.period.toNat + η.width + 1)) CohField)ˣ) :
      Matrix (Fin (η.period.toNat + η.width + 1)) (Fin (η.period.toNat + η.width + 1)) CohField).IsLowerTriangular :=
    lower_of_toeplitz_ps (S := η.period.toNat + η.width) (g : PowerSeries CohField)
  have hcutP : HasPhysicalInverseCut A.cell.window.proper η.period.toNat := A.cell.window.private_cut
  have hnr := normalized_regular_window (start := η.period.toNat) (len := η.width + 1)
    (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1) (Units.map (powerSeriesToeplitz (η.period.toNat + η.width)).toMonoidHom g)
    A.cell.window.proper hU hcutP (fun a b ha hb => absurd hb (by have := b.isLt; omega))
  have hUK : regularWindowGauge (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      (Units.map (powerSeriesToeplitz (η.period.toNat + η.width)).toMonoidHom g) hU =
      Units.map (powerSeriesToeplitz η.width).toMonoidHom g := by
    apply Units.ext
    exact toeplitz_window_eq rfl (g : PowerSeries CohField) hU
  rw [hUK] at hnr
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have := congrArg (fun A : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField => A i j) hnr
  exact this

/-- The mate and the source, with equal terminal proper blocks of their cells and equal whole
coefficients through `w`, have the same head window on the kernel at a grid where a cell ends. -/
theorem pred_window_eq {η : MarkedInner} {D D' : Diagram} {n n' c c' t : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hTop' : (cellProfile D').2.xi 0 = ((n' + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    {hw' : c' + ((η.period.toNat + η.width) + 1) ≤ n' + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := η.period.toNat) hTop hw)
    (A' : CentralOccupiedGridReceipt η (c := c') (l := η.period.toNat) hTop' hw')
    (hct : c + η.period.toNat = t * η.period.toNat) (hct' : c' + η.period.toNat = t * η.period.toNat)
    (hk : t * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hk' : t * η.period.toNat + 0 + (η.width + 1) ≤ n' + 1)
    (v : Fin (η.width + 1) → CohField)
    (hρ : ∑ j : Fin (η.width + 1),
      PowerSeries.coeff (η.width - j.val) (centralNativeCellProduct η) * v j = 0)
    (hpw : η.width < η.period.toNat)
    (hcoef : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 hTop).coefficients k =
      (wholePhysicalCoframeCap (cellProfile D').2 hTop').coefficients k)
    (hblock : A.cell.window.proper.submatrix
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1))
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1)) =
      A'.cell.window.proper.submatrix
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1))
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1))) (i : Fin (η.width + 1)) :
    ∑ j : Fin (η.width + 1), headWin hTop η.period.toNat η.width t i j * v j =
      ∑ j : Fin (η.width + 1), headWin hTop' η.period.toNat η.width t i j * v j := by
  rw [receipt_pred_window_ker A hct hk v hρ hpw i, receipt_pred_window_ker A' hct' hk' v hρ hpw i,
    hblock]
  have hU : (Units.map (powerSeriesToeplitz η.width).toMonoidHom
      (gridCoframeUnit (wholePhysicalCoframeCap (cellProfile D).2 hTop))) =
      Units.map (powerSeriesToeplitz η.width).toMonoidHom
        (gridCoframeUnit (wholePhysicalCoframeCap (cellProfile D').2 hTop')) := by
    apply Units.ext
    apply Matrix.ext
    intro a b
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k
        (PowerSeries.mk (wholePhysicalCoframeCap (cellProfile D).2 hTop).coefficients))
        (η.width + 1) a b =
      Shields.toeplitzLower (fun k => PowerSeries.coeff k
        (PowerSeries.mk (wholePhysicalCoframeCap (cellProfile D').2 hTop').coefficients))
        (η.width + 1) a b
    simp only [Shields.toeplitzLower_apply, PowerSeries.coeff_mk]
    by_cases h : b.val ≤ a.val
    · rw [if_pos h, if_pos h]
      exact hcoef _ (by have := a.isLt; omega)
    · rw [if_neg h, if_neg h]
  rw [hU]

end SkewRestorationBash
