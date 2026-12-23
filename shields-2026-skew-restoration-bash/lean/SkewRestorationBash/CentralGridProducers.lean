/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CentralCommonScalar
import SkewRestorationBash.CentralOriginalLaurent
import SkewRestorationBash.PureCellHeadCaller
import SkewAreaInduction.CapMultiplier

/-!
# Local producers on the original central grid

An occupied terminal receipt is built from the actual positioned component,
by retaining its complete flags. The exterior and next-grid cuts come from
the original grid returns; the two added border flags are not cap flags.
-/

open scoped Matrix WithZero

namespace SkewRestorationBash

open SkewGluing
open scoped BigOperators
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity (IsNorm)
open SkewCoframeRigidity.Coframe (CohField cohLetters rowPos colPos rowPos_cast colPos_cast
  row_zero_eq topQuotientOf)
open SkewAreaInduction (connectedBetaProfile)
open WithZero (exp)

noncomputable section

private def centralBorderOrder {m : ℕ} (a : Fin (m + 1)) : (Fin m ⊕ Unit) ≃ Fin (m + 1) :=
  ((finSuccEquiv' a).trans (Equiv.optionEquivSumPUnit.{0, 0} _)).symm

private theorem central_border_order_inl {m : ℕ} (a : Fin (m + 1)) (i : Fin m) :
    centralBorderOrder a (Sum.inl i) = a.succAbove i := by
  apply (finSuccEquiv' a).injective
  simp [centralBorderOrder, finSuccEquiv'_succAbove]

private theorem central_border_order_inr {m : ℕ} (a : Fin (m + 1)) :
    centralBorderOrder a (Sum.inr ()) = a := by
  apply (finSuccEquiv' a).injective
  simp [centralBorderOrder, finSuccEquiv'_at]

private theorem central_beta_profile_rows {m : ℕ} (E : BetaDiagram (m + 1))
    (en : IsNorm E) (hc : E.Connected) (i : Fin (m + 1)) :
    (connectedBetaProfile E en hc).xi i = E.row i := by
  change (Profile.equivBetaPair (n := m)
    ((Profile.equivBetaPair (n := m)).symm _)).xi i = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem central_beta_profile_cols {m : ℕ} (E : BetaDiagram (m + 1))
    (en : IsNorm E) (hc : E.Connected) (i : Fin (m + 1)) :
    (connectedBetaProfile E en hc).zeta i = E.col i := by
  change (Profile.equivBetaPair (n := m)
    ((Profile.equivBetaPair (n := m)).symm _)).zeta i = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem central_placed_aligned_cut {D : Diagram} {n k : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hc : HasPhysicalSquareCutBefore D k) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hTop i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hTop i).val) k := by
  intro i
  change (wholeProperRows (cellProfile D).2 hTop i).val < k ↔
    (wholeProperCols (cellProfile D).2 hTop i).val < k
  rw [grid_row_coordinates, grid_col_coordinates]
  exact hc i

/-- Actual placed border data in the selected child's literal beta order.
The two bounding cuts are ambient; the cut indexed by `l` concerns only
the child's proper square. -/
structure CentralPlacedBorder {D : Diagram} {n c S m : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hSmall : c + (S + 1) ≤ n + 1) (E : BetaDiagram (m + 1)) (l : ℕ) where
  rows : (Fin m ⊕ Unit) ↪ Fin (S + 1)
  cols : (Fin m ⊕ Unit) ↪ Fin (S + 1)
  terminalRow : rows (Sum.inr ()) = Fin.last S
  leastCol : cols (Sum.inr ()) = 0
  rowCoord : ∀ i, (rows (Sum.inl i)).val = rowPos E i
  colCoord : ∀ i, (cols (Sum.inl i)).val = colPos E i
  inverse : Matrix (Fin m) (Fin m) CohField
  raw_mul : (physicalRawMatrix (S + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * inverse = 1
  mul_raw : inverse * (physicalRawMatrix (S + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) = 1
  privateCut : HasSquareCutBefore (fun i => (rows (Sum.inl i)).val)
    (fun i => (cols (Sum.inl i)).val) l
  scalar : CohField
  remainder : CohField
  scalarEq : scalar = topQuotientOf physicalLetters E
  affine : scalar = cohLetters S + remainder
  remainderLow : remainder ∈ centralOtherRaws S
  scalarNe : scalar ≠ 0
  placedBorder :
    let H := physicalRawMatrix (S + 1)
    let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
    let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
    let R := windowSeries (placedAnchorOutput cols inverse b)
    let L := windowSeries (fun i => placedAnchorInput rows inverse v i.rev)
    ∃ cell : CellBorderWindow (l := l) hSmall
        (wholePhysicalCoframeCap (cellProfile D).2 hTop).negativeInverse R L scalar,
      cell.proper = embeddedNegativeInverse (Function.Embedding.inl.trans rows)
        (Function.Embedding.inl.trans cols) inverse

/-- The original positioned border and scalar, with an independently proved
private cut. This construction does not consume the next grid return. -/
theorem central_placed_border_of_flags {D : Diagram} {n c S m l : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hSmall : c + (S + 1) ≤ n + 1) (E : BetaDiagram (m + 1))
    (he : E.Connected) (en : IsNorm E) (hS : SkewCoframeRigidity.Coframe.span E = S)
    (hSpos : 0 < S)
    (ha : HasPhysicalSquareCutBefore D c) (hm' : HasPhysicalSquareCutBefore D (c + (S + 1)))
    (ep : Fin (m + 1) ≃ {j : Fin (cellProfile D).1 //
      c ≤ colPos (chartBeta D) j ∧ colPos (chartBeta D) j ≤ c + S})
    (hrp : ∀ i, (rowPos (chartBeta D) (ep i).val : ℤ) = c + E.row i)
    (hcp : ∀ i, (colPos (chartBeta D) (ep i).val : ℤ) = c + E.col i)
    (hProper : HasSquareCutBefore (rowPos E) (colPos E) l) :
    Nonempty (CentralPlacedBorder hTop hSmall E l) := by
  obtain ⟨_, _, R, C, hR, hC, _⟩ := actual_placed_cell_full_inverse_window hTop hSmall
    E en hS ha hm' ep hrp hcp
  let er := centralBorderOrder (0 : Fin (m + 1))
  let ec := centralBorderOrder (Fin.last m)
  let nr := er.toEmbedding.trans R
  let nc := ec.toEmbedding.trans C
  have erIn (i : Fin m) : er (Sum.inl i) = i.succ := by
    rw [central_border_order_inl, Fin.succAbove_zero_apply]
  have ecIn (i : Fin m) : ec (Sum.inl i) = i.castSucc := by
    rw [central_border_order_inl, Fin.succAbove_last_apply]
  have hr' (i : Fin m ⊕ Unit) : ((nr i).val : ℤ) = E.row (er i) := hR (er i)
  have hc' (i : Fin m ⊕ Unit) : ((nc i).val : ℤ) = E.col (ec i) := hC (ec i)
  have hr₀ : nr (Sum.inr ()) = Fin.last S := by
    apply Fin.ext
    apply Int.ofNat_injective
    change ((nr (Sum.inr ())).val : ℤ) = ((Fin.last S).val : ℤ)
    rw [hr', central_border_order_inr, row_zero_eq E en, hS, Fin.val_last]
  have hc₀ : nc (Sum.inr ()) = 0 := by
    apply Fin.ext
    apply Int.ofNat_injective
    change ((nc (Sum.inr ())).val : ℤ) = ((0 : Fin (S + 1)).val : ℤ)
    rw [hc', central_border_order_inr, show E.col (Fin.last m) = 0 from en, Fin.val_zero]
    rfl
  let Q := connectedBetaProfile E en he
  let Sn := S - 1
  have hprec : Sn + 1 = S := by dsimp [Sn]; omega
  have hQ : Q.xi 0 = ((Sn + 1 : ℕ) : ℤ) := by
    change (connectedBetaProfile E en he).xi 0 = _
    rw [central_beta_profile_rows, row_zero_eq E en, hS, hprec]
  let Br := wholeProperRows Q hQ
  let Bc := wholeProperCols Q hQ
  let B := wholeProperInverse Q
  have hBr (i : Fin m) : ((Br i).val : ℤ) = E.row i.succ :=
    (whole_proper_row_int Q hQ i).trans (central_beta_profile_rows E en he i.succ)
  have hBc (i : Fin m) : ((Bc i).val : ℤ) = E.col i.castSucc :=
    (whole_proper_col_int Q hQ i).trans (central_beta_profile_cols E en he i.castSucc)
  have hRaw : (physicalRawMatrix (S + 1)).submatrix (nr ∘ Sum.inl) (nc ∘ Sum.inl) =
      (physicalRawMatrix (Sn + 1)).submatrix Br Bc := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Function.comp_apply, physical_raw_matrix_apply,
      hr', hc', erIn, ecIn, hBr, hBc]
  have hAB : (physicalRawMatrix (S + 1)).submatrix (nr ∘ Sum.inl) (nc ∘ Sum.inl) * B = 1 := by
    rw [hRaw]
    exact (whole_proper_inverse_laws Q hQ).1
  have hBA : B * (physicalRawMatrix (S + 1)).submatrix (nr ∘ Sum.inl) (nc ∘ Sum.inl) = 1 := by
    rw [hRaw]
    exact (whole_proper_inverse_laws Q hQ).2
  let H := physicalRawMatrix (S + 1)
  let b := fun i => H (nr (Sum.inl i)) (nc (Sum.inr ()))
  let v := fun j => H (nr (Sum.inr ())) (nc (Sum.inl j))
  let χ := anchorSchur B b v (H (nr (Sum.inr ())) (nc (Sum.inr ())))
  obtain ⟨⟨γ, hγ, hχ⟩, hχ₀, _, _, _⟩ := actual_head_anchor_receipt hSpos nr nc hr₀ hc₀ B hAB
  have hrow (i : Fin m) : (nr (Sum.inl i)).val = rowPos E i := by
    apply Int.ofNat_injective
    change ((nr (Sum.inl i)).val : ℤ) = (rowPos E i : ℤ)
    rw [hr', erIn, rowPos_cast, show E.col (Fin.last m) = 0 from en, sub_zero]
  have hcol (i : Fin m) : (nc (Sum.inl i)).val = colPos E i := by
    apply Int.ofNat_injective
    change ((nc (Sum.inl i)).val : ℤ) = (colPos E i : ℤ)
    rw [hc', ecIn, colPos_cast, show E.col (Fin.last m) = 0 from en, sub_zero]
  have hcProper : HasSquareCutBefore (fun i => (nr (Sum.inl i)).val)
      (fun i => (nc (Sum.inl i)).val) l := by
    intro i
    change (nr (Sum.inl i)).val < l ↔ (nc (Sum.inl i)).val < l
    rw [hrow, hcol]
    exact hProper i
  have hTopRead : χ = topQuotientOf physicalLetters E :=
    central_anchor_eq_physical_top E nr nc
      (fun i => (hr' _).trans (congrArg E.row (erIn i)))
      (fun i => (hc' _).trans (congrArg E.col (ecIn i)))
      ((hr' _).trans (congrArg E.row (central_border_order_inr (0 : Fin (m + 1)))))
      ((hc' _).trans (congrArg E.col (central_border_order_inr (Fin.last m))))
      B hAB
  exact ⟨⟨nr, nc, hr₀, hc₀, hrow, hcol, B, hAB, hBA, hcProper, χ, γ, hTopRead, hχ,
    hγ, hχ₀, actual_placed_cell_border_window hTop hSmall E he en hS ha hm' ep hrp hcp
      hProper nr nc er ec hr' hc' erIn ecIn B hAB hBA χ hχ₀ rfl⟩⟩

/-- The occupied terminal receipt retains both its actual full placement and
the physical top quotient of that same placed child. -/
theorem central_terminal_receipt_with_physical_top {D : Diagram} {n c p w : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hw : w < p)
    (hSmall : c + ((p + w) + 1) ≤ n + 1)
    (hPlaced : PlacedPositiveComponent (chartBeta D) c (c + (p + w)))
    (hNext : GridBoundaryReturn D (c + p) (p + w) p)
    (hCenter : GridBoundaryReturn D c (p + w) (w + 1))
    (hPrivate : GridBoundaryReturn D c (p + w) p) :
    let G := wholePhysicalCoframeCap (cellProfile D).2 hTop
    ∃ (m : ℕ) (E : BetaDiagram (m + 1)),
      E.Connected ∧ IsNorm E ∧ SkewCoframeRigidity.Coframe.span E = p + w ∧
      (∃ e : Fin (m + 1) ≃ {j : Fin (cellProfile D).1 //
          c ≤ colPos (chartBeta D) j ∧ colPos (chartBeta D) j ≤ c + (p + w)},
        (∀ i, (rowPos (chartBeta D) (e i).val : ℤ) = c + E.row i) ∧
        (∀ i, (colPos (chartBeta D) (e i).val : ℤ) = c + E.col i)) ∧
      ∃ χ γ : CohField, χ = topQuotientOf physicalLetters E ∧
        χ = cohLetters (p + w) + γ ∧ γ ∈ centralOtherRaws (p + w) ∧ χ ≠ 0 ∧
        Nonempty (CentralHighTerminalReceipt (p := p) G hSmall χ) := by
  let S := p + w
  let P := (cellProfile D).2
  obtain ⟨ha, hm, hb, _, hpCut⟩ := placed_cell_and_next_grid_cuts hw hPlaced hNext hCenter hPrivate
  have hm' : HasPhysicalSquareCutBefore D (c + (S + 1)) := by simpa [S, Nat.add_assoc] using hm
  obtain ⟨m, E, he, en, hlen, _, _, e, hr, hc⟩ := hPlaced
  have hS : SkewCoframeRigidity.Coframe.span E = S := by omega
  have hProper := hpCut E he en hlen e hr hc
  let ep : Fin (m + 1) ≃ {j : Fin (cellProfile D).1 //
      c ≤ colPos (chartBeta D) j ∧ colPos (chartBeta D) j ≤ c + S} :=
    e.trans (Equiv.subtypeEquivRight (fun _ => by rw [hS]))
  have hrp (i : Fin (m + 1)) : (rowPos (chartBeta D) (ep i).val : ℤ) = c + E.row i := by
    change (rowPos (chartBeta D) (e i).val : ℤ) = _
    exact hr i
  have hcp (i : Fin (m + 1)) : (colPos (chartBeta D) (ep i).val : ℤ) = c + E.col i := by
    change (colPos (chartBeta D) (e i).val : ℤ) = _
    exact hc i
  obtain ⟨B⟩ := central_placed_border_of_flags hTop hSmall E he en hS (by omega) ha hm'
    ep hrp hcp hProper
  refine ⟨m, E, he, en, hS, ⟨ep, hrp, hcp⟩, B.scalar, B.remainder, B.scalarEq,
    B.affine, B.remainderLow, B.scalarNe, ⟨?_⟩⟩
  exact
    { rank := (cellProfile D).1
      rows := wholeProperRows P hTop
      cols := wholeProperCols P hTop
      inverse := wholeProperInverse P
      raw_mul := (whole_proper_inverse_laws P hTop).1
      mul_raw := (whole_proper_inverse_laws P hTop).2
      placement := grid_whole_inverse_eq P hTop
      before := central_placed_aligned_cut hTop ha
      between := central_placed_aligned_cut hTop hm'
      after := central_placed_aligned_cut hTop hb
      properRank := m
      childRows := B.rows
      childCols := B.cols
      terminalRow := B.terminalRow
      leastCol := B.leastCol
      properInverse := B.inverse
      proper_raw_mul := B.raw_mul
      proper_mul_raw := B.mul_raw
      private_cut := B.privateCut
      placed_border := B.placedBorder }

/-- The occupied terminal alternative is supplied by a positioned original
cell and the next original grid return, keeping every retained flag. -/
theorem central_terminal_receipt_of_original_placement {D : Diagram} {n c p w : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hw : w < p)
    (hSmall : c + ((p + w) + 1) ≤ n + 1)
    (hPlaced : PlacedPositiveComponent (chartBeta D) c (c + (p + w)))
    (hNext : GridBoundaryReturn D (c + p) (p + w) p)
    (hCenter : GridBoundaryReturn D c (p + w) (w + 1))
    (hPrivate : GridBoundaryReturn D c (p + w) p) :
    let G := wholePhysicalCoframeCap (cellProfile D).2 hTop
    ∃ χ γ : CohField, χ = cohLetters (p + w) + γ ∧ γ ∈ centralOtherRaws (p + w) ∧ χ ≠ 0 ∧
      Nonempty (CentralHighTerminalReceipt (p := p) G hSmall χ) := by
  obtain ⟨_, _, _, _, _, _, χ, γ, _, hχ, hγ, hχ₀, hReceipt⟩ :=
    central_terminal_receipt_with_physical_top hTop hw hSmall hPlaced hNext hCenter hPrivate
  exact ⟨χ, γ, hχ, hγ, hχ₀, hReceipt⟩

/-- A vacant actual boundary supplies the zero rectangle of the original
normalized `Q`. Lower crossings are not omitted. -/
theorem central_normalized_zero_cut_of_actual {D : Diagram} {n k : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h : HasPhysicalSquareCutBefore D k) :
    HasPhysicalInverseCut (wholePhysicalCoframeCap (cellProfile D).2 hTop).normalized k := by
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P hTop
  have hG : (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).IsLowerTriangular := by
    intro i j hij
    have hval : i.val < j.val := hij
    change Shields.toeplitzLower C.coefficients (n + 1) i j = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt hval)]
  change HasPhysicalInverseCut (normalizedInverse C.gauge C.negativeInverse) k
  change HasPhysicalInverseCut
    (normalizedInverse C.gauge (wholePhysicalCoframeCap P hTop).negativeInverse) k
  rw [grid_whole_inverse_eq]
  exact normalized_physical_cut C.gauge hG _
    (physical_embedded_inverse_has_cut (wholeProperRows P hTop) (wholeProperCols P hTop)
      (wholeProperInverse P) k (central_placed_aligned_cut hTop h)
      (whole_proper_inverse_laws P hTop).1 (whole_proper_inverse_laws P hTop).2)

private theorem central_tensor_coeff_omits {S : ℕ} (R L : PowerSeries CohField)
    (h : ∀ i j, coframeTensor S R L i j ∈ centralOtherRaws S) (k : ℕ) (hk : k ≤ S) :
    PowerSeries.coeff k (R * L) ∈ centralOtherRaws S := by
  rw [PowerSeries.coeff_mul]
  refine (centralOtherRaws S).sum_mem fun t ht => ?_
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  let i : Fin (S + 1) := ⟨t.1, by omega⟩
  let j : Fin (S + 1) := ⟨t.2, by omega⟩
  have hh := h i j.rev
  simp only [coframeTensor, Matrix.vecMulVec_apply, coframeRow, coframeColumn, Fin.rev_rev] at hh
  exact hh

/-- The left side of `eq:central-laurent-R1` at a real occupied start.
The full stencil gives the one exceptional row and its actual numerator.
The numerator is low because the actual bordered tensor omits the anchor. -/
theorem central_r1_occupied_left {n p w d : ℕ} (C : PhysicalCoframeCap n)
    (c : Fin (n + 1)) (hp : p = w + 1 + d)
    (ha : c.val + (w + 1) + d ≤ n + 1)
    (hw : c.val + ((p + w) + 1) ≤ n + 1)
    {T : PowerSeries CohField} {χ : CohField}
    (cell : ActualGridCell (l := w + 1) (p := p) hw C T χ)
    (hNum : ∀ i j, coframeTensor (p + w) cell.forward cell.backward i j ∈
      centralOtherRaws (p + w)) :
    (∀ (k : Fin (n + 1)) (j : Fin d), k.val < c.val + (w + 1) → k ≠ c →
      C.normalized k (strideWindow ha j) = 0) ∧
    (∀ j : Fin d, ∃ x : CohField, x ∈ centralOtherRaws (p + w) ∧
      C.normalized c (strideWindow ha j) = -x * χ⁻¹) := by
  have hrect := actual_grid_cell_stencil cell (by omega : w + 1 ≤ p)
    (by omega : w + 1 ≤ p + w + 1) (by omega : p + w - (w + 1) < p)
  have hstart (j : Fin d) : c.val + (w + 1) ≤ (strideWindow ha j).val := by
    change c.val + (w + 1) ≤ c.val + (w + 1) + j.val
    omega
  constructor
  · intro k j hk hne
    rw [hrect k (strideWindow ha j) hk (hstart j)]
    have hv : k.val ≠ c.val := fun he => hne (Fin.ext he)
    simp [gridStencil, hv]
  · intro j
    let b := c.val + (p + w) - (strideWindow ha j).val
    have hb : b < p := by
      have hv : (strideWindow ha j).val = c.val + (w + 1) + j.val := rfl
      dsimp only [b]
      omega
    have hend : (strideWindow ha j).val ≤ c.val + (p + w) := by
      have hj := j.isLt
      change c.val + (w + 1) + j.val ≤ c.val + (p + w)
      omega
    refine ⟨PowerSeries.coeff b T, ?_, ?_⟩
    · rw [← cell.paired_product b hb]
      exact central_tensor_coeff_omits cell.forward cell.backward hNum b (by omega)
    · rw [hrect c (strideWindow ha j) (by omega) (hstart j)]
      simp only [gridStencil, Matrix.of_apply, true_and, ite_eq_left hend, b]
      ring

/-- The right side of R1 at an occupied succeeding grid. Its complete
stencil is on row `c+p`, which is not a retained central output row. -/
theorem central_r1_occupied_right {n c p w d : ℕ} (C : PhysicalCoframeCap n)
    (hp : p = w + 1 + d)
    (hb : c + p + (w + 1) + d ≤ n + 1)
    (hw : c + p + ((p + w) + 1) ≤ n + 1)
    {T : PowerSeries CohField} {χ : CohField}
    (cell : ActualGridCell (l := p) (p := p) hw C T χ) :
    ∀ (i : Fin d) (k : Fin (n + 1)), c + p + p ≤ k.val →
      C.normalized (strideWindow hb i) k = 0 := by
  have hrect := actual_grid_cell_stencil cell (le_rfl : p ≤ p)
    (by omega : p ≤ p + w + 1) (by omega : p + w - p < p)
  intro i k hk
  have hi : (strideWindow hb i).val < c + p + p := by
    have hx := i.isLt
    change c + p + (w + 1) + i.val < c + p + p
    omega
  have hne : (strideWindow hb i).val ≠ c + p := by
    change c + p + (w + 1) + i.val ≠ c + p
    omega
  rw [hrect (strideWindow hb i) k hi hk]
  simp [gridStencil, hne]

end

end SkewRestorationBash
