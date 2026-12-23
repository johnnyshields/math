/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellH8EndingAt
import SkewRestorationBash.Exit.CellsPairDataCorner
import SkewRestorationBash.Exit.CellsPairGaps

/-!
# The terminal dictionary from the pair data

`h8_terminal_native_model` is the board-level primitive; the initial dictionary is derived from it by
the frame turn (`h8_initial_native_model_of_terminal`), the reverse of the order in which the paper
states them.  With the roles of the two directions exchanged it gives the terminal dictionary of the
left direction from the fields of the pair data (`PairBoardDataCorner.terminal_dictionary`), and
`ending_read_calibration_of_pair` uses it for the ending read.  What it leaves is the receipt-level
reflection `hTail`: the terminal proper block of the ending child is the physical inverse of the
reflected initial board of the opposite direction.
-/

open scoped Matrix
namespace SkewRestorationBash
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField topQuotientOf)
open SkewCoframeRigidity.FixedCap (letterField)

noncomputable section

/-- **The native terminal dictionary of the left direction, from the pair data.**
`h8_terminal_native_model` with the roles of the two directions exchanged: the reflected initial board
`TbR` of the right direction, normalized in the left gauge, is the left native zero model minus the
rank-one term `(L₀ e_w) ⊗ ρ` (`eq:singly-free-heads-H8a`, `L₀ = T₋ + b₋ ρ`). -/
theorem PairBoardDataCorner.terminal_dictionary {S w : ℕ} {L R : H8NativeRead w}
    {T : PowerSeries CohField} (D : PairBoardDataCorner S w L R T) :
    normalizedInverse (capSeriesGauge w L.gauge) D.TbR.physicalInverse =
      L.zeroModel - Matrix.vecMulVec
        (L.zeroModel *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField))
        ((Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ* powerSeriesToeplitz w T) := by
  have hterm := h8_terminal_native_model (g := R.gauge) (h := L.gauge) D.TbR L.zero D.hH D.hcR D.hhR
    D.hrR D.hcR'
  have hb : (L.zeroModel *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) =
      (Matrix.col (normalizedInverse (capSeriesGauge w L.gauge) L.zero.physicalInverse)
        (Fin.last w) : Fin (w + 1) → CohField) := by
    funext j
    simp [H8NativeRead.zeroModel, Matrix.col_apply]
  have hT : (↑(L.gauge * R.gauge) : PowerSeries CohField) = T := by
    rw [Units.val_mul]; exact D.hT
  rw [hT] at hterm
  rw [hb]
  have hz : L.zeroModel = normalizedInverse (capSeriesGauge w L.gauge) L.zero.physicalInverse := rfl
  rw [hz, eq_sub_iff_add_eq]
  exact hterm.symm


/-- **The calibration of an ending read from the pair data.**  `ending_read_calibration_at` with its
terminal-dictionary hypothesis discharged by `PairBoardDataCorner.terminal_dictionary`: what remains
is that the ending child's terminal proper block is the physical inverse of the reflected initial
board `TbR` of the opposite direction (`hTail`), the receipt-level reflection of the initial block. -/
theorem ending_read_calibration_of_pair {η : MarkedInner} {D : Diagram} {n c : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (AE : CentralOccupiedGridReceipt η (l := η.period.toNat) ht hw)
    (N O : H8NativeRead η.width) (T : PowerSeries CohField)
    (PD : PairBoardDataCorner (η.period.toNat + η.width) η.width N O T)
    (hT : T = centralNativeCellProduct η)
    (hgauge : ∀ k ≤ η.width,
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
        PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hTail : AE.cell.window.proper.submatrix
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1)) =
      PD.TbR.physicalInverse)
    (hcount : cellStart (chartBeta D) (η.period.toNat + η.width) (c + η.period.toNat) = 0)
    (hlow : ∀ k < η.period.toNat,
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k ∈ letterField η.period.toNat)
    (b₁ : Fin (η.width + 1) → CohField) (μ : CohField)
    (hμ : μ ∈ centralOtherRaws (η.period.toNat + η.width))
    (hb₁ : b₁ = N.zeroModel *ᵥ (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField) +
      μ • (Pi.single 0 1 : Fin (η.width + 1) → CohField))
    (hbK : ∀ i, ((capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ b₁) i ∈
          centralOtherRaws (η.period.toNat + η.width))
    (hshape : ∀ k ≤ η.period.toNat + η.width, ∃ x e : CohField,
      x ∈ centralOtherRaws (η.period.toNat + η.width) ∧
      e ∈ centralOtherRaws (η.period.toNat + η.width) ∧
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k = x +
        topQuotientOf physicalLetters (chartBeta η.E) *
          (if h : η.period.toNat ≤ k ∧ k ≤ η.period.toNat + η.width then
            ((capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
              Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ b₁)
                ⟨k - η.period.toNat, by omega⟩ else 0) +
        (topQuotientOf physicalLetters (chartBeta η.E))⁻¹ * e) :
    FirstGridHeadCalibration (η.period.toNat + η.width)
      (cellStart (chartBeta D) (η.period.toNat + η.width) (c + η.period.toNat))
      ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow (by omega : c + η.period.toNat + (η.width + 1) ≤ n + 1))
        (strideWindow (by omega : c + η.period.toNat + (η.width + 1) ≤ n + 1)))
      N.zeroModel (h8CommonStart N O T) (h8CommonGap η.width T) := by
  have hAw : capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) =
      capSeriesGauge η.width N.gauge := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k
        (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht) : PowerSeries CohField))
        (η.width + 1) i j =
      Shields.toeplitzLower (fun k => PowerSeries.coeff k (N.gauge : PowerSeries CohField))
        (η.width + 1) i j
    rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
    split_ifs
    · rw [endWholeGauge_coeff]
      exact hgauge _ ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.isLt))
    · rfl
  refine ending_read_calibration_at hp hwp hw AE N O T hT hcount hlow b₁ μ hμ hb₁ hbK hshape ?_
  rw [hAw, hTail]
  exact PD.terminal_dictionary

end
end SkewRestorationBash
