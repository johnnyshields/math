/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CellWideGapEnd.lean (cited tensor)
import SkewRestorationTensor.CellWideGapCopy
import SkewRestorationClock.Cell.FreeEdgeBoard
import SkewRestorationClock.Operators.StarDuality
import SkewRestorationClock.Strip.WordsWindows
import SkewRestorationClock.Ribbon.HeadPop
import SkewRestorationClock.Ribbon.ChartStationary
import SkewRestorationClock.Operators.TiedCuts

/-!
# The source-end blocks of the wide-gap cell branch

Formalizes the source-end half of `lem:cell` (`shields-2026-skew-restoration-tensor.tex`,
`subsec:cell`, proof of `eq:free-first`): "Reflection of ... The source terminal sum then agrees
with the mate-cell terminal sum".

* `FreeHeadHeights χ`: the one shared input, the outer heights `H_D(1) = H_D(M - 2) = 1`.
* `adjoint_eq_adj`: `ClosedPath.adjoint` of the head weight is the clock adjoint of its Gram matrix.
* `edgeGen_ofVec`: the clock edge on a coefficient vector is the closed-path edge with the
  first head's response.
* `head_turn_adjoint`: the block of the half-turned profile at `p` is the adjoint of the block at
  `a`, from `Operators.blk_projOp_antiT_adj`.
* `cell_turn_adjoint` (`turnE`): the same for the cell child at `a = 0`.
* `source_parent_cuts`: the cuts of the source parent at its last head, from `FreeHeadHeights`.

Sorry-free.
-/

namespace SkewRestorationTensor.CellWideGap

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Ribbon SkewRestorationClock.Words
  PowerSeries Matrix NeutralContinuation SkewRestorationTensor.CellAdmission

/-- **The shared input of the cell branch.**  The outer of the chart has height one at the second
and the second-to-last diagonal.  It is `H_B(p + w) = 1` for the source parent in both readings
(`eq:height`), hence the cut of every Schur mate before `p + w + 1` in both readings.  It holds for
ribbon outers; the smallest nonribbon instance is the connected skew shape `(6^5)/(6^2,5,4,3)` of
area `6`, span `5`, heights `1,1,2,1,1` (`check_heights.py`). -/
def FreeHeadHeights (χ : Chart) : Prop :=
  heightB χ.D 1 = 1 ∧ heightB χ.D (span χ.D - 2) = 1

theorem head_block_cast' {m n p w : ℕ} (h : m = n)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    blk (projOp n (h ▸ L) jtSeries) p p (w + 1) = blk (projOp m L jtSeries) p p (w + 1) := by
  cases h
  rfl

/-- The head block of the half-turned profile is the head block of the turned inverse. -/
theorem head_rotate_eq {n p w : ℕ} (P : Profile n) :
    head P.rotate p w =
      blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) p p (w + 1) := by
  have h := proper_padded_inverse_rotate P
  unfold head
  rw [← h]
  exact (head_block_cast' (operator_span_rotate P) _).symm

/-- The closed-path adjoint of the head weight is the clock adjoint of its Gram matrix. -/
theorem adjoint_eq_adj {w : ℕ} (W : LambdaField⟦X⟧) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) :
    ClosedPath.adjoint (headCoefficientWeight W w) A = adj (SkewRestorationClock.Operators.gram w W) A := by
  have hg : ClosedPath.gram (headCoefficientWeight W w) = SkewRestorationClock.Operators.gram w W := by
    ext i j
    simp only [ClosedPath.gram, SkewRestorationClock.Operators.gram, Matrix.of_apply,
      headCoefficientWeight]
    by_cases h : (i : ℕ) + j ≤ w
    · rw [dif_pos (by omega), if_pos h]
      exact congrArg (fun n => coeff n W) (by omega)
    · rw [dif_neg (by omega), if_neg h]
  unfold ClosedPath.adjoint adj
  rw [hg, Matrix.mul_assoc]

/-- Clock multiplication on a series is closed-path multiplication on its low coefficients. -/
theorem mulMat_eq_multiplication {K : Type*} [Field K] {w : ℕ} (u : K⟦X⟧) :
    mulMat w u = ClosedPath.multiplication (coeffVec w u) := by
  ext i j
  simp only [mulMat_apply, ClosedPath.multiplication, Fin.le_def, coeffVec_apply]

/-- The clock edge in coefficient coordinates, with the response taken at the first head. -/
theorem edgeGen_ofVec {K : Type*} [Field K] {w : ℕ} (C B A : ClosedPath.Block K w)
    (u : ClosedPath.Coeff K w) :
    SkewRestorationClock.Cell.edgeGen C B A (ofVec w u) = ClosedPath.edge B C u (A *ᵥ u) := by
  simp only [SkewRestorationClock.Cell.edgeGen, ClosedPath.edge, mulMat_eq_multiplication,
    coeffVec_act, coeffVec_ofVec]

theorem unitU_antiT_const {k : ℕ} (K : Profile k) :
    constantCoeff (unitU (Prof.span K) (antiT (Prof.properPaddedInverse K)) jtSeries) = 1 := by
  apply constantCoeff_unitU
  intro i
  rw [antiT_apply]
  exact (Prof.isPaddedInverse_properPaddedInverse K).col_eq_zero _ _ (by
    simpa using Prof.properPadded_last_notMem K)

/-- **The block of the half-turned profile at `p` is the adjoint of the block at `a`.** -/
theorem head_turn_adjoint {n p w a : ℕ} (P : Profile n)
    (hspan : a + (w + 1) + p = Prof.span P + 1)
    (c1 : IsCut (Prof.properPaddedInverse P) a)
    (c2 : IsCut (Prof.properPaddedInverse P) (a + (w + 1)))
    (k1 : IsCut (antiT (Prof.properPaddedInverse P)) p)
    (k2 : IsCut (antiT (Prof.properPaddedInverse P)) (p + (w + 1))) :
    head P.rotate p w =
      ClosedPath.adjoint (headCoefficientWeight (properWeight (Prof.properPaddedInverse P)
        jtSeries) w) (head P a w) := by
  have hU : constantCoeff (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ≠ 0 := by
    rw [Prof.unitU_zero]; exact one_ne_zero
  have hU' := (unitU_antiT_const P) ▸ (one_ne_zero : (1 : LambdaField) ≠ 0)
  have key := blk_projOp_antiT_adj (w := w) hspan c1 c2 k1 k2 hU hU'
  have hW : properWeight (Prof.properPaddedInverse P) jtSeries =
      jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries := by
    unfold properWeight wOf
    ring
  rw [head_rotate_eq, adjoint_eq_adj, hW]
  exact key

/-- A cut of the half-turned profile is a cut of the turned inverse. -/
theorem isCut_antiT_of_rotate_bal {n d : ℕ} (P : Profile n)
    (hbal : Bal (profRows P.rotate) (profCols P.rotate) d) :
    IsCut (antiT (Prof.properPaddedInverse P)) d := by
  have h := proper_padded_inverse_rotate P
  rw [← h]
  exact (SkewRestorationClock.Ribbon.isCut_cast (operator_span_rotate P) _).mpr
    (isCut_of_bal P.rotate hbal)

/-- **`turnE`.**  For a cell profile `E` the block of its half-turn at `p` is the adjoint of its
initial block, with respect to its own weight. -/
theorem cell_turn_adjoint {n p w : ℕ} {ω : MarkedInner} (E : Profile n) (hω : ω.IsLegal)
    (hpω : ω.period = p) (hwid : ω.width = w) (hEs : E.schur = cellSchur ω.E) :
    head E.rotate p w =
      ClosedPath.adjoint (headCoefficientWeight (properWeight (Prof.properPaddedInverse E)
        jtSeries) w) (head E 0 w) := by
  obtain ⟨hspan, -, hrot⟩ := cell_mate_cuts_of_source_mark E hω hpω hEs
  subst hwid
  have k1 := isCut_antiT_of_rotate_bal E hrot
  have c2 : IsCut (Prof.properPaddedInverse E) (0 + (ω.width + 1)) := by
    have := isCut_of_antiT_cut (Prof.properPaddedInverse E) (d := p) (by omega) k1
    rwa [show Prof.span E + 1 - p = 0 + (ω.width + 1) by omega] at this
  have k2 : IsCut (antiT (Prof.properPaddedInverse E)) (p + (ω.width + 1)) :=
    fun k l _ hl => ext_of_ge_right _ (by omega) k
  exact head_turn_adjoint E (by omega) (isCut_zero _) c2 k1 k2

end SkewRestorationTensor.CellWideGap
