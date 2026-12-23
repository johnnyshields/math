/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SlotWindow
import SkewRestorationBash.TerminalCorrection
import SkewRestorationBash.ResidueProbePrefix

/-!
# The residual of a long probe at a slot row is a constant

Let `Y` be a profile that retains the row `n`, let `W` be a profile with the flags of `Y` apart from
the row `n` and one pivot row `S`, so that `W` is a native terminal edit of `Y` with pivot `S`, and
let `W` have square cuts at `a` and at `S + 1`.  A longer profile `Q` that contains the flags of `W`
and agrees with them up to `S` has the same creation column up to `S`.  Its residual at `n` is then
the monic response of `Y` at `S` times the product of the raw matrix with the pivot column of `W`
at `n`: the first factor is the residual of `Y` at its pivot, the second is a local block quantity of
the window `[a, S]`.  A derivation that kills the monic response of `Y` and the raw letters of index
at most `S - a` therefore kills the residual of `Q` at `n`.  This is the slot-row value
`d_m = ν χ_m` of the second contact functional, with the same low scalar `ν` at every grid.

Sorry-free.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

namespace Rational

open PeriodicModule

/-- **The slot-row residual of the long probe is a constant.** -/
theorem slot_row_residual_fixed {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {δ : OtherField c.top → OtherField c.top} (hδ : IsDer δ)
    {d : ℕ} {I J K0 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K0] [DecidableEq K0]
    (rowsW colsW : I ↪ Fin (d + 1)) (BW : Matrix I I (OtherField c.top))
    (hABW : (residuePhysicalRawMatrix c (d + 1)).submatrix rowsW colsW * BW = 1)
    (hBAW : BW * (residuePhysicalRawMatrix c (d + 1)).submatrix rowsW colsW = 1)
    (rowsY colsY : J ↪ Fin (d + 1)) (BY : Matrix J J (OtherField c.top))
    (hABY : (residuePhysicalRawMatrix c (d + 1)).submatrix rowsY colsY * BY = 1)
    (rowsQ colsQ : K0 ↪ Fin (d + 1)) (BQ : Matrix K0 K0 (OtherField c.top))
    (hABQ : (residuePhysicalRawMatrix c (d + 1)).submatrix rowsQ colsQ * BQ = 1)
    (S n : Fin (d + 1)) {a : ℕ} (haS : a ≤ S.val) (han : a ≤ n.val) (hnS : n.val ≤ S.val)
    (hrowsW : Set.range rowsW ⊆ insert S (Set.range rowsY))
    (hcolsY : Set.range colsY ⊆ Set.range colsW) (hSW : S ∈ Set.range rowsW)
    (hn : n ∈ Set.range rowsY)
    (hL : HasSquareCutBefore (fun i => (rowsW i).val) (fun i => (colsW i).val) a)
    (hR : HasSquareCutBefore (fun i => (rowsW i).val) (fun i => (colsW i).val) (S.val + 1))
    (hraw : ∀ k, k < S.val + 1 - a → δ (residuePhysicalLetters c k) = 0)
    (hχ : δ (rawProdCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse rowsY colsY BY) (Shields.toeplitzLower (residuePhysicalLetters c)
        (d + 1)) (Pi.single 0 1))) S.val) = 0)
    (hrowsQ : Set.range rowsW ⊆ Set.range rowsQ) (hrowL : ∀ i, (rowsW i).val ≤ S.val)
    (hcolsQ : ∀ k : Fin (d + 1), k.val ≤ S.val → (k ∈ Set.range colsW ↔ k ∈ Set.range colsQ)) :
    δ (rawProdCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse rowsQ colsQ BQ) (Shields.toeplitzLower (residuePhysicalLetters c)
        (d + 1)) (Pi.single 0 1))) n.val) = 0 := by
  classical
  set H := residuePhysicalRawMatrix c (d + 1) with hH
  have hHt : H = Shields.toeplitzLower (residuePhysicalLetters c) (d + 1) := rfl
  -- the creation column of the edited profile
  obtain ⟨χ, hχeq, hχval⟩ := Contact.terminal_correction_row_residual H S rowsY colsY rowsW colsW
    BY BW hABY hABW hBAW hrowsW hcolsY hSW (Pi.single 0 1)
  -- prefix agreement of the creation columns
  have hpre := creation_prefix_eq_of_literal_flags (residuePhysicalLetters c) rowsW colsW rowsQ colsQ
    BW BQ S.val hABW hBAW hABQ hrowsQ hrowL hcolsQ
  have hconv := creation_prefix_convolution_eq (residuePhysicalLetters c)
    (creationColumn (embeddedNegativeInverse rowsW colsW BW) H (Pi.single 0 1))
    (creationColumn (embeddedNegativeInverse rowsQ colsQ BQ) H (Pi.single 0 1))
    (L := n.val) (Nat.lt_succ_iff.mp n.isLt) (fun k hk => hpre k (hk.trans hnS))
  have hnd : n.val ≤ d := Nat.lt_succ_iff.mp n.isLt
  -- the correction scalar is a constant
  have hχδ : δ χ = 0 := by
    rw [hχval]
    have := toeplitz_mulVec_eq_rawProdCoeff (residuePhysicalLetters c)
      (creationColumn (embeddedNegativeInverse rowsY colsY BY) H (Pi.single 0 1))
      (Nat.lt_succ_iff.mp S.isLt)
    rw [Fin.eta] at this
    exact (congrArg δ this).trans hχ
  -- the pivot-column product at `n` is a constant
  have hd1 : a + (S.val + 1 - a) ≤ d + 1 := by have := S.isLt; omega
  have hν := window_pivot_product_fixed c hδ hd1 rowsW colsW BW hABW hBAW hL
    (by rw [show a + (S.val + 1 - a) = S.val + 1 by omega]; exact hR) hraw S n haS
    (by omega) han (by omega)
  -- the residual of the edited profile at `n`
  have hzero : (H *ᵥ creationColumn (embeddedNegativeInverse rowsY colsY BY) H (Pi.single 0 1)) n
      = 0 := by
    obtain ⟨j, hj⟩ := hn
    have := creation_column_on_retained_rows rowsY colsY H BY (Pi.single 0 1) hABY
    have h := congrFun this j
    simp only [Function.comp_apply, Pi.zero_apply] at h
    rwa [hj] at h
  have e2 : (H *ᵥ creationColumn (embeddedNegativeInverse rowsW colsW BW) H (Pi.single 0 1)) n =
      χ * (H *ᵥ (embeddedNegativeInverse rowsW colsW BW *ᵥ Pi.single S (1 : OtherField c.top))) n := by
    rw [hχeq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, hzero, zero_add,
      smul_eq_mul]
  have e1 : Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse rowsQ colsQ BQ) H (Pi.single 0 1))) n.val =
      (H *ᵥ creationColumn (embeddedNegativeInverse rowsW colsW BW) H (Pi.single 0 1)) n := by
    rw [← hconv]
    have := toeplitz_mulVec_eq_rawProdCoeff (residuePhysicalLetters c)
      (creationColumn (embeddedNegativeInverse rowsW colsW BW) H (Pi.single 0 1)) hnd
    rw [Fin.eta] at this
    exact this.symm
  change δ (Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse rowsQ colsQ BQ) H (Pi.single 0 1))) n.val) = 0
  rw [e1, e2]
  exact hδ.mul_fixed hχδ hν

end Rational

end SkewRestorationBash
