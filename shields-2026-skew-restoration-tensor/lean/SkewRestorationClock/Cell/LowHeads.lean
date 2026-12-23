/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/LowHeads.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.LowFree
import SkewRestorationClock.Cell.CopyFreeHead
import SkewRestorationClock.Cell.AdmitBoard
import SkewRestorationClock.Domino.Block0
import SkewRestorationClock.Strip.Band
import SkewRestorationClock.Operators.Chi

/-!
# The heads of the cell board are rational in the letters below `p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`): the variation with log input `z^p u` "fixes the initial and
terminal caps and `ρ`".

For a connected cell `K` of span `m = p + w`, `w < p`, with heights `H_K(w) = H_K(p - 1) = 1`, the
board has the cuts `IsCut L (w + 1)` and `IsCut L p`.  The coefficients of `U = 1 - L 𝓗` through `w`
involve only the block `[0, w]` of `L` and `h_0, …, h_w`, so they are free of every letter `h_S`,
`S ≥ p`; the heads `A_+ = P[0, w]`, `T_+ = P[p, p + w]`, the coefficients `0, …, w` of the series
`W` and the Gram matrix are then quotients of polynomials free of `h_p, …, h_m`
(`lowFree p m`).  The heads of the turned reading follow from the reflection `T^σ = (A^{-σ})^*`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid SkewRestorationClock.Words Matrix PowerSeries

/-- **The low coefficients of `U` come from the block `[0, w]` of the board.** -/
theorem lowCoeffs_unitU_win {S : ℕ+} {m w : ℕ} (hw : w < (S : ℕ)) (hwm : w ≤ m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hc : IsCut L (w + 1)) :
    LowCoeffs S w (unitU m L jtSeries) := by
  intro j hj
  have hwin : 0 + (w + 1) ≤ m + 1 := by omega
  have hLb := isPaddedInverse_blk hL hwin (fun k l hk => by omega) (by simpa using hc)
  unfold unitU
  rw [map_sub, coeff_one, coeff_ofVec_of_lt _ (by omega : j < m + 1)]
  simp only [Matrix.mulVec, dotProduct, coeffVec]
  rw [sub_eq_add_neg]
  refine LetterFree.add (by split_ifs <;> [exact LetterFree.one; exact LetterFree.zero])
    (LetterFree.neg (LetterFree.sum _ _ fun l _ => ?_))
  by_cases hl : (l : ℕ) ≤ w
  · have e : L ⟨j, by omega⟩ l = Operators.blk L 0 0 (w + 1) ⟨j, by omega⟩ ⟨l, by omega⟩ := by
      rw [Operators.blk_apply_win L hwin]
      simp only [winEmb, zero_add]
    rw [e]
    exact LetterFree.mul (letterFree_padded hw hLb _ _) (letterFree_jt (by omega))
  · have h0 : L ⟨j, by omega⟩ l = 0 := by
      have := hc j l (by omega) (by omega)
      exact (Operators.ext_fin L ⟨j, by omega⟩ l).symm.trans this
    rw [h0, zero_mul]; exact LetterFree.zero

theorem isCut_last {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    IsCut L (m + 1) := fun k l _ hl => by
  unfold Operators.ext
  rw [dif_neg (by omega)]

/-- **The heads, the series `W` and the Gram matrix of the cell board are rational in the letters
below `p`.**  `K` is a connected cell of span `p + w`, `w < p`, with heights
`H_K(w) = H_K(p - 1) = 1`; `lowFree p (p + w)` is the field of quotients of polynomials free of
`h_p, …, h_{p+w}`. -/
theorem lowFree_heads {r : ℕ} (Q : Profile (r + 1)) {p w : ℕ} (hp : 1 ≤ p) (hw : w < p)
    (hspan : Prof.span Q = p + w) (hHw : heightB Q.cells w = 1)
    (hHp : heightB Q.cells (p - 1) = 1) :
    (∀ i j, headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries i j ∈
        lowFree p (Prof.span Q)) ∧
      (∀ i j, headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries i j ∈
        lowFree p (Prof.span Q)) ∧
      (∀ j, rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) j ∈
        lowFree p (Prof.span Q)) ∧
      (∀ i j, gram w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) i j ∈
        lowFree p (Prof.span Q)) := by
  set m := Prof.span Q with hm
  set L := Prof.properPaddedInverse Q with hLdef
  have hL := Prof.isPaddedInverse_properPaddedInverse Q
  have h0 := Prof.properPadded_zero_notMem Q
  have hlast := Prof.properPadded_last_notMem Q
  obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hL h0 hlast
  have c1 : IsCut L (w + 1) := Domino.isCut_properPaddedInverse Q (by omega) hHw
  have c2 : IsCut L p := Strip.isCut_properPadded_generic Q hp (by omega) hHp
  have c1' : IsCut (antiT L) (w + 1) :=
    isCut_antiT_of L (by omega) (by rw [show m + 1 - (w + 1) = p by omega]; exact c2)
  have hU : ∀ S : ℕ+, p ≤ (S : ℕ) → LowCoeffs S w (unitU m L jtSeries) := fun S hS =>
    lowCoeffs_unitU_win (by omega) (by omega) hL c1
  have hU' : ∀ S : ℕ+, p ≤ (S : ℕ) → LowCoeffs S w (unitU m (antiT L) jtSeries) := fun S hS =>
    lowCoeffs_unitU_win (by omega) (by omega) hL' c1'
  have hU0 : constantCoeff (unitU m L jtSeries) = 1 :=
    constantCoeff_unitU L jtSeries (hL.row_eq_zero 0 h0)
  have hW : ∀ S : ℕ+, p ≤ (S : ℕ) → LowCoeffs S w (boardW m L jtSeries) := fun S hS => by
    unfold boardW wOf
    exact LowCoeffs.mul (lowCoeffs_jt (by omega)) (LowCoeffs.mul (hU S hS) (hU' S hS))
  refine ⟨fun i j S hS _ => ?_, fun i j S hS _ => ?_, fun j S hS _ => ?_, fun i j S hS _ => ?_⟩
  · exact head_block_letterFree (by omega) hL (by omega) (isCut_zero L) (by simpa using c1)
      (hU S hS) hU0 i j
  · exact head_block_letterFree (by omega) hL (by omega) c2
      (by rw [show p + (w + 1) = m + 1 by omega]; exact isCut_last L) (hU S hS) hU0 i j
  · exact hW S hS _ (by omega)
  · simp only [Operators.gram, Matrix.of_apply]
    split_ifs
    · exact hW S hS _ (by omega)
    · exact LetterFree.zero

section Reflect

variable {K : Type*} [Field K]

/-- The inverse of a matrix with entries in a subfield has entries in it. -/
theorem inv_entries_mem (F : Subfield K) {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ F) (i j : Fin n) : M⁻¹ i j ∈ F := by
  let M0 : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => ⟨M i j, h i j⟩
  have hM : M = M0.map F.subtype := by ext; rfl
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', hM, ← RingHom.mapMatrix_apply,
    ← RingHom.map_adjugate, ← RingHom.map_det, RingHom.mapMatrix_apply]
  exact F.mul_mem (F.inv_mem (show ((M0.det : F) : K) ∈ F from M0.det.2))
    (show (((M0.adjugate i j : F)) : K) ∈ F from (M0.adjugate i j).2)

/-- The adjoint with respect to a form with entries in a subfield preserves the entries in it. -/
theorem adj_entries_mem (F : Subfield K) {n : ℕ} (G X : Matrix (Fin n) (Fin n) K)
    (hG : ∀ i j, G i j ∈ F) (hX : ∀ i j, X i j ∈ F) (i j : Fin n) : adj G X i j ∈ F := by
  unfold adj
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact F.sum_mem fun k _ => F.mul_mem (F.sum_mem fun l _ =>
    F.mul_mem (inv_entries_mem F G hG i l) (hX k l)) (hG k j)

end Reflect

/-- **All four heads of the end data lie in the field**, given the plus heads and the Gram matrix:
the minus heads are the reflections `A_- = (T_+)^*`, `T_- = (A_+)^*`. -/
theorem endHeads_mem {w : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (F : Subfield LambdaField)
    (hG : ∀ i j, gram w W i j ∈ F) (hA : ∀ i j, E.A 1 i j ∈ F) (hT : ∀ i j, E.T 1 i j ∈ F) :
    (∀ σ i j, E.A σ i j ∈ F) ∧ (∀ σ i j, E.T σ i j ∈ F) := by
  have hGu := isUnit_det_gram (w := w) hW
  have hs := gram_symm (w := w) (K := LambdaField) W
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have eT : E.T (-1) = adj (gram w W) (E.A 1) := by
    have := E.turn (-1); rwa [neg_neg] at this
  have eA : E.A (-1) = adj (gram w W) (E.T 1) := by
    have h1 : E.T 1 = adj (gram w W) (E.A (-1)) := E.turn 1
    rw [h1, adj_adj hGu hs]
  have hAm : ∀ i j, E.A (-1) i j ∈ F := fun i j => by
    rw [eA]; exact adj_entries_mem F _ _ hG hT i j
  have hTm : ∀ i j, E.T (-1) i j ∈ F := fun i j => by
    rw [eT]; exact adj_entries_mem F _ _ hG hA i j
  refine ⟨fun σ => ?_, fun σ => ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · exact hA
    · exact hAm
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · exact hT
    · exact hTm

/-- **The monic of the cell board is fixed by the variation with a driver in `R_0`**
(`D χ = ρ(u)`, `m = p + w`): the derivative of the terminal value
`χ = [z^m] (𝓗 U)` is `[z^m] (W · 𝓗 z^p u) = [z^w] (W u) = ρ(u)`. -/
theorem deriv_chi_board {m p w : ℕ} (hm : m = p + w)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (D : DerOn LambdaField)
    (u : Fin (w + 1) → LambdaField) (hvar : IsVariation D (m + 1) jtSeries (X ^ p * ofVec w u)) :
    D (coeff m (valueV m L jtSeries)) = rhoRow w (boardW m L jtSeries) ⬝ᵥ u := by
  rw [derivation_chi_toeplitz D hL]
  have h1 : coeff m (unitU m (antiT L) jtSeries * unitU m L jtSeries * serD D jtSeries) =
      coeff m (unitU m (antiT L) jtSeries * unitU m L jtSeries *
        (jtSeries * (X ^ p * ofVec w u))) :=
    Operators.coeff_mul_congr_right (fun k hk => hvar k (by omega)) le_rfl
  rw [h1]
  have e : unitU m (antiT L) jtSeries * unitU m L jtSeries * (jtSeries * (X ^ p * ofVec w u)) =
      X ^ p * (boardW m L jtSeries * ofVec w u) := by
    unfold boardW wOf
    ring
  have hmp : coeff m (X ^ p * (boardW m L jtSeries * ofVec w u)) =
      coeff w (boardW m L jtSeries * ofVec w u) := by
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), show m - p = w by omega]
  rw [e, hmp, Operators.coeff_mul_eq_sum_rev]
  simp only [dotProduct, rhoRow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_ofVec_fin]

/-- **The end data of a cell lie in the low field.**  With the end heads `E` identified with the
heads of the cell board (`hA`, `hT`), all four heads, the coefficients of `ρ` and the Gram matrix
are quotients of polynomials free of `h_p, …, h_{p+w}`. -/
theorem lowFree_endHeads {r : ℕ} (Q : Profile (r + 1)) {p w : ℕ} (hp : 1 ≤ p) (hw : w < p)
    (hspan : Prof.span Q = p + w) (hHw : heightB Q.cells w = 1)
    (hHp : heightB Q.cells (p - 1) = 1)
    (E : EndHeads LambdaField w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries))
    (hA : E.A 1 = headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries)
    (hT : E.T 1 = headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries) :
    (∀ σ i j, E.A σ i j ∈ lowFree p (Prof.span Q)) ∧
      (∀ σ i j, E.T σ i j ∈ lowFree p (Prof.span Q)) ∧
      (∀ j, rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) j ∈
        lowFree p (Prof.span Q)) ∧
      (∀ i j, gram w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) i j ∈
        lowFree p (Prof.span Q)) := by
  obtain ⟨h1, h2, h3, h4⟩ := lowFree_heads Q hp hw hspan hHw hHp
  have hW : constantCoeff (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ≠ 0 := by
    have hL := Prof.isPaddedInverse_properPaddedInverse Q
    obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hL (Prof.properPadded_zero_notMem Q)
      (Prof.properPadded_last_notMem Q)
    have hH : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
      rw [constantCoeff_jtSeries]; exact one_ne_zero
    refine constantCoeff_wOf hH ?_ ?_
    · rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 (Prof.properPadded_zero_notMem Q))]
      exact one_ne_zero
    · rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  obtain ⟨hAm, hTm⟩ := endHeads_mem hW E _ h4 (fun i j => by rw [hA]; exact h1 i j)
    (fun i j => by rw [hT]; exact h2 i j)
  exact ⟨hAm, hTm, h3, h4⟩

end SkewRestorationClock.Cell
