/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsChi.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CompUnitCellRead
import SkewRestorationClock.Cell.LowHeads
import SkewRestorationClock.Domino.PrivateGPres

/-!
# The monic of a component is fixed by the variation of `lem:two-starts`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, `lem:two-starts`): "By the monic gradient [...]
`∂_{z^p u} χ = [z^S] 𝓗 U_K U_{K^*} z^p u = [z^w] W u = ρ(u) = 0`".

For a component `[g, y]`, `y = g + S`, `S = p + w`, of a padded inverse `L` of the Toeplitz square
of `jtSeries` (`CompData`):

* `lgy_mul_value`: `L[g, y] · [z^S] (𝓗 U_A) = 1` (the right identity at the row `y`);
* `lgy_inv_eq_value`: `L[g, y]⁻¹` is the terminal value `[z^S] (𝓗 U)` of the proper board of the
  component (`blk (compInv L g y) g g (S + 1)`), the monic `χ`;
* `dLgy_zero_of_rho`: for a variation with log input `z^p u` and `ρ_K(u) = 0` for the series `W` of
  the proper board of the component, `D L[g, y] = 0` (`deriv_chi_board`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon Matrix PowerSeries Finset

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
  {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}

/-- **The right identity at the row `y`**: `L[g, y] [z^S] (H U_A) = 1`. -/
theorem lgy_mul_value (hcomp : CompData (toep (m + 1) H) L C I g y) {S : ℕ}
    (hy : (y : ℕ) = g + S) : L g y * coeff S (H * compU H L g y) = 1 := by
  have hv : ∀ x, x < g → (fun c => L c y) x = 0 := fun x hx => hcomp.cutL x y hx hcomp.hgy
  have hgi : g ≤ (⟨(g : ℕ) + S, by have := y.2; omega⟩ : Fin (m + 1)) :=
    Fin.le_def.mpr (by simp)
  have hsum := sum_toep_vec H (fun c => L c y) g hv hgi
  have hrow : (⟨(g : ℕ) + S, by have := y.2; omega⟩ : Fin (m + 1)) = y := Fin.ext (by simp; omega)
  have h1 : ∑ x' : Fin (m + 1), toep (m + 1) H ⟨(g : ℕ) + S, by have := y.2; omega⟩ x' * L x' y =
      1 := by
    have := hcomp.inv.mul_apply_right ⟨(g : ℕ) + S, by have := y.2; omega⟩ y
    rw [Matrix.mul_apply] at this
    rw [this, hcomp.inv.right _ (by rw [hrow]; exact hcomp.hy) y hcomp.hy]
    simp [hrow]
  rw [h1] at hsum
  have e4 : (g : ℕ) + S - g = S := by omega
  simp only [e4] at hsum
  rw [PowerSeries.coeff_mul] at hsum
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun ab hab => ?_) hsum.symm
  have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have hb : (g : ℕ) + ab.2 ≤ y := by omega
  rw [coeff_vecSeries _ _ (by have := y.2; omega), coeff_compU hcomp hb]
  have hne := hcomp.ne
  field_simp

section Lambda

variable {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}

/-- **The monic of a component is the terminal value of its proper board**:
`L[g, y]⁻¹ = [z^S] (𝓗 U)` for `U` the unit of `blk (compInv L g y) g g (S + 1)`. -/
theorem lgy_inv_eq_value (hcomp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y)
    {S : ℕ} (hy : (y : ℕ) = g + S) :
    (L g y)⁻¹ = coeff S (valueV S (Operators.blk (compInv L g y) g g (S + 1)) jtSeries) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← lgy_mul_value hcomp hy]
  congr 1
  exact (Operators.coeff_mul_congr_right (a := jtSeries) (N := S)
    (fun k hk => compU_eq_unitU_block hcomp hy k hk) le_rfl).symm

/-- **The proper board of a component is a padded inverse.** -/
theorem compBlock_isPaddedInverse
    (hcomp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y) {S : ℕ}
    (hy : (y : ℕ) = g + S) :
    ∃ C' I' : Finset (Fin (S + 1)),
      IsPaddedInverse (mulMat S (jtSeries : LambdaField⟦X⟧))
        (Operators.blk (compInv L g y) g g (S + 1)) C' I' := by
  have h' : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) (compInv L g y)
      ((C ∩ Icc g y).erase g) ((I ∩ Icc g y).erase y) := by
    rw [← toep_eq_mulMat_gen]; exact hcomp.compInv_isPaddedInverse
  have hw : (g : ℕ) + (S + 1) ≤ m + 1 := by have := y.2; omega
  exact ⟨_, _, isPaddedInverse_blk h' hw (compInv_isCut_left L g y)
    (by have := compInv_isCut_right L g y; rwa [show (g : ℕ) + (S + 1) = (y : ℕ) + 1 by omega])⟩

/-- **`D χ = ρ(u) = 0` for the monic of a component** (the monic gradient of `lem:cell-blocks`
for the proper board of the component): a variation with log input `z^p u`, `S = p + w`, and
`ρ_K(u) = 0` for the series `W` of the proper board of the component fixes `L[g, y]`. -/
theorem dLgy_zero_of_rho (hcomp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y)
    {S p w : ℕ} (hSpw : S = p + w) (hy : (y : ℕ) = g + S) (D : DerOn LambdaField)
    (u : Fin (w + 1) → LambdaField) (hvar : IsVariation D (S + 1) jtSeries (X ^ p * ofVec w u))
    (hu : rhoRow w (boardW S (Operators.blk (compInv L g y) g g (S + 1)) jtSeries) ⬝ᵥ u = 0) :
    D (L g y) = 0 := by
  obtain ⟨C', I', hLb⟩ := compBlock_isPaddedInverse hcomp hy
  have h1 : D ((L g y)⁻¹) = 0 := by
    rw [lgy_inv_eq_value hcomp hy, deriv_chi_board hSpw hLb D u hvar, hu]
  have h2 := Domino.der_inv_gen D (L g y)⁻¹
  rw [inv_inv, h1, mul_zero] at h2
  exact h2

/-- Two products agree through degree `N` when their factors do. -/
theorem coeff_mul_congr_low {a a' b b' : LambdaField⟦X⟧} {N : ℕ}
    (ha : ∀ k, k ≤ N → coeff k a = coeff k a') (hb : ∀ k, k ≤ N → coeff k b = coeff k b')
    {n : ℕ} (hn : n ≤ N) : coeff n (a * b) = coeff n (a' * b') := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [ha x.1 (by omega), hb x.2 (by omega)]

/-- **The cell input agrees with the unit of the board below `p`.** -/
theorem compU_eq_uSer_low {W : LambdaField⟦X⟧} {p w : ℕ}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W) :
    ∀ k, k < p → coeff k (compU jtSeries L g y) = coeff k (uSer jtSeries L) := by
  intro k hk
  have hU : (uSer jtSeries L)⁻¹ * uSer jtSeries L = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [R.U1]; exact one_ne_zero)
  have e : compU jtSeries L g y = (compU jtSeries L g y * (uSer jtSeries L)⁻¹) *
      uSer jtSeries L := by
    linear_combination (-(compU jtSeries L g y)) * hU
  rw [e, PowerSeries.coeff_mul, Finset.sum_eq_single (0, k)]
  · simp [R.coeffQ (by omega : 0 < p)]
  · intro ab hab hne
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have h1 : ab.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by simp at this ⊢; omega))
    rw [R.coeffQ (by omega), if_neg h1, zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h

/-- The proper inverse of the reflected component is the reflection of the proper inverse. -/
theorem compInv_antiT_eq (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (g y : Fin (m + 1)) :
    compInv (antiT L) y.rev g.rev = antiT (compInv L g y) := by
  ext c i
  rw [compInv_antiT, antiT_apply]

/-- **The series of the proper board of a component agrees with the series `W` of the board
through degree `w < p`**: `W = 𝓗 U_K U_{K^*}` for the proper board of the cell, from the
first-window equalities `fw`, `fw'`. -/
theorem coeffBlock_eq {W : LambdaField⟦X⟧} {p w : ℕ}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W) :
    ∀ k, k ≤ w → coeff k (boardW (p + w) (Operators.blk (compInv L g y) g g (p + w + 1))
      jtSeries) = coeff k W := by
  have hy := R.hy
  have hgm := y.2
  have h1 : ∀ k, k ≤ w → coeff k (unitU (p + w) (Operators.blk (compInv L g y) g g (p + w + 1))
      jtSeries) = coeff k (uSer jtSeries L) := fun k hk => by
    rw [← compU_eq_unitU_block R.comp hy k (by omega),
      compU_eq_uSer_low R k (by have := R.hwp; omega)]
  have h2 : ∀ k, k ≤ w → coeff k (unitU (p + w)
      (antiT (Operators.blk (compInv L g y) g g (p + w + 1))) jtSeries) =
      coeff k (uSer jtSeries (antiT L)) := fun k hk => by
    have hb : Operators.blk (compInv (antiT L) y.rev g.rev) y.rev y.rev (p + w + 1) =
        antiT (Operators.blk (compInv L g y) g g (p + w + 1)) := by
      rw [compInv_antiT_eq]
      exact Operators.blk_antiT _ (by simp only [Fin.val_rev]; omega)
    rw [← hb, ← compU_eq_unitU_block (compData_rev R.comp) (S := p + w)
      (by simp only [Fin.val_rev]; omega) k (by omega)]
    exact compU_eq_uSer_low R.turn k (by have := R.hwp; omega)
  intro k hk
  rw [R.hW k (by omega)]
  unfold boardW wOf
  rw [mul_assoc]
  exact Operators.coeff_mul_congr_right (a := jtSeries) (N := w)
    (fun k hk => coeff_mul_congr_low (N := w) h1 h2 hk) hk

/-- **`ρ` of the proper board of a component is `ρ` of the board.** -/
theorem rhoBlock_eq {W : LambdaField⟦X⟧} {p w : ℕ}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W) :
    rhoRow w (boardW (p + w) (Operators.blk (compInv L g y) g g (p + w + 1)) jtSeries) =
      rhoRow w W := by
  funext j
  exact coeffBlock_eq R _ (by omega)

/-- **The Gram matrix of the proper board of a component is that of the board.** -/
theorem gramBlock_eq {W : LambdaField⟦X⟧} {p w : ℕ}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W) :
    gram w (boardW (p + w) (Operators.blk (compInv L g y) g g (p + w + 1)) jtSeries) =
      gram w W := by
  ext i j
  simp only [Operators.gram, Matrix.of_apply]
  split_ifs with h
  · exact coeffBlock_eq R _ (by omega)
  · rfl

/-- **`D χ = 0` for the monic of a cell read** (`D χ = ρ(u) = 0`, the monic gradient): a variation
with log input `z^p u`, `ρ(u) = 0`, fixes `L[g, y]`. -/
theorem dLgy_zero_of_cellRead {W : LambdaField⟦X⟧} {p w : ℕ}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W) (D : DerOn LambdaField)
    {u : Fin (w + 1) → LambdaField}
    (hvar : IsVariation D (m + 1) jtSeries (X ^ p * ofVec w u)) (hu : rhoRow w W ⬝ᵥ u = 0) :
    D (L g y) = 0 := by
  have hy := R.hy
  have hgm := y.2
  exact dLgy_zero_of_rho R.comp (S := p + w) rfl hy D u
    (fun n hn => hvar n (by omega)) (by rw [rhoBlock_eq R]; exact hu)

end Lambda

end SkewRestorationClock.Cell
