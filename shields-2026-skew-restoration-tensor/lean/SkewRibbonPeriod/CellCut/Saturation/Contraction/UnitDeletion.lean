-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/UnitDeletion.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/UnitDeletion.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/UnitDeletion.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.BoardMatrix
import SkewRibbonPeriod.CellCut.Saturation.Contraction.Contract
import SkewRibbonPeriod.CellCut.Saturation.Contraction.UnitLaplace

/-!
# Unit deletion: the whole contraction of a board determinant

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:all-unit-contraction`.

Under `h_i ↦ t H_{i-1}` (with `h_0 = 1`) the entry `h_{x_i - y_j}` of the Jacobi--Trudi matrix of a
board becomes `t H_{x_i - y_j - 1}` plus the unit `1` at the nonattacking positions `x_i = y_j`.
Expanding the determinant over the subsets `T` of those units, each unit deletes its row and
column, every unchosen unit becomes a negative zero `H_{-1}`, and the coefficient of `t^d` is the
signed sum over the `T` with `s - |T| = d` retained slots.  The Laplace sign of the chosen
positions, which preserve their relative order, is `(-1)^(∑ (i - j + 1))` after the original and
the retained phases are divided out.

The retained slots are enumerated in their original decreasing order by `ιR` and `ιC`: strictly
increasing maps onto the complement of the chosen rows, respectively columns.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

section Expansion

variable {R : Type*} [CommRing R]

/-- Expansion of `det (A + E)` over the sets of rows taken from `E`. -/
theorem det_add_eq_sum_rows {s : ℕ} (A E : Matrix (Fin s) (Fin s) R) :
    (A + E).det = ∑ S : Finset (Fin s),
      (Matrix.of fun i j => if i ∈ S then E i j else A i j).det := by
  classical
  have h := MultilinearMap.map_add_univ (Matrix.detRowAlternating (R := R) (n := Fin s)).toMultilinearMap
    (fun i => E i) (fun i => A i)
  have e : (A + E).det = (Matrix.detRowAlternating (R := R) (n := Fin s)).toMultilinearMap
      ((fun i => E i) + (fun i => A i)) := by
    rw [add_comm]; rfl
  rw [e, h]
  apply Finset.sum_congr rfl
  intro S _
  have : (Matrix.of fun i j => if i ∈ S then E i j else A i j) =
      (S.piecewise (fun i => E i) (fun i => A i) : Fin s → Fin s → R) := by
    ext i j
    by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi]
  rw [this]
  rfl

end Expansion

open Polynomial

variable {s : ℕ}

/-- The unit positions `x_i = y_j` of a board, as a `0/1` matrix over the polynomial ring. -/
noncomputable def unitMat (X Y : Fin s → ℤ) : Matrix (Fin s) (Fin s) (Polynomial CompleteRing) :=
  Matrix.of fun i j => if X i = Y j then 1 else 0

/-- The shifted entries `t H_{x_i - y_j - 1}`. -/
noncomputable def shiftMat (X Y : Fin s → ℤ) : Matrix (Fin s) (Fin s) (Polynomial CompleteRing) :=
  Matrix.of fun i j => Polynomial.X * Polynomial.C (complete (X i - Y j - 1))

/-- The substitution turns the board matrix into `t`-shifted entries plus the unit positions. -/
theorem contr_boardMat (X Y : Fin s → ℤ) :
    (boardMat X Y).map contr = shiftMat X Y + unitMat X Y := by
  ext i j
  simp only [Matrix.map_apply, boardMat, Matrix.of_apply, shiftMat, unitMat,
    Matrix.add_apply, contr_complete, sub_eq_zero]

theorem contr_boardDet (X Y : Fin s → ℤ) :
    contr (boardDet X Y) = (shiftMat X Y + unitMat X Y).det := by
  rw [← contr_boardMat, boardDet]
  exact (RingHom.map_det (contr : CompleteRing →+* Polynomial CompleteRing) _)

/-- The column of the unit in row `i`, when there is one. -/
noncomputable def uMap (X Y : Fin s → ℤ) (i : Fin s) : Fin s :=
  open Classical in if h : ∃ j, Y j = X i then h.choose else i

/-- Every row of `S` carries a unit position. -/
def Matched (X Y : Fin s → ℤ) (S : Finset (Fin s)) : Prop := ∀ i ∈ S, ∃ j, Y j = X i

theorem Y_uMap {X Y : Fin s → ℤ} {i : Fin s} (h : ∃ j, Y j = X i) : Y (uMap X Y i) = X i := by
  unfold uMap
  rw [dif_pos h]
  exact h.choose_spec

/-- A row of `S` without a unit position kills the term. -/
theorem term_unmatched (X Y : Fin s → ℤ) (S : Finset (Fin s)) (hS : ¬ Matched X Y S) :
    (Matrix.of fun i j => if i ∈ S then unitMat X Y i j else shiftMat X Y i j).det = 0 := by
  classical
  unfold Matched at hS
  push Not at hS
  obtain ⟨i, hi, hno⟩ := hS
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
  simp only [Matrix.of_apply, if_pos hi, unitMat]
  rw [if_neg]
  exact fun h => hno j h.symm

theorem uMap_strictMonoOn {X Y : Fin s → ℤ} (hX : StrictAnti X) (hY : StrictAnti Y)
    (S : Finset (Fin s)) (hS : Matched X Y S) : StrictMonoOn (uMap X Y) (S : Set (Fin s)) := by
  intro i hi i' hi' hlt
  have h1 := Y_uMap (hS i hi)
  have h2 := Y_uMap (hS i' hi')
  have : Y (uMap X Y i') < Y (uMap X Y i) := by
    rw [h1, h2]; exact hX hlt
  exact hY.lt_iff_gt.mp this

theorem card_image_uMap {X Y : Fin s → ℤ} (hX : StrictAnti X) (hY : StrictAnti Y)
    (S : Finset (Fin s)) (hS : Matched X Y S) : (S.image (uMap X Y)).card = S.card :=
  Finset.card_image_of_injOn (uMap_strictMonoOn hX hY S hS).injOn

theorem card_compl_image_uMap {X Y : Fin s → ℤ} (hX : StrictAnti X) (hY : StrictAnti Y)
    (S : Finset (Fin s)) (hS : Matched X Y S) :
    (S.image (uMap X Y))ᶜ.card = s - S.card := by
  rw [Finset.card_compl, card_image_uMap hX hY S hS, Fintype.card_fin]

theorem term_matched {X Y : Fin s → ℤ} (hX : StrictAnti X) (hY : StrictAnti Y)
    (S : Finset (Fin s)) (hS : Matched X Y S) (ιR ιC : Fin (s - S.card) → Fin s)
    (hR : StrictMono ιR) (hC : StrictMono ιC)
    (hRr : ∀ x, x ∈ Set.range ιR ↔ x ∉ S)
    (hCr : ∀ x, x ∈ Set.range ιC ↔ x ∉ S.image (uMap X Y)) :
    (Matrix.of fun i j => if i ∈ S then unitMat X Y i j else shiftMat X Y i j).det =
      (-1) ^ (∑ i ∈ S, ((i : ℕ) + (uMap X Y i : ℕ))) * (Polynomial.X ^ (s - S.card) *
        Polynomial.C (Matrix.of fun a b : Fin (s - S.card) =>
          complete (X (ιR a) - Y (ιC b) - 1)).det) := by
  classical
  have hu := uMap_strictMonoOn hX hY S hS
  have hN : ∀ i ∈ S, ∀ j,
      (Matrix.of fun i j => if i ∈ S then unitMat X Y i j else shiftMat X Y i j) i j =
        if j = uMap X Y i then 1 else 0 := by
    intro i hi j
    simp only [Matrix.of_apply, if_pos hi, unitMat]
    have h1 := Y_uMap (hS i hi)
    by_cases hj : j = uMap X Y i
    · rw [if_pos hj, if_pos]; rw [hj, h1]
    · rw [if_neg hj, if_neg]
      intro h
      apply hj
      exact hY.injective (by rw [h1]; exact h.symm)
  rw [det_unit_rows S.card s S rfl (uMap X Y) _ (s - S.card) ιR ιC hu hN hR hC hRr hCr]
  congr 1
  have : (Matrix.of fun i j => if i ∈ S then unitMat X Y i j else shiftMat X Y i j).submatrix
      ιR ιC = (Polynomial.X : Polynomial CompleteRing) •
        (Matrix.of fun a b : Fin (s - S.card) =>
          complete (X (ιR a) - Y (ιC b) - 1)).map Polynomial.C := by
    ext a b
    have hnot : ιR a ∉ S := (hRr _).mp ⟨a, rfl⟩
    simp [shiftMat, hnot]
  rw [this, Matrix.det_smul, Fintype.card_fin]
  congr 1
  exact (RingHom.map_det (Polynomial.C : CompleteRing →+* Polynomial CompleteRing) _).symm

/-- The retained determinant `det (H_{x_i - 1 - y_j})` over the rows outside `S` and the columns
outside the columns of its units, each in increasing order. -/
noncomputable def retDet (X Y : Fin s → ℤ) (S : Finset (Fin s)) : CompleteRing :=
  if h : (S.image (uMap X Y))ᶜ.card = s - S.card then
    (Matrix.of fun a b : Fin (s - S.card) =>
      complete (X (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) a) -
        Y ((S.image (uMap X Y))ᶜ.orderEmbOfFin h b) - 1)).det
  else 0

theorem coeff_term {X Y : Fin s → ℤ} (hX : StrictAnti X) (hY : StrictAnti Y)
    (S : Finset (Fin s)) (hS : Matched X Y S) (d : ℕ) :
    (Matrix.of fun i j => if i ∈ S then unitMat X Y i j else shiftMat X Y i j).det.coeff d =
      if S.card + d = s then (-1) ^ (∑ i ∈ S, ((i : ℕ) + (uMap X Y i : ℕ))) * retDet X Y S
      else 0 := by
  have hc := card_compl_image_uMap hX hY S hS
  have hr : Sᶜ.card = s - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [term_matched hX hY S hS (Sᶜ.orderEmbOfFin hr) ((S.image (uMap X Y))ᶜ.orderEmbOfFin hc)
    (OrderEmbedding.strictMono _) (OrderEmbedding.strictMono _)
    (fun x => by rw [Finset.range_orderEmbOfFin]; simp)
    (fun x => by rw [Finset.range_orderEmbOfFin]; simp)]
  rw [retDet, dif_pos hc]
  have hcard : S.card ≤ s := by simpa using Finset.card_le_univ S
  have : ((-1 : Polynomial CompleteRing) ^ (∑ i ∈ S, ((i : ℕ) + (uMap X Y i : ℕ)))) *
      (Polynomial.X ^ (s - S.card) * Polynomial.C (Matrix.of fun a b : Fin (s - S.card) =>
        complete (X (Sᶜ.orderEmbOfFin hr a) - Y ((S.image (uMap X Y))ᶜ.orderEmbOfFin hc b) - 1)).det)
      = Polynomial.C ((-1) ^ (∑ i ∈ S, ((i : ℕ) + (uMap X Y i : ℕ))) *
          (Matrix.of fun a b : Fin (s - S.card) =>
        complete (X (Sᶜ.orderEmbOfFin hr a) - Y ((S.image (uMap X Y))ᶜ.orderEmbOfFin hc b) - 1)).det)
        * Polynomial.X ^ (s - S.card) := by
    simp only [map_mul, map_pow, map_neg, map_one]; ring
  rw [this, Polynomial.coeff_C_mul_X_pow]
  by_cases h : S.card + d = s
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

/-- The Laplace sign of the chosen unit positions after the original phase `(-1)^(s-1)` and the
retained phase `(-1)^(d-1)` are divided out: `(-1)^(∑ (i - j + 1))` over the chosen positions
`(i, j = u i)`, up to parity. -/
noncomputable def unitSign (X Y : Fin s → ℤ) (S : Finset (Fin s)) : CompleteRing :=
  (-1) ^ (∑ i ∈ S, ((i : ℕ) + (uMap X Y i : ℕ) + 1))

open Classical in
/-- **Whole contraction of a board** (`eq:all-unit-contraction`): the contraction `ψ_d` of the
signed numerator is the sum over the sets `S` of chosen unit rows (`s - |S| = d` slots retained) of
the unit sign times the retained slot determinant `(-1)^(d-1) det (H_{x_i - 1 - y_j})`. -/
theorem psi_boardQ {X Y : Fin s → ℤ} (hX : StrictAnti X) (hY : StrictAnti Y) {d : ℕ}
    (hd : 1 ≤ d) :
    psi d (boardQ X Y) = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin s) =>
        Matched X Y S ∧ S.card + d = s),
      unitSign X Y S * ((-1) ^ (d - 1) * retDet X Y S) := by
  classical
  have h1 : psi d (boardQ X Y) = (-1) ^ (s - 1) * (contr (boardDet X Y)).coeff d := by
    unfold psi boardQ
    rw [map_mul, map_pow, map_neg, map_one]
    have : ((-1 : Polynomial CompleteRing) ^ (s - 1)) = Polynomial.C ((-1) ^ (s - 1)) := by
      simp
    rw [this, Polynomial.coeff_C_mul]
  rw [h1, contr_boardDet, det_add_eq_sum_rows, Polynomial.finset_sum_coeff, Finset.mul_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : Matched X Y S
  · rw [coeff_term hX hY S hS d]
    by_cases hc : S.card + d = s
    · have hsum : ∑ i ∈ S, ((i : ℕ) + (uMap X Y i : ℕ) + 1) =
          ∑ i ∈ S, ((i : ℕ) + (uMap X Y i : ℕ)) + S.card := by
        rw [Finset.sum_add_distrib]; simp
      have hs : s - 1 = S.card + (d - 1) := by omega
      rw [if_pos hc, if_pos ⟨hS, hc⟩, unitSign, hsum, pow_add, hs, pow_add]
      ring
    · rw [if_neg hc, if_neg (fun h => hc h.2), mul_zero]
  · rw [term_unmatched X Y S hS, Polynomial.coeff_zero, mul_zero,
      if_neg (fun h => hS h.1)]

open Classical in
/-- The rows of a board carrying a unit position `x_i = y_j`. -/
noncomputable def unitRows (X Y : Fin s → ℤ) : Finset (Fin s) :=
  Finset.univ.filter fun i => ∃ j, Y j = X i

theorem matched_unitRows (X Y : Fin s → ℤ) : Matched X Y (unitRows X Y) := by
  intro i hi
  unfold unitRows at hi
  simpa using hi

theorem subset_unitRows {X Y : Fin s → ℤ} {S : Finset (Fin s)} (hS : Matched X Y S) :
    S ⊆ unitRows X Y := by
  intro i hi
  unfold unitRows
  simpa using hS i hi

open Classical in
/-- **No contracted layer below the number of retained slots of the full unit deletion.** -/
theorem psi_boardQ_eq_zero {X Y : Fin s → ℤ} (hX : StrictAnti X) (hY : StrictAnti Y) {d : ℕ}
    (hd : d + (unitRows X Y).card < s) : psi d (boardQ X Y) = 0 := by
  have h1 : psi d (boardQ X Y) = (-1) ^ (s - 1) * (contr (boardDet X Y)).coeff d := by
    unfold psi boardQ
    rw [map_mul, map_pow, map_neg, map_one]
    have : ((-1 : Polynomial CompleteRing) ^ (s - 1)) = Polynomial.C ((-1) ^ (s - 1)) := by
      simp
    rw [this, Polynomial.coeff_C_mul]
  rw [h1, contr_boardDet, det_add_eq_sum_rows, Polynomial.finset_sum_coeff, Finset.sum_eq_zero,
    mul_zero]
  intro S _
  by_cases hS : Matched X Y S
  · rw [coeff_term hX hY S hS d, if_neg]
    intro h
    have := Finset.card_le_card (subset_unitRows hS)
    omega
  · rw [term_unmatched X Y S hS, Polynomial.coeff_zero]

open Classical in
/-- **The minimum layer** is the single term `S = unitRows`, with `s - |S|` retained slots. -/
theorem psi_boardQ_minimum {X Y : Fin s → ℤ} (hX : StrictAnti X) (hY : StrictAnti Y)
    (hd : 1 ≤ s - (unitRows X Y).card) :
    psi (s - (unitRows X Y).card) (boardQ X Y) =
      unitSign X Y (unitRows X Y) * ((-1) ^ (s - (unitRows X Y).card - 1) *
        retDet X Y (unitRows X Y)) := by
  have hle : (unitRows X Y).card ≤ s := by simpa using Finset.card_le_univ (unitRows X Y)
  rw [psi_boardQ hX hY hd]
  have : Finset.univ.filter (fun S : Finset (Fin s) =>
      Matched X Y S ∧ S.card + (s - (unitRows X Y).card) = s) = {unitRows X Y} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hS, hc⟩
      exact Finset.eq_of_subset_of_card_le (subset_unitRows hS) (by omega)
    · rintro rfl
      exact ⟨matched_unitRows X Y, by omega⟩
  rw [this, Finset.sum_singleton]

/-- When every chosen unit sits on the subdiagonal `(j + 1, j)`, the sign `ε_T` is `1`. -/
theorem unitSign_subdiagonal (X Y : Fin s → ℤ) (S : Finset (Fin s))
    (h : ∀ i ∈ S, ((uMap X Y i : Fin s) : ℕ) + 1 = i) : unitSign X Y S = 1 := by
  unfold unitSign
  have : ∑ i ∈ S, ((i : ℕ) + (uMap X Y i : ℕ) + 1) = ∑ i ∈ S, (2 * (i : ℕ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have := h i hi
    omega
  rw [this, ← Finset.mul_sum, pow_mul]
  simp

end SkewRibbonPeriod
