/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.Enumerate

/-!
# The exact tableau numbers of the coarser data

`subsec:coarse-descent`: the three examples in which coarser tableau statistics agree while the
exact descent counts differ.  All numbers are obtained by kernel evaluation of the layered count
of standard fillings.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing

/-- The cells of the skew shape with row lengths `lam` over `mu`. -/
def cellList (lam mu : List ℕ) : List Cell :=
  (List.range lam.length).flatMap fun i =>
    (List.range' (mu.getD i 0) (lam.getD i 0 - mu.getD i 0)).map fun j => ((i : ℤ), (j : ℤ))

/-- The diagram of the skew shape. -/
def shape (lam mu : List ℕ) : Diagram := (cellList lam mu).toFinset

/-- The weight recording the descent set as the binary number `∑_{i ∈ S} 2^{i-1}`. -/
def maskWeight (i : ℕ) (b : Bool) : ℕ := if b then 2 ^ (i - 1) else 0

/-- The weight counting the descents. -/
def numberWeight (_ : ℕ) (b : Bool) : ℕ := if b then 1 else 0

/-- The weight of the major index. -/
def majorWeight (i : ℕ) (b : Bool) : ℕ := if b then i else 0

theorem sum_weight_number {D : Diagram} (T : SYT D) :
    ∑ i ∈ Ico 1 D.card, numberWeight i (decide (i ∈ desSet T.1)) = (desSet T.1).card := by
  simp only [numberWeight, decide_eq_true_eq]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter,
    inter_eq_right.2 (desSet_subset _)]

theorem sum_weight_major {D : Diagram} (T : SYT D) :
    ∑ i ∈ Ico 1 D.card, majorWeight i (decide (i ∈ desSet T.1)) = ∑ i ∈ desSet T.1, i := by
  simp only [majorWeight, decide_eq_true_eq]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (desSet_subset _)]

/-- The number of standard tableaux with `i` descents. -/
noncomputable def descentNumberCount (D : Diagram) (i : ℕ) : ℕ :=
  Nat.card {T : SYT D // (desSet T.1).card = i}

/-- The number of standard tableaux with major index `m`. -/
noncomputable def majorCount (D : Diagram) (m : ℕ) : ℕ :=
  Nat.card {T : SYT D // ∑ i ∈ desSet T.1, i = m}

theorem descentNumberCount_eq {D : Diagram} {R : List Cell} (nd : R.Nodup) (hR : R.toFinset = D)
    (i : ℕ) : descentNumberCount D i = (distribution numberWeight R).getD i 0 := by
  rw [← card_syt_stat nd hR]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun T => by rw [sum_weight_number])

theorem majorCount_eq {D : Diagram} {R : List Cell} (nd : R.Nodup) (hR : R.toFinset = D)
    (m : ℕ) : majorCount D m = (distribution majorWeight R).getD m 0 := by
  rw [← card_syt_stat nd hR]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun T => by rw [sum_weight_major])

/-! ### `(4,2,1)/(1)` and `(4,3,1)/(2)` -/

/-- The common support of the descent sets, encoded in binary. -/
def commonSupport : List ℕ :=
  (List.range 27).filter fun m => decide (2 ≤ m ∧ m ∉ [7, 14, 15, 16, 23])

theorem first_example :
    let A := cellList [4, 2, 1] [1]
    let B := cellList [4, 3, 1] [2]
    (List.range 32).filter (fun m => (distribution maskWeight A).getD m 0 != 0) = commonSupport ∧
      (List.range 32).filter (fun m => (distribution maskWeight B).getD m 0 != 0)
        = commonSupport ∧
      (distribution maskWeight A).getD 4 0 = 1 ∧ (distribution maskWeight B).getD 4 0 = 2 ∧
      (distribution (fun _ _ => 0) A).getD 0 0 = 35 ∧
      (distribution (fun _ _ => 0) B).getD 0 0 = 40 := by
  decide +kernel

theorem card_first_example :
    Nat.card (SYT (shape [4, 2, 1] [1])) = 35 ∧ Nat.card (SYT (shape [4, 3, 1] [2])) = 40 :=
  ⟨(card_syt_eq_distribution (by decide) rfl).trans first_example.2.2.2.2.1,
    (card_syt_eq_distribution (by decide) rfl).trans first_example.2.2.2.2.2⟩

/-! ### Equal numbers of tableaux at each descent number -/

/-- `C = (9,3,3,3,2)/(2,2,1)`. -/
def cellsC : List Cell := cellList [9, 3, 3, 3, 2] [2, 2, 1]

/-- `D = (9,3,3,2,2)/(2,1,1)`. -/
def cellsD : List Cell := cellList [9, 3, 3, 2, 2] [2, 1, 1]

theorem second_example :
    distribution numberWeight cellsC
        = [0, 0, 0, 1680, 42420, 215460, 346794, 189504, 28812] ∧
      distribution numberWeight cellsD
        = [0, 0, 0, 1680, 42420, 215460, 346794, 189504, 28812] ∧
      (distribution (fun _ _ => 0) cellsC).getD 0 0 = 824670 ∧
      (distribution (fun _ _ => 0) cellsD).getD 0 0 = 824670 := by
  decide +kernel

/-- The two diagrams have `824670` standard tableaux and the same number of them at each number
of descents. -/
theorem descentNumberCount_C_D :
    Nat.card (SYT cellsC.toFinset) = 824670 ∧ Nat.card (SYT cellsD.toFinset) = 824670 ∧
      ∀ i, descentNumberCount cellsC.toFinset i = descentNumberCount cellsD.toFinset i := by
  refine ⟨(card_syt_eq_distribution (by decide) rfl).trans second_example.2.2.1,
    (card_syt_eq_distribution (by decide) rfl).trans second_example.2.2.2, fun i => ?_⟩
  rw [descentNumberCount_eq (R := cellsC) (by decide) rfl,
    descentNumberCount_eq (R := cellsD) (by decide) rfl, second_example.1, second_example.2.1]

/-- At `B(9,2,2,2) = {9, 11, 13}` the exact counts are two and three. -/
theorem third_example :
    descentCount cellsC.toFinset {9, 11, 13} = 2
      ∧ descentCount cellsD.toFinset {9, 11, 13} = 3 := by
  have c : (distribution (fun i b => if b = decide (i ∈ ({9, 11, 13} : Finset ℕ)) then 0 else 1)
        cellsC).getD 0 0 = 2 ∧
      (distribution (fun i b => if b = decide (i ∈ ({9, 11, 13} : Finset ℕ)) then 0 else 1)
        cellsD).getD 0 0 = 3 := by
    decide +kernel
  exact ⟨(descentCount_eq_distribution (by decide) rfl (by decide)).trans c.1,
    (descentCount_eq_distribution (by decide) rfl (by decide)).trans c.2⟩

/-! ### Conjugate straight shapes with equal major index distributions -/

/-- `U = (6,3,2,2,2)`. -/
def cellsU : List Cell := cellList [6, 3, 2, 2, 2] []

/-- `V = (5,5,2,1,1,1)`, the conjugate of `U`. -/
def cellsV : List Cell := cellList [5, 5, 2, 1, 1, 1] []

theorem conjugate_U_V : SkewGluing.transpose cellsU.toFinset = cellsV.toFinset := by
  decide

theorem fourth_example :
    distribution majorWeight cellsU = distribution majorWeight cellsV := by
  decide +kernel

theorem majorCount_U_V (m : ℕ) : majorCount cellsU.toFinset m = majorCount cellsV.toFinset m := by
  rw [majorCount_eq (R := cellsU) (by decide) rfl, majorCount_eq (R := cellsV) (by decide) rfl,
    fourth_example]

/-- At `B(U) = {6, 9, 11, 13}` the exact counts are one and zero. -/
theorem fifth_example :
    descentCount cellsU.toFinset {6, 9, 11, 13} = 1
      ∧ descentCount cellsV.toFinset {6, 9, 11, 13} = 0 := by
  have c : (distribution (fun i b => if b = decide (i ∈ ({6, 9, 11, 13} : Finset ℕ)) then 0 else 1)
        cellsU).getD 0 0 = 1 ∧
      (distribution (fun i b => if b = decide (i ∈ ({6, 9, 11, 13} : Finset ℕ)) then 0 else 1)
        cellsV).getD 0 0 = 0 := by
    decide +kernel
  exact ⟨(descentCount_eq_distribution (by decide) rfl (by decide)).trans c.1,
    (descentCount_eq_distribution (by decide) rfl (by decide)).trans c.2⟩

end SkewExistenceAyb.Components
