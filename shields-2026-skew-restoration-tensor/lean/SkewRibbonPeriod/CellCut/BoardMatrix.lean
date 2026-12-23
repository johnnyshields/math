-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/BoardMatrix.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/BoardMatrix.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/BoardMatrix.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Operators
import SkewRibbonPeriod.CellCut.DetDerivation
import SkewGluing.SchurFunction

/-!
# The Jacobi--Trudi board determinant and its marked-entry sums

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`): the full determinant `Q_C`, `eq:physical-cut-sum`, and
the unweighted marked sum for `δ_L Q_C`.

A board is a pair of beta lists `X, Y : Fin s → ℤ`.  Its raw determinant is
`det (h_{x_i - y_j})` with `h_0 = 1`, `h_j = 0` for `j < 0`, and `Q = (-1)^{s-1}` times it.  For
a connected diagram with profile `P` this is `(-1)^{s-1} · schur P`.  The weighted derivation
`V_L` applied to the determinant is the sum over marked entries of `(x_i - y_j - L)` times the
entry with index lowered by `L` times its cofactor; since `(x_i - y_j - L)` counts the integers `t`
with `y_j < t ≤ x_i - L`, it equals `∑_t N_t`.  The Hall derivation `δ_L` carries no count.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

/-- The Jacobi--Trudi matrix of a board. -/
noncomputable def boardMat {s : ℕ} (X Y : Fin s → ℤ) : Matrix (Fin s) (Fin s) CompleteRing :=
  Matrix.of fun i j => complete (X i - Y j)

/-- The raw board determinant. -/
noncomputable def boardDet {s : ℕ} (X Y : Fin s → ℤ) : CompleteRing := (boardMat X Y).det

/-- The signed numerator `Q = (-1)^(s-1) det`. -/
noncomputable def boardQ {s : ℕ} (X Y : Fin s → ℤ) : CompleteRing :=
  (-1) ^ (s - 1) * boardDet X Y

/-- The cofactor of the marked entry `(i, j)` of a board. -/
noncomputable def boardCof {s : ℕ} (X Y : Fin s → ℤ) (i j : Fin s) : CompleteRing :=
  cof (boardMat X Y) i j

/-- The physical cut `N_t` (raw, without the board phase): marked entries with
`y_j < t ≤ x_i - L`, each carrying the entry lowered by `L`. -/
noncomputable def physCut {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (t : ℤ) : CompleteRing :=
  ∑ i, ∑ j, (if Y j < t ∧ t ≤ X i - L then complete (X i - Y j - L) * boardCof X Y i j else 0)

/-- The Hall derivation of the board determinant: the unweighted marked-entry sum. -/
theorem hallDer_boardDet {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) :
    hallDer L (boardDet X Y) =
      ∑ i, ∑ j, complete (X i - Y j - L) * boardCof X Y i j := by
  unfold boardDet
  rw [derivation_det]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp only [boardMat, Matrix.of_apply, hallDer_complete hL]
  rfl

/-- The weighted derivation of the board determinant: marked entries carrying the weight
`x_i - y_j - L`. -/
theorem weightDer_boardDet {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) :
    weightDer L (boardDet X Y) =
      ∑ i, ∑ j, (((X i - Y j - L : ℤ) : ℚ)) • (complete (X i - Y j - L) * boardCof X Y i j) := by
  unfold boardDet
  rw [derivation_det]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp only [boardMat, Matrix.of_apply, weightDer_complete hL, smul_mul_assoc]
  rfl

/-- The number of marked cuts at an entry is its weight. -/
theorem weight_eq_sum_cut {L R : ℕ} (x y : ℤ) (hy : 0 ≤ y) (hx : x - L ≤ R) (e : CompleteRing) :
    (((x - y - L : ℤ) : ℚ)) • (complete (x - y - L) * e) =
      ∑ t ∈ Icc (1 : ℤ) R, (if y < t ∧ t ≤ x - L then complete (x - y - L) * e else 0) := by
  rw [← Finset.sum_filter, Finset.sum_const]
  by_cases h : y ≤ x - L
  · have hf : (Icc (1 : ℤ) R).filter (fun t => y < t ∧ t ≤ x - L) = Ioc y (x - L) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hf, Int.card_Ioc, ← Nat.cast_smul_eq_nsmul ℚ]
    congr 2
    have : (x - L - y).toNat = x - L - y := Int.toNat_of_nonneg (by omega)
    push_cast [this]
    ring_nf
  · have : complete (x - y - L) = 0 := complete_of_neg (by omega)
    have hf : (Icc (1 : ℤ) R).filter (fun t => y < t ∧ t ≤ x - L) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hf, this]
    simp

/-- **Physical cut sum** (`eq:physical-cut-sum`): when the beta lists lie in `[0, R + L]`
(`y_j ≥ 0`, `x_i - L ≤ R`), the weighted derivation of the determinant is the sum of the physical
cuts `N_t`, `1 ≤ t ≤ R`. -/
theorem weightDer_boardDet_eq_sum_physCut {s : ℕ} {L R : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ)
    (hY : ∀ j, 0 ≤ Y j) (hX : ∀ i, X i - L ≤ R) :
    weightDer L (boardDet X Y) = ∑ t ∈ Icc (1 : ℤ) R, physCut L X Y t := by
  rw [weightDer_boardDet hL]
  unfold physCut
  have hsw : ∀ f : ℤ → Fin s → Fin s → CompleteRing,
      ∑ t ∈ Icc (1 : ℤ) R, ∑ i, ∑ j, f t i j = ∑ i, ∑ j, ∑ t ∈ Icc (1 : ℤ) R, f t i j := by
    intro f
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
  rw [hsw]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  exact weight_eq_sum_cut _ _ (hY j) (hX i) _

/-- The Jacobi--Trudi entries of the substrate and of this tree agree. -/
theorem hh_eq_complete (j : ℤ) : SkewGluing.hh j = complete j := by
  rcases lt_trichotomy j 0 with h | h | h
  · rw [SkewGluing.hh_of_neg h, complete_of_neg h]
  · subst h; rw [SkewGluing.hh_zero, complete_zero]
  · lift j to ℕ+ using (by exact_mod_cast h) with k
    rw [SkewGluing.hh_pnat, complete_nat]

/-- The board determinant of a connected diagram's profile is its skew Schur function. -/
theorem boardDet_profile {n : ℕ} (P : SkewGluing.Profile n) :
    boardDet P.xi P.zeta = P.schur := by
  unfold boardDet boardMat SkewGluing.Profile.schur
  simp only [hh_eq_complete]

/-- `Q_C` of a connected diagram: `(-1)^(rows - 1)` times its Schur function. -/
theorem boardQ_profile {n : ℕ} (P : SkewGluing.Profile n) :
    boardQ P.xi P.zeta = (-1) ^ n * P.schur := by
  unfold boardQ
  rw [boardDet_profile]
  rfl

end SkewRibbonPeriod
