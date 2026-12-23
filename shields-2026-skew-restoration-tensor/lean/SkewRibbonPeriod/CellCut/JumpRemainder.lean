-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/JumpRemainder.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/JumpRemainder.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/JumpRemainder.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.StripDifference
import SkewRibbonPeriod.CellCut.CutTelescope

/-!
# The whole remainder from the two strip jumps

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the telescoping step of the subsection "Two actual
strips and the connected predecessor".

If the boundary replacement sums `𝒞_e = ∑_{y_j = e} 𝒞_j` and `ℛ_e = ∑_{x_i = L + e} ℛ_i` satisfy
`𝒞_e - ℛ_e = P` at `e = f`, `-P` at `e = g` and `0` at every other `0 ≤ e ≤ R`, then
`V_L det = (g - f) P`, and `V_L Q_C = m Q_0` with `m = g - f ≠ 0` forces `Q_0 = ± P`.

The jump hypothesis is the output of the vertex-saturation and unit-transport analysis.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

/-- With only the two jumps, the weighted derivation of the determinant is `(g - f) P`. -/
theorem weightDer_boardDet_of_jumps {s : ℕ} {L R f g : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ)
    (hY : ∀ j, 0 ≤ Y j) (hX : ∀ i, X i - L ≤ R) (hfg : f < g) (hgR : g ≤ R) (P : CompleteRing)
    (hjump : ∀ e : ℕ, e ≤ R →
      ∑ j ∈ Finset.univ.filter (fun j => Y j = e), colRep L X Y j -
        ∑ i ∈ Finset.univ.filter (fun i => X i = L + e), rowRep L X Y i =
          (if e = f then P else 0) - (if e = g then P else 0)) :
    weightDer L (boardDet X Y) = (g - f) • P := by
  rw [weightDer_boardDet_eq_sum_physCut hL X Y hY hX]
  have hconv : ∑ t ∈ Icc (1 : ℤ) R, physCut L X Y t =
      ∑ t ∈ Icc 1 R, physCut L X Y (t : ℤ) := by
    refine Finset.sum_nbij' (fun t : ℤ => t.toNat) (fun t : ℕ => (t : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t ht; simp only [Finset.mem_Icc] at ht; omega
    · intro t ht; simp
    · intro t ht; simp only [Finset.mem_Icc] at ht
      congr 1; omega
  rw [hconv]
  apply sum_cuts_eq (fun t : ℕ => physCut L X Y (t : ℤ)) P hfg hgR
  · simp only [Nat.cast_zero]
    unfold physCut
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    have := hY j
    rw [if_neg (by omega)]
  · intro e he
    have := physCut_succ_sub L X Y (e : ℤ)
    push_cast
    rw [this]
    exact hjump e he

/-- **Whole remainder**: with the two jumps, `V_L Q_C = m Q_0` and `m = g - f` give
`Q_0 = (-1)^(s-1) P`. -/
theorem remainder_of_jumps {s : ℕ} {L R f g : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ)
    (hY : ∀ j, 0 ≤ Y j) (hX : ∀ i, X i - L ≤ R) (hfg : f < g) (hgR : g ≤ R) (P Q₀ : CompleteRing)
    (hjump : ∀ e : ℕ, e ≤ R →
      ∑ j ∈ Finset.univ.filter (fun j => Y j = e), colRep L X Y j -
        ∑ i ∈ Finset.univ.filter (fun i => X i = L + e), rowRep L X Y i =
          (if e = f then P else 0) - (if e = g then P else 0))
    (hV : weightDer L (boardQ X Y) = ((g - f : ℕ) : ℚ) • Q₀) :
    Q₀ = (-1) ^ (s - 1) * P := by
  have h1 := weightDer_boardDet_of_jumps hL X Y hY hX hfg hgR P hjump
  have h2 : weightDer L (boardQ X Y) = (-1) ^ (s - 1) * weightDer L (boardDet X Y) := by
    unfold boardQ
    rw [Derivation.leibniz]
    have : weightDer L ((-1 : CompleteRing) ^ (s - 1)) = 0 := by
      have : ((-1 : CompleteRing) ^ (s - 1)) = (((-1 : ℤ) ^ (s - 1) : ℤ) : CompleteRing) := by
        push_cast; rfl
      rw [this, Derivation.map_intCast]
    rw [this]; simp
  rw [h2, h1, nsmul_eq_mul] at hV
  have hm : (((g - f : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast (by omega : g - f ≠ 0)
  have h3 : ((g - f : ℕ) : ℚ) • Q₀ = ((g - f : ℕ) : ℚ) • ((-1) ^ (s - 1) * P) := by
    rw [← hV]
    rw [Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul, mul_left_comm]
  exact smul_right_injective _ hm h3

end SkewRibbonPeriod
