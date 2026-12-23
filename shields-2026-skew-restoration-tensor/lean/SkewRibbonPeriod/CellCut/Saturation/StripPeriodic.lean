-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/StripPeriodic.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/StripPeriodic.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/StripPeriodic.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.JumpRemainder

/-!
# The strip jumps vanish where the bead sets are `L`-periodic

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the passage from `eq:strip-indicators` to the jump
identity in the subsection "Two actual strips and the connected predecessor".

The jump `J_e = ∑_{y_j = e} 𝒞_j - ∑_{x_i = L + e} ℛ_i` at `e` has an inner term (a column label
moved from `e` to `e + L`) and an outer term (a row label moved from `L + e` to `e`).  The inner
term vanishes when `e + L` is already a column label, the outer term when `e` is already a row
label, because the replaced array then carries a repeated column or row.  Hence `J_e = 0`
whenever `e ∈ Y → e + L ∈ Y` and `e + L ∈ X → e ∈ X`.

The jumps sum to zero over `0 ≤ e ≤ R` (`lem:shifted-gradient`), so if they vanish off two
points `f < g` the jump at `g` is minus the jump at `f`.  This reduces the jump hypothesis of
`remainder_of_jumps` to the two bead-set implications at every `e ≠ f, g`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset Function

/-- The strip jump at `e`: column replacements at `y = e` minus row replacements at `x = L + e`. -/
noncomputable def stripJump {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (e : ℕ) : CompleteRing :=
  ∑ j ∈ Finset.univ.filter (fun j => Y j = e), colRep L X Y j -
    ∑ i ∈ Finset.univ.filter (fun i => X i = L + e), rowRep L X Y i

/-- A column replacement onto an existing column label is zero. -/
theorem colRep_eq_zero_of_mem {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (j j' : Fin s)
    (h : Y j' = Y j + L) : colRep L X Y j = 0 := by
  have hne : j' ≠ j := by
    rintro rfl; omega
  unfold colRep boardDet
  refine Matrix.det_zero_of_column_eq hne ?_
  intro i
  simp [boardMat, Function.update_of_ne hne, h]

/-- A row replacement onto an existing row label is zero. -/
theorem rowRep_eq_zero_of_mem {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (i i' : Fin s)
    (h : X i' = X i - L) : rowRep L X Y i = 0 := by
  have hne : i' ≠ i := by
    rintro rfl; omega
  unfold rowRep boardDet
  refine Matrix.det_zero_of_row_eq hne ?_
  funext k
  simp [boardMat, Function.update_of_ne hne, h]

/-- The strip jump vanishes when no inner and no outer strip is present at `e`. -/
theorem stripJump_eq_zero {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (e : ℕ)
    (hY : ∀ j, Y j = e → ∃ j', Y j' = e + L) (hX : ∀ i, X i = L + e → ∃ i', X i' = e) :
    stripJump L X Y e = 0 := by
  unfold stripJump
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  · intro i hi
    obtain ⟨i', hi'⟩ := hX i (Finset.mem_filter.mp hi).2
    exact rowRep_eq_zero_of_mem hL X Y i i' (by have := (Finset.mem_filter.mp hi).2; omega)
  · intro j hj
    obtain ⟨j', hj'⟩ := hY j (Finset.mem_filter.mp hj).2
    exact colRep_eq_zero_of_mem hL X Y j j' (by have := (Finset.mem_filter.mp hj).2; omega)

theorem sum_range_filter_eq {s R : ℕ} (a : Fin s → ℤ) (F : Fin s → CompleteRing)
    (hz : ∀ j, ¬ (0 ≤ a j ∧ a j ≤ R) → F j = 0) :
    ∑ e ∈ Finset.range (R + 1), ∑ j ∈ Finset.univ.filter (fun j => a j = e), F j = ∑ j, F j := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  by_cases h : 0 ≤ a j ∧ a j ≤ R
  · rw [Finset.sum_eq_single (a j).toNat]
    · rw [if_pos (by omega)]
    · intro b _ hb
      rw [if_neg]
      intro hab; apply hb; omega
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  · rw [hz j h]; simp

/-- A column replacement beyond the last row label is zero. -/
theorem colRep_eq_zero_of_gt {s : ℕ} {L R : ℕ} (X Y : Fin s → ℤ) (hX : ∀ i, X i - L ≤ R) (j : Fin s)
    (h : (R : ℤ) < Y j) : colRep L X Y j = 0 := by
  unfold colRep boardDet
  by_cases hs : s = 0
  · subst hs; exact absurd j.2 (by omega)
  refine Matrix.det_eq_zero_of_column_eq_zero j ?_
  intro i
  simp only [boardMat, Matrix.of_apply, Function.update_self]
  apply complete_of_neg
  have := hX i
  omega

/-- A row replacement below zero is zero. -/
theorem rowRep_eq_zero_of_neg {s : ℕ} {L : ℕ} (X Y : Fin s → ℤ) (hY : ∀ j, 0 ≤ Y j) (i : Fin s)
    (h : X i - L < 0) : rowRep L X Y i = 0 := by
  unfold rowRep boardDet
  refine Matrix.det_eq_zero_of_row_eq_zero i ?_
  intro j
  simp only [boardMat, Matrix.of_apply, Function.update_self]
  apply complete_of_neg
  have := hY j
  omega

/-- The strip jumps sum to zero over `0 ≤ e ≤ R`. -/
theorem sum_stripJump_eq_zero {s : ℕ} {L R : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ)
    (hY : ∀ j, 0 ≤ Y j) (hX : ∀ i, X i - L ≤ R) :
    ∑ e ∈ Finset.range (R + 1), stripJump L X Y e = 0 := by
  unfold stripJump
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  have hc := sum_range_filter_eq (R := R) Y (fun j => colRep L X Y j)
    (fun j h => colRep_eq_zero_of_gt X Y hX j (by have := hY j; omega))
  have hr := sum_range_filter_eq (R := R) (fun i => X i - L) (fun i => rowRep L X Y i)
    (fun i h => rowRep_eq_zero_of_neg X Y hY i (by have := hX i; omega))
  have hr' : ∀ e : ℕ, Finset.univ.filter (fun i => X i = L + e) =
      Finset.univ.filter (fun i => X i - L = e) := by
    intro e; apply Finset.filter_congr; intro i _; omega
  simp only [hr']
  rw [hc, hr]
  exact (sum_rowRep_eq_sum_colRep hL X Y).symm

/-- If the strip jumps vanish off `f < g ≤ R`, the jump at `g` is minus the jump at `f`, which is
the hypothesis of `remainder_of_jumps` with `P = J_f`. -/
theorem stripJump_pattern {s : ℕ} {L R f g : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ)
    (hY : ∀ j, 0 ≤ Y j) (hX : ∀ i, X i - L ≤ R) (hfg : f < g) (hgR : g ≤ R)
    (hper : ∀ e, e ≤ R → e ≠ f → e ≠ g → stripJump L X Y e = 0) :
    ∀ e : ℕ, e ≤ R → stripJump L X Y e =
      (if e = f then stripJump L X Y f else 0) - (if e = g then stripJump L X Y f else 0) := by
  have hsum := sum_stripJump_eq_zero hL X Y hY hX
  have hg : stripJump L X Y g = - stripJump L X Y f := by
    have hsub : ({f, g} : Finset ℕ) ⊆ Finset.range (R + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub (fun x hx hn => hper x (by rw [Finset.mem_range] at hx; omega)
      (by intro h; exact hn (by simp [h])) (by intro h; exact hn (by simp [h])))] at hsum
    rw [Finset.sum_pair (by omega)] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  intro e he
  by_cases hef : e = f
  · subst hef; simp [show e ≠ g by omega]
  · by_cases heg : e = g
    · subst heg; simp [hef, hg]
    · simp [hef, heg, hper e he hef heg]

/-- **Whole remainder from periodicity.**  If at every `e ≠ f, g` in `[0, R]` the column labels are
`L`-forward closed and the row labels `L`-backward closed, and `V_L Q_C = (g - f) Q_0`, then
`Q_0` is the signed jump at `f`. -/
theorem remainder_of_periodic {s : ℕ} {L R f g : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ)
    (hY : ∀ j, 0 ≤ Y j) (hX : ∀ i, X i - L ≤ R) (hfg : f < g) (hgR : g ≤ R) (Q₀ : CompleteRing)
    (hYp : ∀ e : ℕ, e ≤ R → e ≠ f → e ≠ g → ∀ j, Y j = e → ∃ j', Y j' = e + L)
    (hXp : ∀ e : ℕ, e ≤ R → e ≠ f → e ≠ g → ∀ i, X i = L + e → ∃ i', X i' = e)
    (hV : weightDer L (boardQ X Y) = ((g - f : ℕ) : ℚ) • Q₀) :
    Q₀ = (-1) ^ (s - 1) * stripJump L X Y f :=
  remainder_of_jumps hL X Y hY hX hfg hgR (stripJump L X Y f) Q₀
    (stripJump_pattern hL X Y hY hX hfg hgR fun e he h1 h2 =>
      stripJump_eq_zero hL X Y e (hYp e he h1 h2) (hXp e he h1 h2)) hV

end SkewRibbonPeriod
