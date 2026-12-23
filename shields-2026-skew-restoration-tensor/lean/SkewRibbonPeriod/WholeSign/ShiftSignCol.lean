-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/WholeSign/ShiftSignCol.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/WholeSign/ShiftSignCol.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/WholeSign/ShiftSignCol.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.WholeSign.ShiftSignRow

/-!
# The column replacement is a signed weak determinant

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, `lem:shift-sign`, the column clause of `eq:shift-sign`).

Transposition and reversal of the index order exchange the roles of `X` and `Y`:
`(X, Y) ↦ (-Y ∘ rev, -X ∘ rev)` carries the Jacobi--Trudi matrix to its transpose, the exponent `η`
to itself, and a column replacement `Y_c ↦ v` to a row replacement `-Y_c ↦ -v`.  The column clause
is therefore the row clause of the dual lists.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Matrix MvPolynomial

variable {k : ℕ}

/-- The dual row list `-Y ∘ rev`. -/
def dualX (Y : Fin k → ℤ) : Fin k → ℤ := fun i => -Y (Fin.rev i)

/-- The dual column list `-X ∘ rev`. -/
def dualY (X : Fin k → ℤ) : Fin k → ℤ := fun j => -X (Fin.rev j)

theorem jtMatrix_dual (X Y : Fin k → ℤ) :
    jtMatrix (dualX Y) (dualY X) = ((jtMatrix X Y)ᵀ).submatrix Fin.rev Fin.rev := by
  refine Matrix.ext fun i j => ?_
  simp only [jtMatrix, dualX, dualY, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  congr 1
  ring

theorem etaSum_dual (X Y : Fin k → ℤ) : etaSum (dualX Y) (dualY X) = etaSum X Y := by
  unfold etaSum
  have h1 : ∀ i j : Fin k, (if j ≤ i ∧ dualY X j < dualX Y i then 1 else 0)
      = (if Fin.rev i ≤ Fin.rev j ∧ Y (Fin.rev i) < X (Fin.rev j) then (1 : ℕ) else 0) := by
    intro i j
    refine if_congr ?_ rfl rfl
    simp only [dualY, dualX, neg_lt_neg_iff, Fin.rev_le_rev]
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (Fin.revPerm) (fun j => ∑ i, _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Fin.revPerm) (fun i => _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]

theorem det_updateCol_dual (X Y : Fin k → ℤ) (c : Fin k) (v : ℤ) :
    (Matrix.updateCol (jtMatrix X Y) c (fun r => hh (X r - v))).det
      = (Matrix.updateRow (jtMatrix (dualX Y) (dualY X)) (Fin.rev c)
          (fun c' => hh (-v - dualY X c'))).det := by
  have : Matrix.updateRow (jtMatrix (dualX Y) (dualY X)) (Fin.rev c)
        (fun c' => hh (-v - dualY X c'))
      = ((Matrix.updateCol (jtMatrix X Y) c (fun r => hh (X r - v)))ᵀ).submatrix Fin.rev Fin.rev := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.updateRow_apply, jtMatrix_dual]
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.updateCol_apply]
    by_cases h : i = Fin.rev c
    · have : Fin.rev i = c := by rw [h, Fin.rev_rev]
      simp [h, this, dualY]
      congr 1; ring
    · have : Fin.rev i ≠ c := fun e => h (by rw [← e, Fin.rev_rev])
      simp [h, this]
  rw [this]
  exact ((Matrix.det_submatrix_equiv_self Fin.revPerm _).trans (Matrix.det_transpose _)).symm

/-- The data of a column replacement `Y_c ↦ v` of a feasible pair of lists. -/
structure ColShift (X Y : Fin k → ℤ) (c : Fin k) (v : ℤ) : Prop where
  anti_X : StrictAnti X
  anti_Y : StrictAnti Y
  feasible : ∀ i, Y i ≤ X i
  above : Y c < v
  fresh : ∀ j, Y j ≠ v
  height : ∀ t : ℤ, Y c < t → t ≤ v →
    (Finset.univ.filter fun i => X i < t).card + 1 ≤ (Finset.univ.filter fun j => Y j < t).card

theorem ColShift.dual {X Y : Fin k → ℤ} {c : Fin k} {v : ℤ} (h : ColShift X Y c v) :
    RowShift (dualX Y) (dualY X) (Fin.rev c) (-v) where
  anti_X := by
    intro i j hij
    simp only [dualX, neg_lt_neg_iff]
    exact h.anti_Y (Fin.rev_lt_rev.mpr hij) |>.trans_le le_rfl |> fun x => by
      simpa using x
  anti_Y := by
    intro i j hij
    simp only [dualY, neg_lt_neg_iff]
    exact h.anti_X (Fin.rev_lt_rev.mpr hij)
  feasible := fun i => by simp only [dualX, dualY, neg_le_neg_iff]; exact h.feasible _
  below := by simp only [dualX, Fin.rev_rev, neg_neg, neg_lt_neg_iff]; exact h.above
  fresh := fun i => by
    simp only [dualX]
    intro e
    exact h.fresh (Fin.rev i) (by linarith)
  height := fun u hu1 hu2 => by
    have hc : dualX Y (Fin.rev c) = -Y c := by simp [dualX]
    have := h.height (-u) (by rw [hc] at hu2; linarith) (by linarith)
    have e1 : (Finset.univ.filter fun j => u < dualY X j).card
        = (Finset.univ.filter fun i => X i < -u).card := by
      refine Finset.card_bij (fun j _ => Fin.rev j) (fun j hj => ?_) (fun a _ b _ e => ?_)
        (fun b hb => ⟨Fin.rev b, ?_, Fin.rev_rev b⟩)
      · have := (Finset.mem_filter.mp hj).2
        simp only [dualY] at this
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      · exact Fin.rev_injective e
      · have := (Finset.mem_filter.mp hb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [dualY, Fin.rev_rev]
        linarith
    have e2 : (Finset.univ.filter fun i => u < dualX Y i).card
        = (Finset.univ.filter fun j => Y j < -u).card := by
      refine Finset.card_bij (fun j _ => Fin.rev j) (fun j hj => ?_) (fun a _ b _ e => ?_)
        (fun b hb => ⟨Fin.rev b, ?_, Fin.rev_rev b⟩)
      · have := (Finset.mem_filter.mp hj).2
        simp only [dualX] at this
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      · exact Fin.rev_injective e
      · have := (Finset.mem_filter.mp hb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [dualX, Fin.rev_rev]
        linarith
    omega

theorem card_filter_rev (P : Fin k → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i => P (Fin.rev i)).card = (Finset.univ.filter P).card := by
  simp only [Finset.card_filter]
  exact Equiv.sum_comp Fin.revPerm (fun i => if P i then 1 else 0)

/-- `lem:shift-sign`, column clause: for any finite family of column replacements one
specialization of the generators to negative reals makes every replaced determinant nonzero with
the sign `(-1)^{η(X,Y) + #(Y ∩ (y, v)) + #(X ∩ (y, v])}` where `y = Y_c` and `v = y + q`. -/
theorem colShift_sign_simultaneous {ι : Type*} [Finite ι] (n : ι → ℕ) (X Y : (a : ι) → Fin (n a) → ℤ)
    (c : (a : ι) → Fin (n a)) (v : ι → ℤ) (h : ∀ a, ColShift (X a) (Y a) (c a) (v a)) :
    ∃ g : ℕ+ → ℝ, (∀ j, g j < 0) ∧ ∀ a,
      aeval g (Matrix.updateCol (jtMatrix (X a) (Y a)) (c a) (fun r => hh (X a r - v a))).det ≠ 0 ∧
      0 < (-1 : ℝ) ^ (etaSum (X a) (Y a)
          + (Finset.univ.filter fun j => Y a (c a) < Y a j ∧ Y a j < v a).card
          + (Finset.univ.filter fun i => Y a (c a) < X a i ∧ X a i ≤ v a).card) *
        aeval g (Matrix.updateCol (jtMatrix (X a) (Y a)) (c a) (fun r => hh (X a r - v a))).det := by
  obtain ⟨g, hg, hs⟩ := rowShift_sign_simultaneous n (fun a => dualX (Y a)) (fun a => dualY (X a))
    (fun a => Fin.rev (c a)) (fun a => -v a) (fun a => (h a).dual)
  refine ⟨g, hg, fun a => ?_⟩
  obtain ⟨h1, h2⟩ := hs a
  rw [← det_updateCol_dual] at h1 h2
  rw [etaSum_dual] at h2
  have c1 : (Finset.univ.filter fun i => -v a < dualX (Y a) i ∧ dualX (Y a) i
      < dualX (Y a) (Fin.rev (c a))).card
      = (Finset.univ.filter fun j => Y a (c a) < Y a j ∧ Y a j < v a).card := by
    rw [← card_filter_rev (fun j => Y a (c a) < Y a j ∧ Y a j < v a)]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dualX, Fin.rev_rev]
    constructor <;> rintro ⟨x1, x2⟩ <;> constructor <;> linarith
  have c2 : (Finset.univ.filter fun j => -v a ≤ dualY (X a) j ∧ dualY (X a) j
      < dualX (Y a) (Fin.rev (c a))).card
      = (Finset.univ.filter fun i => Y a (c a) < X a i ∧ X a i ≤ v a).card := by
    rw [← card_filter_rev (fun i => Y a (c a) < X a i ∧ X a i ≤ v a)]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dualY, dualX, Fin.rev_rev]
    constructor <;> rintro ⟨x1, x2⟩ <;> constructor <;> linarith
  rw [c1, c2] at h2
  exact ⟨h1, h2⟩

end SkewRibbonPeriod
