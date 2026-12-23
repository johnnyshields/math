-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ColumnMove.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ColumnMove.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ColumnMove.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceAlgebra

/-!
# Moving a replaced column to its sorted position

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`): after the column of a given index is replaced by
the zero column, moving it to the last position gives the sign `(-1)^{m'-k}` and the Jacobi-Trudi
determinant of the lists with that entry deleted and `0` appended.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing

variable {m : ℕ}

/-- The list `ζ'` with entry `k` deleted and `0` appended. -/
def dropAppendZero (ζ' : Fin (m + 1) → ℤ) (k : Fin (m + 1)) : Fin (m + 1) → ℤ :=
  fun j => if hj : j.val < m then ζ' (k.succAbove ⟨j.val, hj⟩) else 0

/-- The permutation moving index `k` to the end and shifting the later indices down. -/
def moveLast (k : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  Fin.revPerm * Fin.cycleRange (Fin.rev k) * Fin.revPerm

theorem sign_moveLast (k : Fin (m + 1)) :
    (Equiv.Perm.sign (moveLast k) : ℤ) = (-1) ^ (m - k.val) := by
  have hr : (Fin.revPerm : Equiv.Perm (Fin (m + 1))) * Fin.revPerm = 1 := by
    ext j; simp
  have h1 : Equiv.Perm.sign (moveLast k) = Equiv.Perm.sign (Fin.cycleRange (Fin.rev k)) := by
    unfold moveLast
    rw [map_mul, map_mul, mul_comm (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1)))),
      mul_assoc, ← map_mul, hr, map_one, mul_one]
  rw [h1, Fin.sign_cycleRange]
  simp [Fin.val_rev]

theorem moveLast_val (k x : Fin (m + 1)) :
    (moveLast k x).val = if x = k then m else if x.val < k.val then x.val else x.val - 1 := by
  simp only [moveLast, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.cycleRange_apply, Fin.val_rev]
  have hk := k.isLt
  have hx := x.isLt
  have hrk : (k.rev).val = m - k.val := by simp [Fin.val_rev]
  have hrx : (x.rev).val = m - x.val := by simp [Fin.val_rev]
  have hlt : x.rev < k.rev ↔ k.val < x.val := by rw [Fin.lt_def, hrk, hrx]; omega
  have heq : x.rev = k.rev ↔ x = k := by rw [Fin.ext_iff, Fin.ext_iff, hrk, hrx]; omega
  by_cases h1 : x = k
  · subst h1; simp
  · by_cases h2 : x.val < k.val
    · have h3 : ¬ x.rev < k.rev := by rw [hlt]; omega
      have h4 : ¬ x.rev = k.rev := fun h => h1 (heq.mp h)
      simp [h1, h2, h3, h4]; omega
    · have h3 : x.rev < k.rev := by rw [hlt]; have : x.val ≠ k.val := fun h => h1 (Fin.ext h); omega
      have hv : (x.rev + 1).val = x.rev.val + 1 := by
        have hl : x.rev < Fin.last m := by
          rw [Fin.lt_def, Fin.val_last]; have := Fin.lt_def.mp h3; omega
        exact Fin.val_add_one_of_lt hl
      simp [h1, h2, h3, hv]; omega

theorem dropAppendZero_moveLast (ζ' : Fin (m + 1) → ℤ) (k x : Fin (m + 1)) :
    dropAppendZero ζ' k (moveLast k x) = if x = k then 0 else ζ' x := by
  have hv := moveLast_val k x
  unfold dropAppendZero
  by_cases hxk : x = k
  · subst hxk; simp at hv; simp [hv]
  · simp only [hxk, ite_false] at hv ⊢
    have hxk' : x.val ≠ k.val := fun h => hxk (Fin.ext h)
    have hlt : (moveLast k x).val < m := by
      have := x.isLt; split_ifs at hv <;> omega
    simp only [hlt, ↓reduceDIte]
    congr 1
    refine Fin.ext ?_
    rw [Fin.succAbove]
    split_ifs at hv with h2
    · simp only [Fin.lt_def, Fin.val_castSucc] at *
      simp [hv, h2]
    · simp only [Fin.lt_def, Fin.val_castSucc] at *
      have hn : ¬ (x.val - 1 < k.val) := by omega
      simp [hv, hn]
      omega

/-- Replacing column `k` by the zero column and moving it last. -/
theorem det_updateCol_zeroCol (ξ' ζ' : Fin (m + 1) → ℤ) (k : Fin (m + 1)) :
    ((jtF ξ' ζ').updateCol k (zeroCol ξ')).det =
      (-1) ^ (m - k.val) * (jtF ξ' (dropAppendZero ζ' k)).det := by
  have hM : ((jtF ξ' (dropAppendZero ζ' k)).submatrix id (moveLast k)) =
      (jtF ξ' ζ').updateCol k (zeroCol ξ') := by
    ext i x
    simp only [submatrix_apply, id_eq, updateCol_apply, jtF, jtMatrix, map_apply, of_apply,
      dropAppendZero_moveLast]
    by_cases hxk : x = k
    · subst hxk; simp [zeroCol]
    · simp [hxk]
  rw [← hM, Matrix.det_permute']
  have := sign_moveLast k
  simp only [this]
  push_cast
  rfl

end SkewRibbonRecognition
