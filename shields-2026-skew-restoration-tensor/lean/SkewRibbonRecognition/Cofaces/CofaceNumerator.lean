-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofaceNumerator.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofaceNumerator.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofaceNumerator.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceBordered
import SkewRibbonRecognition.Cofaces.ColumnMove
import SkewRibbonRecognition.Charts.Corner

/-!
# The numerator board of `P_a`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`): the board with rows `X ∪ {a}` and columns `Y`.

Sorting the bordered rows moves the new row `a` from the last position to its place among the
rows, which costs the sign `(-1)^{m-p}`, `p` the number of rows above `a`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing

variable {m : ℕ}

/-- The rows `ξ` with `a` inserted in sorted position `p`. -/
def sortedRows (ξ : Fin m → ℤ) (a : ℤ) (p : Fin (m + 1)) : Fin (m + 1) → ℤ :=
  borderedRows ξ a ∘ moveLast p

theorem borderedRows_apply (ξ : Fin m → ℤ) (a : ℤ) (y : Fin (m + 1)) :
    borderedRows ξ a y = if h : y.val < m then ξ ⟨y.val, h⟩ else a := by
  unfold borderedRows Fin.snoc
  rfl

theorem borderedCols_apply (ζ : Fin m → ℤ) (y : Fin (m + 1)) :
    borderedCols ζ y = if h : y.val < m then ζ ⟨y.val, h⟩ else 0 := by
  unfold borderedCols Fin.snoc
  rfl

theorem sortedRows_apply (ξ : Fin m → ℤ) (a : ℤ) (p j : Fin (m + 1)) :
    sortedRows ξ a p j = if j.val < p.val then (if h : j.val < m then ξ ⟨j.val, h⟩ else a)
      else if j = p then a else (if h : j.val - 1 < m then ξ ⟨j.val - 1, h⟩ else a) := by
  unfold sortedRows
  simp only [Function.comp_apply, borderedRows_apply, moveLast_val]
  have hj := j.isLt
  have hp := p.isLt
  by_cases h1 : j = p
  · subst h1; simp
  · by_cases h2 : j.val < p.val
    · simp [h1, h2]
    · simp [h1, h2]

/-- Sorting the bordered rows: the bordered determinant is `(-1)^{m-p}` times the determinant with
the sorted rows. -/
theorem det_bordered_sorted (ξ ζ : Fin m → ℤ) (a : ℤ) (p : Fin (m + 1)) :
    (jtF (borderedRows ξ a) (borderedCols ζ)).det =
      (-1) ^ (m - p.val) * (jtF (sortedRows ξ a p) (borderedCols ζ)).det := by
  have hM : jtF (sortedRows ξ a p) (borderedCols ζ) =
      (jtF (borderedRows ξ a) (borderedCols ζ)).submatrix (moveLast p) id := by
    ext i j; simp [jtF, jtMatrix, sortedRows]
  rw [hM, Matrix.det_permute]
  have := sign_moveLast p
  simp only [this]
  have h2 : ((-1 : FractionRing Lambda)) ^ (m - p.val) * (-1) ^ (m - p.val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [← mul_assoc]
  push_cast
  rw [h2, one_mul]

theorem sortedRows_of_lt (ξ : Fin m → ℤ) (a : ℤ) (p j : Fin (m + 1)) (hj : j.val < p.val)
    (hjm : j.val < m) : sortedRows ξ a p j = ξ ⟨j.val, hjm⟩ := by
  rw [sortedRows_apply, if_pos hj, dif_pos hjm]

theorem sortedRows_self (ξ : Fin m → ℤ) (a : ℤ) (p : Fin (m + 1)) : sortedRows ξ a p p = a := by
  rw [sortedRows_apply]; simp

theorem sortedRows_of_gt (ξ : Fin m → ℤ) (a : ℤ) (p j : Fin (m + 1)) (hj : p.val < j.val)
    (hjm : j.val - 1 < m) : sortedRows ξ a p j = ξ ⟨j.val - 1, hjm⟩ := by
  have hne : j ≠ p := fun h => by subst h; omega
  rw [sortedRows_apply, if_neg (by omega), if_neg hne, dif_pos hjm]

/-- The beta pair of the board with rows `ξ ∪ {a}` and columns `ζ ∪ {0}`. -/
def numeratorPairA (ξ ζ : Fin m → ℤ) (a : ℤ) (p : Fin (m + 1)) (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hζpos : ∀ j, 0 < ζ j) (hξpos : ∀ i, 0 < ξ i) (ha0 : 0 < a)
    (hp : ∀ i : Fin m, i.val < p.val ↔ a < ξ i) (hne : ∀ i, ξ i ≠ a)
    (hle : ∀ j, ζ j ≤ ξ j) (E1 : ∀ j : Fin m, j.val + 1 = p.val → ζ j ≤ a)
    (E2 : ∀ j : Fin m, ∀ hj : j.val + 1 < m, j.val + 1 < p.val → ζ j ≤ ξ ⟨j.val + 1, hj⟩) :
    Profile.BetaPair m where
  xi := sortedRows ξ a p
  zeta := borderedCols ζ
  xi_strictAnti := by
    intro i j hij
    have hij' := Fin.lt_def.mp hij
    have hi := i.isLt
    have hj := j.isLt
    have hpp := p.isLt
    have hlow : ∀ i' : Fin m, ¬ i'.val < p.val → ξ i' < a := fun i' h =>
      lt_of_le_of_ne (not_lt.mp (fun hh => h ((hp i').mpr hh))) (hne i')
    have hhigh : ∀ i' : Fin m, i'.val < p.val → a < ξ i' := fun i' h => (hp i').mp h
    by_cases hip : i.val < p.val
    · rw [sortedRows_of_lt ξ a p i hip (by omega)]
      by_cases hjp : j.val < p.val
      · rw [sortedRows_of_lt ξ a p j hjp (by omega)]
        exact hξ (Fin.lt_def.mpr hij')
      · by_cases hjp' : j = p
        · rw [hjp', sortedRows_self]; exact hhigh ⟨i.val, by omega⟩ hip
        · have hjne : j.val ≠ p.val := fun h => hjp' (Fin.ext h)
          have hpj : p.val < j.val := by omega
          rw [sortedRows_of_gt ξ a p j hpj (by omega)]
          exact (hlow ⟨j.val - 1, by omega⟩ (by simp only []; omega)).trans (hhigh ⟨i.val, by omega⟩ hip)
    · by_cases hi' : i = p
      · have hpj : p.val < j.val := by rw [← hi']; exact hij'
        rw [hi', sortedRows_self, sortedRows_of_gt ξ a p j hpj (by omega)]
        exact hlow ⟨j.val - 1, by omega⟩ (by simp only []; omega)
      · have hpi : p.val < i.val := by
          have : i.val ≠ p.val := fun h => hi' (Fin.ext h)
          omega
        rw [sortedRows_of_gt ξ a p i hpi (by omega), sortedRows_of_gt ξ a p j (by omega) (by omega)]
        exact hξ (Fin.lt_def.mpr (by simp only []; omega))
  zeta_strictAnti := by
    intro i j hij
    have hij' := Fin.lt_def.mp hij
    rw [borderedCols_apply, borderedCols_apply]
    have hi : i.val < m := by have := j.isLt; omega
    rw [dif_pos hi]
    by_cases hj : j.val < m
    · rw [dif_pos hj]; exact hζ (Fin.lt_def.mpr hij')
    · rw [dif_neg hj]; exact hζpos _
  zeta_last := by simp [borderedCols_apply]
  zeta_le_xi_succ := by
    intro j
    have hpp := p.isLt
    have hcs : borderedCols ζ j.castSucc = ζ j := by
      rw [borderedCols_apply, dif_pos (by simp)]; rfl
    rw [hcs]
    have hjs : (j.succ : Fin (m + 1)).val = j.val + 1 := by simp
    by_cases h1 : j.val + 1 < p.val
    · rw [sortedRows_of_lt ξ a p j.succ (by omega) (by omega)]
      exact E2 j (by omega) h1
    · by_cases h2 : j.val + 1 = p.val
      · have : j.succ = p := Fin.ext (by omega)
        rw [this, sortedRows_self]
        exact E1 j h2
      · rw [sortedRows_of_gt ξ a p j.succ (by omega) (by omega)]
        exact (hle j).trans (le_of_eq (by congr 1))
  xi_last_pos := by
    have hpp := p.isLt
    by_cases h : p = Fin.last m
    · rw [h, sortedRows_self]; exact ha0
    · have hpm : p.val < m := by
        have : p.val ≠ m := fun e => h (Fin.ext (by simpa using e))
        omega
      rw [sortedRows_of_gt ξ a p (Fin.last m) (by simpa using hpm) (by simp; omega)]
      exact hξpos _

end SkewRibbonRecognition
