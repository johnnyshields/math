-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/WholeSign/ShiftSlide.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/WholeSign/ShiftSlide.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/WholeSign/ShiftSlide.lean (dependency closure of the cell admission)
import SkewGluing.Irreducibility
import SkewRibbonPeriod.Poles.WeakSignBasic

/-!
# Sliding a replaced row into sorted position

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, `lem:shift-sign`), the sorting step of the proof.

Replacing the label `X_r` of a decreasing list by a smaller value `w` and then sliding it past the
`m` labels it passes costs one adjacent transposition per label, so the Jacobi--Trudi determinant
of the replaced list is `(-1)^m` times that of the slid list.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Matrix

variable {k : ℕ}

/-- The list `X` with the entry at position `r` replaced by `w` and slid down `t` places: positions
`r, …, r + t - 1` take the next `t` labels of `X` and position `r + t` holds `w`. -/
def slideList (X : Fin k → ℤ) (r t : ℕ) (w : ℤ) : Fin k → ℤ := fun i =>
  if i.val < r ∨ r + t < i.val then X i
  else if i.val < r + t then (if h : i.val + 1 < k then X ⟨i.val + 1, h⟩ else w) else w

theorem slideList_zero (X : Fin k → ℤ) (r : Fin k) (w : ℤ) (i : Fin k) :
    slideList X r.val 0 w i = if i = r then w else X i := by
  unfold slideList
  by_cases h : i = r
  · subst h; simp
  · have : i.val ≠ r.val := fun h' => h (Fin.ext h')
    by_cases h1 : i.val < r.val
    · simp [h1, h]
    · have : r.val < i.val := by omega
      simp [this, h]

theorem slideList_succ (X : Fin k → ℤ) (r t : ℕ) (w : ℤ) (h : r + t + 1 < k) :
    slideList X r (t + 1) w
      = slideList X r t w ∘ Equiv.swap (⟨r + t, by omega⟩ : Fin k) ⟨r + t + 1, h⟩ := by
  funext i
  have hne : (⟨r + t, by omega⟩ : Fin k) ≠ ⟨r + t + 1, h⟩ := by simp [Fin.ext_iff]
  by_cases h1 : i = ⟨r + t, by omega⟩
  · subst h1
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    unfold slideList
    simp [h]
  · by_cases h2 : i = ⟨r + t + 1, h⟩
    · subst h2
      simp only [Function.comp_apply, Equiv.swap_apply_right]
      unfold slideList
      simp [show ¬ r + t + 1 < r by omega, show ¬ r + t + 1 < r + (t + 1) by omega]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have h1' : i.val ≠ r + t := fun e => h1 (Fin.ext e)
      have h2' : i.val ≠ r + t + 1 := fun e => h2 (Fin.ext e)
      unfold slideList
      by_cases a : i.val < r
      · rw [if_pos (Or.inl a), if_pos (Or.inl a)]
      · by_cases b : r + t + 1 < i.val
        · rw [if_pos (Or.inr (by omega)), if_pos (Or.inr (by omega))]
        · have c : i.val < r + t := by omega
          rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos c]

theorem det_jtMatrix_slide_succ (X Y : Fin k → ℤ) (r t : ℕ) (w : ℤ) (h : r + t + 1 < k) :
    (jtMatrix (slideList X r (t + 1) w) Y).det = -(jtMatrix (slideList X r t w) Y).det := by
  have hne : (⟨r + t, by omega⟩ : Fin k) ≠ ⟨r + t + 1, h⟩ := by simp [Fin.ext_iff]
  have : jtMatrix (slideList X r (t + 1) w) Y
      = (jtMatrix (slideList X r t w) Y).submatrix
          (Equiv.swap (⟨r + t, by omega⟩ : Fin k) ⟨r + t + 1, h⟩) id := by
    rw [slideList_succ X r t w h]
    ext i j
    simp [jtMatrix]
  rw [this, Matrix.det_permute, Equiv.Perm.sign_swap hne]
  simp

theorem det_jtMatrix_slide (X Y : Fin k → ℤ) (r m : ℕ) (w : ℤ) (h : r + m < k) :
    (jtMatrix (slideList X r m w) Y).det = (-1) ^ m * (jtMatrix (slideList X r 0 w) Y).det := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [det_jtMatrix_slide_succ X Y r m w h, ih (by omega), pow_succ]
    ring

/-- Pair count: the number of pairs `(i, j)` with `Y_j < Z_i`. -/
def pairCount (Z Y : Fin k → ℤ) : ℕ := ∑ i, (Finset.univ.filter fun j => Y j < Z i).card

theorem pairCount_comp (Z Y : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) :
    pairCount (Z ∘ σ) Y = pairCount Z Y := by
  unfold pairCount
  exact Equiv.sum_comp σ (fun i => (Finset.univ.filter fun j => Y j < Z i).card)

theorem pairCount_slide (X Y : Fin k → ℤ) (r m : ℕ) (w : ℤ) (h : r + m < k) :
    pairCount (slideList X r m w) Y = pairCount (slideList X r 0 w) Y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [slideList_succ X r m w (by omega), pairCount_comp, ih (by omega)]

end SkewRibbonPeriod
