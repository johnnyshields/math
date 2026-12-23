/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardOrder.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardExt
import SkewRestorationClock.Ribbon.BoardExtreme

/-!
# Row and column positions on the bordered board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`).

On `Option C` (the column `0` as `none`) put the column position `cv` (`cv none = 0`,
`cv (some c) = c`) and the row position `rv` (`rv none = 0`, `rv (some c) = e c`).  The bordered
matrix has the entries `h_{rv r - cv c}` (`extMat_apply`), the blocks are ordered strictly by both
positions (`cv_lt_of_blk`, `rv_lt_of_blk`), and `cv ≤ rv`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

section Order

variable {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I)

/-- The column position. -/
def cv : Option C → ℕ
  | none => 0
  | some c => ((c : Fin (m + 1)) : ℕ)

/-- The row position. -/
def rv : Option C → ℕ
  | none => 0
  | some c => ((e c : Fin (m + 1)) : ℕ)

/-- The bordered forcing column. -/
noncomputable def gcol : C → Lambda := fun r => hh (((e r : Fin (m + 1)) : ℕ) : ℤ)

theorem extMat_apply (h0 : 0 ∉ C) (r c : Option C) :
    extMat (matΛ e) (gcol e) r c = hh ((rv e r : ℤ) - (cv c : ℤ)) := by
  cases r with
  | none =>
    cases c with
    | none => simp [extMat, rv, cv, hh_zero]
    | some c =>
      have : ((c : Fin (m + 1)) : ℕ) ≠ 0 := fun h => h0 (by
        have : (c : Fin (m + 1)) = 0 := Fin.ext h
        rw [← this]; exact c.2)
      simp only [extMat, rv, cv]
      rw [hh_of_neg (by omega)]
  | some r =>
    cases c with
    | none => simp [extMat, gcol, rv, cv]
    | some c => simp [extMat, matΛ_apply, rv, cv]

variable {e}

theorem cv_pos (h0 : 0 ∉ C) (c : C) : 0 < ((c : Fin (m + 1)) : ℕ) := by
  by_contra h
  have h' : ((c : Fin (m + 1)) : ℕ) = 0 := Nat.eq_zero_of_not_pos h
  exact h0 (by
    have : (c : Fin (m + 1)) = 0 := Fin.ext (by simpa using h')
    rw [← this]; exact c.2)

theorem cv_le_rv (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (r : Option C) : cv r ≤ rv e r := by
  cases r with
  | none => simp [cv, rv]
  | some c => exact hweak c

theorem compIdx_lt_imp {c d : C} (h : compIdx e c < compIdx e d) :
    ((c : Fin (m + 1)) : ℕ) < ((d : Fin (m + 1)) : ℕ) := by
  by_contra hn
  have := compIdx_mono (e := e) (not_lt.mp hn)
  omega

theorem cv_lt_of_blk (h0 : 0 ∉ C) {r s : Option C}
    (h : extBlk (compIdx e) r < extBlk (compIdx e) s) : cv r < cv s := by
  cases r with
  | none =>
    cases s with
    | none => simp [extBlk] at h
    | some d => simpa [cv] using cv_pos h0 d
  | some c =>
    cases s with
    | none => simp [extBlk] at h
    | some d => exact compIdx_lt_imp (by simpa [extBlk] using h)

theorem rv_lt_of_blk (h0 : 0 ∉ C)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {r s : Option C}
    (h : extBlk (compIdx e) r < extBlk (compIdx e) s) : rv e r < rv e s := by
  cases r with
  | none =>
    cases s with
    | none => simp [extBlk] at h
    | some d =>
      have := cv_pos h0 d
      have := hweak d
      simp only [rv]; omega
  | some c =>
    cases s with
    | none => simp [extBlk] at h
    | some d => exact he _ _ (compIdx_lt_imp (by simpa [extBlk] using h))

end Order

end SkewRestorationClock.Ribbon
