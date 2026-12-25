/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CyclePlacement
import SkewExistenceAyb.Slab.RowFromLists

/-!
# List predicates that read a terminal position

`CycleData` and `ReadsPeriod` ask the arms to equal the lists at positions where the column of
`X` is zero.  On the board of a coequal pair this forces the corresponding list values to vanish.
These are not contradictions, but they are not among the paper's hypotheses.
-/

namespace SkewExistenceAyb.Closeout

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing

variable {F G : Diagram} {l e b c : ℕ}

/-- The arm of a word board at column zero vanishes. -/
private theorem arm_terminal (h : Coequal F G l)
    (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0) (u i : ℕ)
    (top : i + e = l + u) : (h.board e hreach).arm u i = 0 := by
  change armF (SkewExistenceAyb.ent h.xM) l e u i = 0
  unfold armF
  rw [ite_eq_left (by omega), show l + u - e - i = 0 by omega]
  unfold SkewExistenceAyb.ent
  split_ifs
  · exact h.xM_zero_col _
  · rfl

/-- **`CycleData` on a word board forces `F u 0 = 0` for every grade `u < h`** (at the input
`l - (h - u)`, which `arm_close` includes; `ListDomain.arm_close` excludes it). -/
theorem cycleData_forces {M : ℕ} {hbM : b ∣ M} {Q : ℕ → ZMod b → HField} {h' : ℕ}
    (h : Coequal F G l) (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0)
    (C : CycleData hbM (h.board e hreach) Q h' c) : ∀ u < h', Q u 0 = 0 := by
  intro u uh
  have he : e = h' := C.reach
  have hb := C.h_le
  have key := C.arm_close u (by omega) (h' - u) (by omega) (by omega)
  have room := C.room
  have el : (h.board e hreach).l = l := rfl
  rw [el] at key room
  rw [arm_terminal h hreach u (l - (h' - u)) (by omega)] at key
  have e0 : ((h' - u : ℕ) : ZMod b) - (h' : ZMod b) + (u : ZMod b) = 0 := by
    rw [Nat.cast_sub uh.le]
    ring
  rw [e0] at key
  exact neg_eq_zero.1 key.symm

/-- **`ReadsPeriod` on a word board forces a zero at the terminal residue**, the
exceptional class included: `Q u (l - e) = 0` for every grade `u ≤ e`. -/
theorem readsPeriod_forces {Q : ℕ → ZMod b → HField} (h : Coequal F G l)
    (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0)
    (R : ReadsPeriod (h.board e hreach) b Q) (el : e ≤ l) :
    ∀ u < b, u ≤ e → Q u ((l : ZMod b) - (e : ZMod b)) = 0 := by
  intro u ub ue
  have key := R u ub (l - e + u) (show l - e + u ≤ l by omega)
    (show u ≤ l - e + u + e by omega) (show l - e + u + e ≤ l + u by omega)
  rw [arm_terminal h hreach u (l - e + u) (by omega)] at key
  rw [key]
  congr 1
  rw [Nat.cast_add, Nat.cast_sub el]
  ring

end SkewExistenceAyb.Closeout
