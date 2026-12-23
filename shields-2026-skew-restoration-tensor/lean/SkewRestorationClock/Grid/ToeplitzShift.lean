/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LocalInverse.lean (shift)
import SkewRestorationClock.Windows.BordersProf

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Windows

/-- **The sorted Toeplitz minor is invariant under a common shift of rows and columns.** -/
theorem bd_toep_shift (S T : Finset ℕ) (hcard : S.card = T.card) (k : ℕ) :
    bd toep (S.image fun x => x + k) (T.image fun x => x + k) = bd toep S T := by
  classical
  set n := S.card with hn
  set rW := S.orderEmbOfFin (rfl : S.card = n) with hrW
  set cW := T.orderEmbOfFin hcard.symm with hcW
  have hSm : ∀ y, y ∈ S ↔ ∃ i, rW i = y := fun y => by
    constructor
    · intro hy
      have : y ∈ Set.range rW := by rw [hrW, Finset.range_orderEmbOfFin]; exact hy
      exact this
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem S rfl i
  have hTm : ∀ y, y ∈ T ↔ ∃ i, cW i = y := fun y => by
    constructor
    · intro hy
      have : y ∈ Set.range cW := by rw [hcW, Finset.range_orderEmbOfFin]; exact hy
      exact this
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem T hcard.symm i
  have e1 : (S.image fun x => x + k) = Finset.univ.image fun i => rW i + k := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hSm]
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨rW i, ⟨i, rfl⟩, rfl⟩
  have e2 : (T.image fun x => x + k) = Finset.univ.image fun i => cW i + k := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hTm]
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨cW i, ⟨i, rfl⟩, rfl⟩
  have e3 : S = Finset.univ.image rW := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, hSm]
  have e4 : T = Finset.univ.image cW := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, hTm]
  have hrm : StrictMono fun i => rW i + k := fun a b h => by
    have := rW.strictMono h
    show rW a + k < rW b + k
    omega
  have hcm : StrictMono fun i => cW i + k := fun a b h => by
    have := cW.strictMono h
    show cW a + k < cW b + k
    omega
  have e5 : bd toep S T = bd toep (Finset.univ.image rW) (Finset.univ.image cW) := by
    rw [← e3, ← e4]
  rw [e1, e2, bd_of_enum toep _ _ hrm hcm, e5, bd_of_enum toep rW cW rW.strictMono cW.strictMono]
  congr 1
  ext i j
  simp only [Matrix.of_apply, toep]
  congr 1
  push_cast
  ring

end SkewRestorationClock.Grid
