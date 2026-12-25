/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Refine
import SkewExistenceAyb.Forces.TerminalHead

/-!
# `L ⊂ U` from the internal comparisons (`prop:closing-column`)

`terminal_contained_of_refine`: a difference satisfying `RefineData` which gives the internal
entries `[C]_{G+i,G+j} - [C]_{ij}` of the terminal head `G = N - c` yields `L ⊂ U`.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.LastColumn
  SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces

variable {A : Diagram} {N b d c e : ℕ} [NeZero b] {Q : ℕ → ZMod b → HField}

/-- **`L ⊂ U`** for the terminal head `G = N - c`, conditional on `RefineData` and on the
identification `entries` of its difference. -/
theorem terminal_contained_of_refine (hA : IsConnectedSkew A) (hN : span A = N) (cut : IsCut A c)
    (cut' : IsCut (rotate A) c) (h : c < N) {Δ : ℤ → ℤ → HField}
    (data : RefineData d c e Δ Q)
    (entries : ∀ i j : ℕ, 0 < i → i ≤ j → j < c →
      Δ i j = kernelEntry hA hN (N - c + i) (N - c + j) - kernelEntry hA hN i j) :
    Contains (gapS A (N - c) c) (gapP A (N - c) c) (gapS A 0 c) (gapP A 0 c) := by
  refine terminal_contained hA hN cut cut' h fun i j ij i0 jn => ?_
  have i0' : 0 < i.val := Nat.pos_of_ne_zero fun q => i0 (Fin.ext q)
  have ij' : i.val ≤ j.val := ij
  have jc : j.val < c := by
    have := j.isLt
    have : j.val ≠ c := fun q => jn (Fin.ext q)
    omega
  have v := data.internal_vanish (i := i.val) (j := j.val) (Or.inl (by omega))
  rw [entries i j i0' ij' jc] at v
  exact sub_eq_zero.1 v

end SkewExistenceAyb.ClosingInternal
