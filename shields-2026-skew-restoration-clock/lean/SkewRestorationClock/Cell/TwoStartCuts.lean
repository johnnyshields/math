/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TwoStartPair
import SkewRestorationClock.Cell.B20RotFlags

/-!
# The cuts of the proper boards of the two-starts pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, `lem:two-starts`): "The cuts after `w` and before `p` in the cell".

For the pair `tsA`, `tsB` (`p = 3`, `w = 1`, span `22`), the proper padded inverse has the cuts at
`2 = w + 1`, `3 = p`, `8`, `15`, `20` (the ends of the components `[3, 7]`, `[15, 19]`: the fields
`cutL`, `cutR` of `Domino.CompData`), and its turn has the cuts at `23 - d` for these `d`
(`tsA_cuts`, `tsB_cuts`).  These are the cut fields of `CompData` for both cells in both reads; the
entry `L[g, y] ≠ 0` and the gauge fields `fw`, `fw'` are not proved here.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Cell

theorem ts_cut {n : ℕ} (P : Profile n) (hsp : Prof.span P = 22) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : d ≤ 22) (h : hAt (profRows P, profCols P) d = 0) :
    IsCut (Prof.properPaddedInverse P) d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine isCut_properPadded_generic P hd1 (by omega) ?_
  have := hAt_eq_heightB P (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (k := k) (by omega)
  show heightB P.cells k = 1
  omega

theorem tsA_hAt : ∀ d ∈ ({2, 3, 8, 15, 20} : Finset ℕ),
    hAt (profRows tsA, profCols tsA) d = 0 := by
  rw [tsA_rows, tsA_cols]; decide +kernel

theorem tsB_hAt : ∀ d ∈ ({2, 3, 8, 15, 20} : Finset ℕ),
    hAt (profRows tsB, profCols tsB) d = 0 := by
  rw [tsB_rows, tsB_cols]; decide +kernel

/-- The cuts of the proper board at `2, 3, 8, 15, 20` and of its turn at the same places
(`23 - d`: `21, 20, 15, 8, 3`). -/
def TsCuts {n : ℕ} (P : Profile n) : Prop :=
  (∀ d ∈ ({2, 3, 8, 15, 20} : Finset ℕ), IsCut (Prof.properPaddedInverse P) d) ∧
  (∀ d ∈ ({3, 8, 15, 20, 21} : Finset ℕ), IsCut (antiT (Prof.properPaddedInverse P)) d)

theorem ts_cuts {n : ℕ} (P : Profile n) (hsp : Prof.span P = 22)
    (h : ∀ d ∈ ({2, 3, 8, 15, 20} : Finset ℕ), hAt (profRows P, profCols P) d = 0) :
    TsCuts P := by
  have c : ∀ d ∈ ({2, 3, 8, 15, 20} : Finset ℕ), IsCut (Prof.properPaddedInverse P) d :=
    fun d hd => ts_cut P hsp d (by simp at hd; omega) (by simp at hd; omega) (h d hd)
  refine ⟨c, fun d hd => ?_⟩
  have key : ∀ e ∈ ({2, 3, 8, 15, 20} : Finset ℕ), 23 - e = d →
      IsCut (antiT (Prof.properPaddedInverse P)) d := by
    intro e he hed
    have he' : e ≤ 22 := by simp at he; omega
    refine isCut_antiT_of (Prof.properPaddedInverse P) (d := d) ?_
    rw [show Prof.span P + 1 - d = e by omega]
    exact c e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact key 20 (by simp) rfl
  · exact key 15 (by simp) rfl
  · exact key 8 (by simp) rfl
  · exact key 3 (by simp) rfl
  · exact key 2 (by simp) rfl

theorem tsA_cuts : TsCuts tsA := ts_cuts tsA tsA_span tsA_hAt
theorem tsB_cuts : TsCuts tsB := ts_cuts tsB tsB_span tsB_hAt

end SkewRestorationClock.Strip
