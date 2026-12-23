/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CompHeights.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinInv
import SkewRestorationClock.Strip.WordsNoOcc
import SkewRestorationClock.Strip.WordsGrid

/-!
# The heights of the cell profile of a positive component

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

For a positive component `[a, b]` of the proper flags of a profile `PF`, the closed-word height of
the profile `compProfile` of the component at `j < b - a` is that of `PF` at `a + j`, minus one
(`heightB_compProfile`): the proper flags of the component are those of `PF` in the window, with the
column at `a` removed.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Strip

theorem mem_compSet_iff (S : Finset ℕ) (a b x : ℕ) :
    x ∈ compSet S a b ↔ a + x ∈ S ∧ a + x ≤ b := by
  unfold compSet
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, h1, h2⟩, rfl⟩
    exact ⟨by rwa [show a + (y - a) = y by omega], by omega⟩
  · rintro ⟨h, h2⟩
    exact ⟨a + x, ⟨h, by omega, h2⟩, by omega⟩

/-- **The heights of the profile of a positive component.** -/
theorem heightB_compProfile {n : ℕ} (PF : Profile n) {a b : ℕ}
    (h : IsPosComp (profRows PF, profCols PF) a b) (hb : b < Prof.span PF) {j : ℕ}
    (hj : j < b - a) :
    heightB (compProfile h).cells j = heightB PF.cells (a + j) - 1 := by
  have hsp := span_compProfile h
  have hR : ∀ x, x < b - a → (x ∈ profRows (compProfile h) ↔ a + x ∈ profRows PF) := by
    intro x hx
    have h1 := properRow_iff h ⟨x, by omega⟩
    rw [mem_profRows_iff, mem_compSet_iff] at *
    constructor
    · rintro ⟨j, hj'⟩
      have := (h1.1 ⟨j, Fin.ext hj'⟩).1
      exact this.1
    · intro hh
      obtain ⟨j, hj'⟩ := h1.2 ⟨⟨hh, by omega⟩, by simp only; omega⟩
      exact ⟨j, by rw [hj']⟩
  have hC : ∀ x, x < b - a → (x ∈ profCols (compProfile h) ↔ x ≠ 0 ∧ a + x ∈ profCols PF) := by
    intro x hx
    have h1 := properCol_iff h ⟨x, by omega⟩
    rw [mem_profCols_iff, mem_compSet_iff] at *
    constructor
    · rintro ⟨j, hj'⟩
      have := h1.1 ⟨j, Fin.ext hj'⟩
      exact ⟨this.2, this.1.1⟩
    · rintro ⟨h3, hh⟩
      obtain ⟨j, hj'⟩ := h1.2 ⟨⟨hh, by omega⟩, h3⟩
      exact ⟨j, by rw [hj']⟩
  have h0C : 0 ∉ profCols (compProfile h) := fun hh => by
    have := cols_pos _ hh; omega
  have hPa := posComp_a h
  have hstepa : step (profRows PF, profCols PF) a = 1 := by
    simp [step, hPa.1, hPa.2]
  have key : ∀ t, t < b - a → hAt (profRows (compProfile h), profCols (compProfile h)) (t + 1) =
      hAt (profRows PF, profCols PF) (a + t + 1) - 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      have e1 := hAt_succ (profRows (compProfile h), profCols (compProfile h)) 0
      have e2 := hAt_succ (profRows PF, profCols PF) a
      have e3 : hAt (profRows (compProfile h), profCols (compProfile h)) 0 = 0 := by simp [hAt]
      show hAt _ (0 + 1) = hAt _ (a + 0 + 1) - 1
      rw [Nat.add_zero, e1, e2, e3, h.2.1, hstepa]
      simp [step, h0C, profRows_zero_notMem]
    | succ t ih =>
      intro ht
      have e1 := hAt_succ (profRows (compProfile h), profCols (compProfile h)) (t + 1)
      have e2 := hAt_succ (profRows PF, profCols PF) (a + t + 1)
      have e3 := ih (by omega)
      show hAt _ (t + 1 + 1) = hAt _ (a + (t + 1) + 1) - 1
      rw [show a + (t + 1) + 1 = a + t + 1 + 1 by omega]
      have hs : step (profRows (compProfile h), profCols (compProfile h)) (t + 1) =
          step (profRows PF, profCols PF) (a + t + 1) := by
        unfold step
        have e1 := hR (t + 1) ht
        have e2 := hC (t + 1) ht
        simp only [show a + (t + 1) = a + t + 1 by omega] at e1 e2
        simp only [e1, e2, show t + 1 ≠ 0 by omega, ne_eq, not_false_eq_true, true_and]
      rw [e1, e2, e3, hs]; ring
  have h1 := hAt_eq_heightB (compProfile h) h0C (profRows_zero_notMem _) (k := j) (by omega)
  have h2 := hAt_eq_heightB PF (fun hh => by have := cols_pos _ hh; omega)
    (profRows_zero_notMem _) (k := a + j) (by omega)
  have := key j hj
  omega

end SkewRestorationClock.Cell
