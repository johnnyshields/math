/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2WindowGen.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2B20Starts
import SkewRestorationClock.Compensation.Comp2DiffGen

/-!
# The first-row and start inputs of the initial inclusions at the window `[3, 5]`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`).

* `ofWindow_row_zero`: a head of window length `3` whose corner `L[3, 5]` vanishes has first row
  `(L_{00}, L_{01}, 0)`, which is `hrP`, `hrM`, `hrS`, `hrT` of the unique-end inclusion.
* `StartHyps P`: the columns and rows of the proper selection of `P` in the windows `[3, 5]` and
  `[0, 2]` are `{3, 4}`, `{3, 5}` and `{1}`, `{2}`.
* `start_eq_gen`: under `StartHyps P` the start indicators of the heads at the windows `3` and `0`
  of the transported board agree at every irreducible color (`hst`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows Matrix PowerSeries

theorem fin3_two_of_gt {y : Fin (2 + 1)} (hy : 1 < (y : ℕ)) : y = Fin.last 2 :=
  Fin.ext (by have := y.2; simp only [Fin.val_last]; omega)

/-- **The first row of a head with vanishing corner**: the entry at `y > 1` is the corner. -/
theorem ofWindow_row_zero {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hw : 3 + (2 + 1) ≤ m + 1)
    (hc1 : IsCut L 3) (hc2 : IsCut L (3 + (2 + 1)))
    (hcor : Operators.blk L 3 3 (2 + 1) 0 (Fin.last 2) = 0) :
    ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hw hc1 hc2).L 0 y = 0 := by
  intro y hy
  rw [fin3_two_of_gt hy]
  exact hcor

theorem ofWindow_C_mem {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (j : Fin (w + 1)) :
    j ∈ (HeadBoard.ofWindow he hweak hL hw hc1 hc2).C ↔ winEmb a w hw j ∈ C := by
  simp [HeadBoard.ofWindow]

theorem ofWindow_I_mem {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (j : Fin (w + 1)) :
    j ∈ (HeadBoard.ofWindow he hweak hL hw hc1 hc2).I ↔ winEmb a w hw j ∈ I := by
  simp [HeadBoard.ofWindow]

/-- The selected columns and rows of `P` in the windows `[3, 5]` and `[0, 2]`. -/
structure StartHyps {n : ℕ} (P : Profile n) : Prop where
  c3 : ∀ j : ℕ, j < 3 → (3 + j ∈ profCols P ↔ j = 0 ∨ j = 1)
  r3 : ∀ j : ℕ, j < 3 → (3 + j ∈ profRows P ↔ j = 0 ∨ j = 2)
  c0 : ∀ j : ℕ, j < 3 → (0 + j ∈ profCols P ↔ j = 1)
  r0 : ∀ j : ℕ, j < 3 → (0 + j ∈ profRows P ↔ j = 2)

/-- **The start indicators of the windows `3` and `0` agree** at every irreducible color. -/
theorem start_eq_gen {n : ℕ} {P : Profile n} (SH : StartHyps P) {m' : ℕ}
    (hm' : Prof.span P = m')
    {CH IH : Finset (Fin (m' + 1))}
    (hH : IsPaddedInverse (mulMat m' jtSeries) (castBoard P hm') CH IH) {e : CH ≃ IH}
    (he : ∀ c d : CH, ((c : Fin (m' + 1)) : ℕ) < (d : Fin (m' + 1)) →
      ((e c : Fin (m' + 1)) : ℕ) < ((e d : Fin (m' + 1)) : ℕ))
    (hweak : ∀ c : CH, ((c : Fin (m' + 1)) : ℕ) ≤ ((e c : Fin (m' + 1)) : ℕ))
    (hws : 3 + (2 + 1) ≤ m' + 1) (hw0 : 0 + (2 + 1) ≤ m' + 1)
    (c3 : IsCut (castBoard P hm') 3) (c6 : IsCut (castBoard P hm') (3 + (2 + 1)))
    (c0 : IsCut (castBoard P hm') 0) (c0' : IsCut (castBoard P hm') (0 + (2 + 1)))
    {s : Lambda} (hs : Irreducible s) (l : ℕ) :
    (HeadBoard.ofWindow he hweak hH hws c3 c6).start s l =
      (HeadBoard.ofWindow he hweak hH hw0 c0 c0').start s l := by
  subst hm'
  have hH' : IsPaddedInverse (mulMat (Prof.span P) jtSeries)
      (Prof.properPaddedInverse P) CH IH := hH
  obtain ⟨hCH, hIH⟩ := padded_sel_unique hH' (Prof.isPaddedInverse_properPaddedInverse P)
  subst hCH hIH
  have k3 := start_window_three (HeadBoard.ofWindow he hweak hH hws c3 c6) (fun j => by
    rw [ofWindow_C_mem, memC_prof]
    exact SH.c3 j j.2) (fun j => by
    rw [ofWindow_I_mem, memR_prof]
    exact SH.r3 j j.2) hs l
  have k0 := start_window_zero (HeadBoard.ofWindow he hweak hH hw0 c0 c0') (fun j => by
    rw [ofWindow_C_mem, memC_prof]
    exact SH.c0 j j.2) (fun j => by
    rw [ofWindow_I_mem, memR_prof]
    exact SH.r0 j j.2) hs l
  rcases headBoard_start_cases (HeadBoard.ofWindow he hweak hH hws c3 c6) s l with h3 | h3 <;>
    rcases headBoard_start_cases (HeadBoard.ofWindow he hweak hH hw0 c0 c0') s l with h0 | h0
  · rw [h3, h0]
  · exact absurd (k3.2 (k0.1 h0)) (by omega)
  · exact absurd (k0.2 (k3.1 h3)) (by omega)
  · rw [h3, h0]

end SkewRestorationClock.Cell
