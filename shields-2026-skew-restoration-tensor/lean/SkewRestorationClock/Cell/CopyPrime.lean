/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyPrime.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.NormalProfiles
import SkewRestorationClock.Compensation.Comp2NormalLift
import SkewRestorationClock.Cell.CopyWindow
import SkewRestorationClock.Strip.Band

/-!
# The prime of a profile with occurrences and the lift of `eq:free-first`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal
head» (`eq:free-first`): "The matrices and the basis use only letters through `w < S`, so the
equality lifts to the original field."

`hlift_of_profileOcc`: for a prime `f` of a profile with occurrences (`ProfileOcc P f s`,
`∂_s f ∉ (f)`), `f = c X_s + r` (`Grid.prime_form_of_profileOcc`) and a quotient free of the letter
`h_s` that is small at `f` vanishes (`Compensation.eq_zero_of_letterFree_of_fSmall_gen`): the
hypothesis `hlift` of `freeFirstEq_of_border_family` with `S = s.toPNat'`.

`hcut_of_child_cut`, `hcut_of_heights`: the cut `compInv L g y x z = 0` (`x < g + p ≤ z`) of the
cell, the hypothesis of `CellRead.terminal_block_eq_of_cut`, from the cut of the child board at `p`,
which is `isCut_properPadded_generic` for the profile of `K` with the height `H_K(p - 1) = 1` (the
cuts of `K`, `lem:admit-test`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Grid SkewRestorationClock.Windows MvPolynomial
  SkewRestorationClock.Domino SkewRestorationClock.Words
  SkewRestorationClock.Compensation

theorem hlift_of_profileOcc {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (hf : Prime f)
    (O : ProfileOcc P f s) (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) :
    ∀ x : LambdaField, LetterFree s.toPNat' x → FSmall f x → x = 0 := by
  obtain ⟨c, r, hfe, hc, hcS, hrS⟩ := prime_form_of_profileOcc O hs hd
  intro x hx hsm
  exact eq_zero_of_letterFree_of_fSmall_gen hf hfe hc hcS hrS hx hsm

/-- **The cut of the cell from the cut of its child board.** -/
theorem hcut_of_child_cut {n s p : ℕ} {L : Matrix (Fin n) (Fin n) LambdaField} {g y : Fin n}
    (hy : (y : ℕ) = g + s) {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    (hLY : ∀ x z : Fin (s + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := z.2; omega⟩) (hc : IsCut LY p) :
    ∀ x z : Fin n, (x : ℕ) < g + p → g + p ≤ (z : ℕ) → compInv L g y x z = 0 := by
  intro x z hx hz
  by_cases hin : (g : ℕ) ≤ x ∧ (x : ℕ) ≤ g + s ∧ (g : ℕ) ≤ z ∧ (z : ℕ) ≤ g + s
  · have h1 := hc ((x : ℕ) - g) ((z : ℕ) - g) (by omega) (by omega)
    unfold Operators.ext at h1
    rw [dif_pos ⟨by omega, by omega⟩] at h1
    rw [hLY] at h1
    have ex : (⟨(g : ℕ) + ((x : ℕ) - g), by omega⟩ : Fin n) = x := Fin.ext (by simp only; omega)
    have ez : (⟨(g : ℕ) + ((z : ℕ) - g), by omega⟩ : Fin n) = z := Fin.ext (by simp only; omega)
    simpa [ex, ez] using h1
  · refine compInv_zero_of_not ?_
    rintro ⟨h1, h2⟩
    have a1 := Finset.mem_Icc.1 h1
    have a2 := Finset.mem_Icc.1 h2
    have := Fin.le_def.1 a1.1; have := Fin.le_def.1 a1.2
    have := Fin.le_def.1 a2.1; have := Fin.le_def.1 a2.2
    exact hin ⟨by omega, by omega, by omega, by omega⟩

/-- **The cut at `g + p` of a cell whose profile has the height `1` at `p - 1`.** -/
theorem hcut_of_heights {n' : ℕ} (P : Profile n') {p : ℕ} (hp1 : 1 ≤ p) (hpP : p ≤ Prof.span P)
    (hh : heightB P.cells (p - 1) = 1) {n : ℕ} {L : Matrix (Fin n) (Fin n) LambdaField}
    {g y : Fin n} (hy : (y : ℕ) = g + Prof.span P)
    (hLY : ∀ x z : Fin (Prof.span P + 1), Prof.properPaddedInverse P x z =
      compInv L g y ⟨g + x, by have := y.2; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := z.2; omega⟩) :
    ∀ x z : Fin n, (x : ℕ) < g + p → g + p ≤ (z : ℕ) → compInv L g y x z = 0 :=
  hcut_of_child_cut hy hLY (Strip.isCut_properPadded_generic P hp1 hpP hh)

end SkewRestorationClock.Cell
