/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2NormalLift
import SkewRestorationClock.Ribbon.ExtremeExpansion

/-!
# The prime of a whole is linear in its top letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`): "Take a maximum prime with monic `f`".

The block determinant of a component is `c h_ℓ + R` with `c = (-1)^n` times the corner minor and
`c`, `R` free of `h_ℓ` (`jtInc_linear`; `det_jtInc_decomp` does not state that `c` is free).  A prime
`f` with `±f` equal to such a determinant and with `h_ℓ` among its letters is therefore
`f = c h_ℓ + r` with `c ≠ 0` and `c`, `r` free of `h_ℓ` (`prime_linear_of_det`), the form consumed by
`eq_zero_of_letterFree_of_fSmall_gen` and `free_action_of_boards_gen`.  For the occurrence data of
`Windows.ProfileOcc` the hypothesis is `occ_eq` (`bd toep` of the window is the determinant of
`jtInc` of its rows and columns, with `ℓ = s`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Ribbon MvPolynomial

/-- **The block determinant is linear in the top letter with free coefficients.** -/
theorem jtInc_linear {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictMono r) (hc : StrictMono c)
    (ℓ : ℕ+) (hℓ : (ℓ : ℤ) = r (Fin.last n) - c 0) :
    ∃ c0 R : Lambda, ℓ ∉ c0.vars ∧ ℓ ∉ R.vars ∧ (jtInc r c).det = c0 * X ℓ + R := by
  obtain ⟨R, hR, hdet⟩ := det_jtInc_decomp r c hr hc ℓ hℓ
  refine ⟨(-1) ^ n * ((jtInc r c).submatrix (Fin.last n).succAbove
    (0 : Fin (n + 1)).succAbove).det, R, ?_, hR, hdet⟩
  set S : Subalgebra ℚ Lambda := supported ℚ {k : ℕ+ | k ≠ ℓ} with hS
  have hmem : ((jtInc r c).submatrix (Fin.last n).succAbove
      (0 : Fin (n + 1)).succAbove).det ∈ S :=
    det_mem_subalgebra _ _ fun a b => jtInc_entry_mem r c hr hc ℓ hℓ _ _ (by
      rintro ⟨h1, -⟩
      exact absurd h1 (Fin.succAbove_ne _ a))
  have hall : ((-1 : Lambda) ^ n * ((jtInc r c).submatrix (Fin.last n).succAbove
      (0 : Fin (n + 1)).succAbove).det) ∈ S :=
    Subalgebra.mul_mem _ (negOnePow_mem ℓ n) hmem
  rw [hS, mem_supported] at hall
  intro hv
  exact (hall (Finset.mem_coe.mpr hv)) rfl

/-- **A prime equal up to sign to a block determinant is `c h_ℓ + r`.** -/
theorem prime_linear_of_det {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictMono r) (hc : StrictMono c)
    (ℓ : ℕ+) (hℓ : (ℓ : ℤ) = r (Fin.last n) - c 0) {f : Lambda} (hfv : ℓ ∈ f.vars) (ε : ℤˣ)
    (hocc : ((ε : ℤ) : Lambda) * f = (jtInc r c).det) :
    ∃ c' r' : Lambda, f = c' * X ℓ + r' ∧ c' ≠ 0 ∧ ℓ ∉ c'.vars ∧ ℓ ∉ r'.vars := by
  obtain ⟨c0, R, hc0, hR, hdet⟩ := jtInc_linear r c hr hc ℓ hℓ
  have hε : ((ε : ℤ) : Lambda) * ((ε : ℤ) : Lambda) = 1 := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  have hf : f = ((ε : ℤ) : Lambda) * c0 * X ℓ + ((ε : ℤ) : Lambda) * R := by
    have := congrArg (fun z => ((ε : ℤ) : Lambda) * z) hocc
    rw [hdet] at this
    linear_combination this - f * hε
  have hvars : ∀ q : Lambda, ℓ ∉ q.vars → ℓ ∉ (((ε : ℤ) : Lambda) * q).vars := by
    intro q hq hv
    rcases Finset.mem_union.mp (vars_mul _ _ hv) with h | h
    · have : ((ε : ℤ) : Lambda) = C ((ε : ℤ) : ℚ) := by simp
      rw [this, vars_C] at h; exact absurd h (Finset.notMem_empty _)
    · exact hq h
  refine ⟨((ε : ℤ) : Lambda) * c0, ((ε : ℤ) : Lambda) * R, hf.trans (by ring), ?_,
    hvars _ hc0, hvars _ hR⟩
  intro h0
  have hf0 : f = ((ε : ℤ) : Lambda) * R := by rw [hf, h0]; ring
  exact hvars _ hR (hf0 ▸ hfv)

end SkewRestorationClock.Compensation
