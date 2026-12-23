/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Selected raws as independent coordinates (`a12terminal:spectrum`)

The ring of raws is `MvPolynomial ℕ+ ℚ`.  Fix `q > w` and a field `K` of scalars standing for the
field of all other raws.  The map `terminalRawMap` sends the selected raw `h_{q+j}` to the
coordinate `X j` of `MvPolynomial (Fin (w + 1)) K` and every other raw `h_n` to the scalar
`κ n`.  A raw polynomial that avoids the selected raws maps to a constant.
-/

namespace SkewRestorationBash

open MvPolynomial

variable {ι K : Type*} [Field K] [Algebra ℚ K]

/-- The value of a raw variable: the selected ones become coordinates, the others scalars. -/
noncomputable def terminalRawValue [DecidableEq ι] (s : ι → ℕ+) (κ : ℕ+ → K) (n : ℕ+) :
    MvPolynomial ι K := by
  classical
  exact if h : ∃ j, s j = n then X h.choose else C (κ n)

/-- The ring map from the ring of raws to the polynomial ring in the selected raws. -/
noncomputable def terminalRawMap [DecidableEq ι] (s : ι → ℕ+) (κ : ℕ+ → K) :
    MvPolynomial ℕ+ ℚ →+* MvPolynomial ι K :=
  eval₂Hom (algebraMap ℚ (MvPolynomial ι K)) (terminalRawValue s κ)

theorem terminalRawMap_selected [DecidableEq ι] (s : ι → ℕ+) (hs : Function.Injective s)
    (κ : ℕ+ → K) (j : ι) : terminalRawMap s κ (X (s j)) = X j := by
  classical
  have h : ∃ j', s j' = s j := ⟨j, rfl⟩
  have hj : h.choose = j := hs h.choose_spec
  simp only [terminalRawMap, eval₂Hom_X', terminalRawValue, dif_pos h, hj]

theorem terminalRawMap_other [DecidableEq ι] (s : ι → ℕ+) (κ : ℕ+ → K) (n : ℕ+)
    (hn : ∀ j, s j ≠ n) : terminalRawMap s κ (X n) = C (κ n) := by
  classical
  have h : ¬ ∃ j, s j = n := fun ⟨j, hj⟩ => hn j hj
  simp only [terminalRawMap, eval₂Hom_X', terminalRawValue, dif_neg h]

omit [Algebra ℚ K] in
theorem terminalRawValue_other [DecidableEq ι] (s : ι → ℕ+) (κ : ℕ+ → K) (n : ℕ+)
    (hn : ∀ j, s j ≠ n) : terminalRawValue s κ n = C (κ n) := by
  classical
  have h : ¬ ∃ j, s j = n := fun ⟨j, hj⟩ => hn j hj
  simp only [terminalRawValue, dif_neg h]

/-- A raw polynomial avoiding every selected raw maps to a scalar. -/
theorem terminalRawMap_scalar [DecidableEq ι] (s : ι → ℕ+) (κ : ℕ+ → K) (p : MvPolynomial ℕ+ ℚ)
    (hp : ∀ n ∈ p.vars, ∀ j, s j ≠ n) :
    ∃ k : K, terminalRawMap s κ p = C k := by
  refine ⟨eval₂ (algebraMap ℚ K) κ p, ?_⟩
  have h1 : terminalRawMap s κ p = eval₂ (algebraMap ℚ (MvPolynomial ι K))
      (fun n => C (κ n)) p := by
    change eval₂ (algebraMap ℚ (MvPolynomial ι K)) (terminalRawValue s κ) p = _
    apply eval₂_congr
    intro n c hn hc
    have hmem : n ∈ p.vars := by
      rw [mem_vars]
      exact ⟨c, mem_support_iff.mpr hc, hn⟩
    exact terminalRawValue_other s κ n (hp n hmem)
  rw [h1, eval₂_comp_left (C : K →+* MvPolynomial ι K)]
  congr 1

end SkewRestorationBash
