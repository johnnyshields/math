/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinSupp.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Windows.BordersWinNumer
import SkewRestorationClock.Windows.BordersWinInv
import SkewRestorationClock.Operators.ChiDet
import SkewRestorationClock.Operators.CoframeBridge

/-!
# The parent end inputs and the support of `V`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`, `lem:windows`): "Their supports give the actual directed windows by the coframe
coordinates."

* `winInv_eq_proper_profile`: for a profile `P`, `winInv` of the whole proper board
  `(profRows P, profCols P)` placed at `0` is `Prof.properPaddedInverse P`.
* `coeff_valueV_eq_zero_iff_properRow`: for `0 < i < span P` the coefficient of `V_B = H U_B` at `i`
  vanishes exactly at the selected rows of the proper square.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon Finset PowerSeries

section Parent

variable {n : ℕ} (P : Profile n)

theorem mem_profRows_iff (x : ℕ) :
    x ∈ profRows P ↔ ∃ j : Fin n, ((Prof.properRow P j : Fin _) : ℕ) = x := by
  simp only [profRows, Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr fun j => Iff.rfl

theorem mem_profCols_iff (x : ℕ) :
    x ∈ profCols P ↔ ∃ j : Fin n, ((Prof.properCol P j : Fin _) : ℕ) = x := by
  simp only [profCols, Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr fun j => Iff.rfl

/-- **The padded inverse of the whole proper board of a profile.** -/
theorem winInv_eq_proper_profile :
    winInv (Prof.span P) 0 (profRows P) (profCols P) = Prof.properPaddedInverse P := by
  have hWb : ∀ x ∈ profRows P, 0 ≤ x ∧ x ≤ 0 + Prof.span P := fun x hx => by
    have := rows_lt_span P hx; omega
  have hWb' : ∀ x ∈ profCols P, 0 ≤ x ∧ x ≤ 0 + Prof.span P := fun x hx => by
    have := cols_lt_span P hx; omega
  have hc : (profCols P).card = (profRows P).card := by
    rw [profCols_card, profRows_card]
  have hu : Function.Injective (selU (Prof.span P) 0 (profRows P)) := by
    rw [selU_eq]; exact selGen_injective _ rfl hWb
  have hv : Function.Injective (selV (Prof.span P) 0 (profRows P) (profCols P)) := by
    rw [selV_eq]; exact selGen_injective _ hc hWb'
  have hI : Finset.univ.image (selU (Prof.span P) 0 (profRows P)) =
      Finset.univ.image (Prof.properRow P) := by
    ext k
    rw [selU_eq, mem_image_selGen _ rfl hWb, zero_add, mem_profRows_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun j => by rw [Fin.ext_iff]
  have hC : Finset.univ.image (selV (Prof.span P) 0 (profRows P) (profCols P)) =
      Finset.univ.image (Prof.properCol P) := by
    ext k
    rw [selV_eq, mem_image_selGen _ hc hWb', zero_add, mem_profCols_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun j => by rw [Fin.ext_iff]
  have hP : IsPaddedInverse (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P)
      (Finset.univ.image (selV (Prof.span P) 0 (profRows P) (profCols P)))
      (Finset.univ.image (selU (Prof.span P) 0 (profRows P))) := by
    rw [hI, hC]; exact Prof.isPaddedInverse_properPaddedInverse P
  have hdet := (exists_isPaddedInverse_iff (mulMat (Prof.span P) jtSeries)
    (selectEquiv (selU (Prof.span P) 0 (profRows P)) (selV (Prof.span P) 0 (profRows P)
      (profCols P)) hu hv)).1 ⟨_, hP⟩
  unfold winInv
  rw [dite_cond_eq_true (eq_true ⟨hu, hv⟩)]
  exact Operators.padded_unique (isPaddedInverse_paddedInv _ _ hdet) hP

/-- **Support of `V_B`**: for `0 < i < m`, the coefficient of `V_B = H U_B` at `i` vanishes exactly
at the selected rows. -/
theorem coeff_valueV_eq_zero_iff_properRow {i : ℕ} (h0 : 0 < i) (hM : i < Prof.span P) :
    coeff i (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = 0 ↔
      ∃ j : Fin n, ((Prof.properRow P j : Fin _) : ℕ) = i := by
  rw [Prof.coeff_valueV_eq_numeratorOf P hM]
  by_cases hr : ∃ j : Fin n, ((Prof.properRow P j : Fin _) : ℕ) = i
  · refine iff_of_true ?_ hr
    obtain ⟨j, hj⟩ := hr
    rw [← Prof.coeff_valueV_eq_numeratorOf P hM, ← hj]
    exact Prof.valueV_proper P j
  · refine iff_of_false ?_ hr
    refine numeratorOf_letters_ne_zero (Prof.toBeta P) (Prof.toBeta_connected P) h0
      (by rw [Prof.span_toBeta]; exact hM) ?_
    rwa [Prof.mem_rowSet_toBeta]

end Parent

end SkewRestorationClock.Windows
