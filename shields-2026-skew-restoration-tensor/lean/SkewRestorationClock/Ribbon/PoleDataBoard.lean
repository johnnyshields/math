/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PoleDataBoard.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardChain
import SkewRestorationClock.Ribbon.ColorSpan
import SkewRestorationClock.Ribbon.PoleValuation

/-!
# The pole data of a color that occurs on a board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:threshold`: "At positive span use the monic `χ_C` as pole coordinate"): a prime `s`
that is the color of a start of a board is a rational multiple of the determinant of a positive
block, hence a linear form in its top letter (`LinForm`), and the span of the color is fixed
(`ColorSpan`).  The expansion `ι` at the pole exists for every linear form
(`exists_expansion_hom`).

* `exists_posBlock_of_color`: a block whose determinant is an associate of a prime is positive;
* `poleData_of_start`: `ColorSpan s σ` and `LinForm b s a₀ R₀` from one start of color `s`;
* `exists_poleData`: the pole data of the lemmas of `lem:threshold`, with the expansion.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

/-- A nonzero rational multiple of a linear form is a linear form in the same letter. -/
theorem LinForm.const_mul {ℓ : ℕ+} {p a R q : Lambda} (h : LinForm ℓ p a R) {κ : ℚ} (hκ : κ ≠ 0)
    (hq : q = MvPolynomial.C κ * p) :
    LinForm ℓ q (MvPolynomial.C κ * a) (MvPolynomial.C κ * R) :=
  ⟨by rw [hq, h.eq]; ring, mul_ne_zero (by simpa using hκ) h.ne,
    by rw [vars_const_mul hκ]; exact h.fa, by rw [vars_const_mul hκ]; exact h.fR,
    fun k hk => h.lea k (by rwa [vars_const_mul hκ] at hk),
    fun k hk => h.le k (by rwa [hq, vars_const_mul hκ] at hk)⟩

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- A block whose determinant is an associate of a prime is a positive block. -/
theorem exists_posBlock_of_color
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) {c : C} (hass : Associated s (bdet e (compIdx e c))) :
    Nonempty (PosBlock e (compIdx e c)) := by
  classical
  rcases block_cases e he hweak (compIdx e c) ⟨c, rfl⟩ with ⟨c₀, hc₀, hone, hee⟩ | hP
  · exfalso
    have h1 : bdet e (compIdx e c) = 1 := block_det_unit e (compIdx e) _ c₀ hc₀ hone hee
    rw [h1] at hass
    exact hs.not_isUnit (associated_one_iff_isUnit.mp hass)
  · exact hP

/-- **Pole data from one start.** -/
theorem poleData_of_start
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) {a : ℕ} (ha : a ∈ startsColor e s) :
    ∃ (σ : ℕ) (b : ℕ+) (a₀ R₀ : Lambda), ColorSpan s σ ∧ LinForm b s a₀ R₀ := by
  classical
  obtain ⟨c, ⟨-, hass⟩, -⟩ := (mem_startsColor e s a).mp ha
  obtain ⟨P⟩ := exists_posBlock_of_color he hweak hs hass
  obtain ⟨R, hR⟩ := P.linForm he
  obtain ⟨κ, hκ, hq⟩ := assoc_const hass.symm
  exact ⟨_, P.span he, _, _, colorSpan_of_block he P hass, hR.const_mul hκ hq⟩

/-- **The pole data of a color with a start.**  With the expansion `ι` of `LambdaField` at the pole
`h_b = -R₀ / a₀`. -/
theorem exists_poleData
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) {a : ℕ} (ha : a ∈ startsColor e s) :
    ∃ (σ : ℕ) (b : ℕ+) (a₀ R₀ : Lambda), ColorSpan s σ ∧ LinForm b s a₀ R₀ ∧
      ∃ ι : LambdaField →+* LaurentSeries KK,
        ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q := by
  obtain ⟨σ, b, a₀, R₀, hCS, hlin⟩ := poleData_of_start he hweak hs ha
  obtain ⟨ι, hι⟩ := exists_expansion_hom (F := LambdaField) b (expPoint a₀ R₀)
  exact ⟨σ, b, a₀, R₀, hCS, hlin, ι, hι⟩

end SkewRestorationClock.Ribbon
