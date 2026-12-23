/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The residue map of the faithful-residue theorem

The overline is the reduction modulo the selected prime `g` into its fraction field: a ring
homomorphism `bar : R →+* F` into a field with kernel the multiples of `g`.  Complete condensation
writes the cleared response of a head `B` in the context `K = U ⋆ Y ⋆ W` as a common prefactor
times `0`, `s̄_Q` or `\overline{s_{Q⋆B}/s_B}` for absence, a genuine unit and a positive head.  The
prefactor is nonzero when `s̄_P ≠ 0` and `g ∤ u κ_W κ_Y`.  Absence and a genuine unit are separated
by the prefactor and `s̄_Q`.
-/

namespace SkewRestorationBash

namespace Faithful

variable {R F : Type*} [CommRing R] [Field F]

/-- The residue map modulo `g`: a ring homomorphism into a field whose kernel is the multiples of
`g`. -/
structure Residue (g : R) where
  bar : R →+* F
  ker : ∀ x, bar x = 0 ↔ g ∣ x

/-- The prefactor of the cleared response is nonzero under the paper's hypotheses
`g ∤ u κ_W κ_Y` and `s̄_P ≠ 0`. -/
theorem prefactor_ne_zero {g : R} (res : Residue (F := F) g) (r : ℕ) {sP u κW κY : R}
    (hP : ¬ g ∣ sP) (hden : ¬ g ∣ κY * u * κW) :
    ((-1 : F) ^ r) * res.bar sP / res.bar (κY * u * κW) ≠ 0 := by
  have h1 : res.bar sP ≠ 0 := fun h => hP ((res.ker _).mp h)
  have h2 : res.bar (κY * u * κW) ≠ 0 := fun h => hden ((res.ker _).mp h)
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h1) h2

/-- Injectivity of the cleared response on absence versus a genuine unit: the unit's response is
the prefactor times `s̄_Q`, absence's is `0`; they differ when `g ∤ s_Q`. -/
theorem absence_ne_unit {g : R} (res : Residue (F := F) g) (r : ℕ) {sP sQ u κW κY : R}
    (hP : ¬ g ∣ sP) (hQ : ¬ g ∣ sQ) (hden : ¬ g ∣ κY * u * κW) :
    (0 : F) ≠ ((-1 : F) ^ r) * res.bar sP / res.bar (κY * u * κW) * res.bar sQ := by
  have h3 : res.bar sQ ≠ 0 := fun h => hQ ((res.ker _).mp h)
  exact fun h => mul_ne_zero (prefactor_ne_zero res r hP hden) h3 h.symm

/-- Distinct residues are exactly a non-multiple of `g` as difference. -/
theorem residue_ne_iff {g : R} (res : Residue (F := F) g) (x y : R) :
    res.bar x ≠ res.bar y ↔ ¬ g ∣ x - y := by
  rw [Ne, ← sub_eq_zero, ← map_sub, res.ker]

/-- The exact order of a difference of two responses with common denominator `g^m E`, `g ∤ E`:
the numerator difference is not a multiple of `g` when the cleared residues differ, and the
denominator is divisible by `g^m` and not by `g^{m+1}`; that is, the difference has `g`-valuation
`-m`. -/
theorem difference_exact_order [IsDomain R] {g : R} (hg : Prime g) (res : Residue (F := F) g)
    (m : ℕ) {X Y E : R} (hE : ¬ g ∣ E) (hres : res.bar X ≠ res.bar Y) :
    ¬ g ∣ X - Y ∧ g ^ m ∣ g ^ m * E ∧ ¬ g ^ (m + 1) ∣ g ^ m * E := by
  refine ⟨(residue_ne_iff res X Y).mp hres, dvd_mul_right _ _, ?_⟩
  intro h
  rw [pow_succ] at h
  have hne : g ^ m ≠ 0 := pow_ne_zero _ hg.ne_zero
  exact hE ((mul_dvd_mul_iff_left hne).mp h)

end Faithful

end SkewRestorationBash
