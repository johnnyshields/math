/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyStripMotion.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CopyMotion

/-!
# The motion of a strip signal at `t = 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`eq:period-motion`: `∂_f log u = -P f` in the neutral period), at `t = 0`.

For a signal `û` of the cyclic strip with padded inverse `L` of the phase square of `H`, and a
variation `D H = H X^κ` of the letters through degree `p - 1`, the coefficient `i < p` of the
logarithmic derivative `D û / û` is minus the entry `(i, κ)` of the `t = 0` strip projection
`constM (cycProj L H û)` (`strip_motion`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix Finset PowerSeries

variable {K : Type*} [Field K] {p : ℕ}

/-- **`eq:period-motion` at `t = 0`**: `coeff_i (D û / û) = -P(i, κ)`. -/
theorem strip_motion {L : Matrix (Fin p) (Fin p) K⟦X⟧} {H û : K⟦X⟧}
    (hsig : IsCycSignal L H û) (D : Derivation ℤ K K) {κ : ℕ} (hκ : κ < p)
    (hvar : IsVariation D p H ((X : K⟦X⟧) ^ κ)) {i : ℕ} (hi : i < p) :
    coeff i (serD D û * û⁻¹) = -(constM (cycProj L H û) ⟨i, hi⟩ ⟨κ, hκ⟩) := by
  obtain ⟨ρ, hρ, hmot⟩ := cyc_partial_log_mod D (L := L) (H := H) (f := (X : K⟦X⟧) ^ κ) 1
    (fun n hn => hvar n (by simpa using hn)) hsig
  have h1 := congrFun hmot ⟨i, hi⟩
  have h2 := congrArg (PowerSeries.constantCoeff (R := K)) h1
  have hρ0 : PowerSeries.constantCoeff (R := K) (ρ ⟨i, hi⟩) = 0 := by
    obtain ⟨r, hr⟩ := hρ ⟨i, hi⟩
    rw [hr]; simp
  have hL : PowerSeries.constantCoeff (R := K) (phaseVec p (serD D û * û⁻¹) ⟨i, hi⟩) =
      coeff i (serD D û * û⁻¹) := by
    rw [← coeff_zero_eq_constantCoeff_apply, phaseVec, coeff_phase]
    simp
  rw [Pi.add_apply, map_add, hρ0, add_zero, hL, Pi.neg_apply, map_neg] at h2
  rw [h2]
  congr 1
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [Finset.sum_eq_single ⟨κ, hκ⟩]
  · have : PowerSeries.constantCoeff (R := K) (phaseVec p ((X : K⟦X⟧) ^ κ) ⟨κ, hκ⟩) = 1 := by
      have := phase_X_pow (K := K) (p := p) ⟨κ, hκ⟩ ⟨κ, hκ⟩
      simp only [phaseVec]
      rw [show ((X : K⟦X⟧) ^ κ) = X ^ ((⟨κ, hκ⟩ : Fin p) : ℕ) from rfl, this]
      simp
    rw [this, mul_one]
    rfl
  · intro k _ hk
    have : phaseVec p ((X : K⟦X⟧) ^ κ) k = 0 := by
      simp only [phaseVec]
      rw [show ((X : K⟦X⟧) ^ κ) = X ^ ((⟨κ, hκ⟩ : Fin p) : ℕ) from rfl, phase_X_pow, if_neg hk]
    rw [this, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end SkewRestorationClock.Domino
