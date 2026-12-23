/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsGauge.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsNeighborsBoth
import SkewRestorationClock.Operators.HeadBlocks

/-!
# The heads of a board as gauged padded inverses

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "All end matrices are regular at `χ = 0`. ... the exterior gauges
have low denominators and unit heads. ... Undo their common invertible gauges."

For a cut head window `[a, a + w]` of a padded inverse `L` of `M_H`, the head of the global
projection is `M_{1/U_0} Λ M_{H U_0}`, `Λ` the padded inverse of the window square for the window
selections, and `U_0` any series agreeing with the global `U` through degree `w` (`head_gauged`).
The gauges are invertible with inverses `M_{U_0}`, `M_{1/(H U_0)}` (`gauge_left_inv`,
`gauge_right_inv`) and regular when the coefficients of `U_0`, `1/U_0`, `H U_0`, `1/(H U_0)` through
degree `w` are (`regMat_mulMat`).  These are the data of `neighbors_both`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] {m : ℕ}

/-- **The head of the projection is a gauged padded inverse of the window square.** -/
theorem head_gauged {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) L C I) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (U Uloc : K⟦X⟧)
    (hU : ∀ n ≤ w, coeff n U = coeff n Uloc) (hU0 : constantCoeff U ≠ 0) :
    blk (projOpOf L H U) a a (w + 1) =
        mulMat w Uloc⁻¹ * blk L a a (w + 1) * mulMat w (H * Uloc) ∧
      IsPaddedInverse (mulMat w H) (blk L a a (w + 1))
        (Finset.univ.filter fun j => winEmb a w hw j ∈ C)
        (Finset.univ.filter fun j => winEmb a w hw j ∈ I) :=
  ⟨by rw [blk_projOpOf_local L H U hw hc1 hc2 Uloc hU hU0]; rfl, isPaddedInverse_blk hL hw hc1 hc2⟩

theorem gauge_left_inv {w : ℕ} {U : K⟦X⟧} (hU : constantCoeff U ≠ 0) :
    mulMat w U * mulMat w U⁻¹ = 1 := by
  rw [← mulMat_mul, PowerSeries.mul_inv_cancel U hU, mulMat_one]

theorem gauge_right_inv {w : ℕ} {V : K⟦X⟧} (hV : constantCoeff V ≠ 0) :
    mulMat w V * mulMat w V⁻¹ = 1 := gauge_left_inv hV

variable {F : Type*} [Field F] {ι : K →+* LaurentSeries F}

/-- The Toeplitz matrix of a series whose first `w + 1` coefficients are regular is regular. -/
theorem regMat_mulMat {w : ℕ} {g : K⟦X⟧} (hg : ∀ n ≤ w, IsReg (ι (coeff n g))) :
    RegMat ι (mulMat w g) := by
  intro i j
  rw [mulMat_apply]
  by_cases h : (j : ℕ) ≤ i
  · rw [if_pos h]; exact hg _ (by have := i.2; omega)
  · rw [if_neg h]; simpa using (IsReg.zero : IsReg (0 : LaurentSeries F))

end SkewRestorationClock.Operators
