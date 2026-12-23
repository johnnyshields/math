/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.OscillationSpectrum
import EdreiRecon.SuperHook

/-!
# The transfer block's real spectrum, along every route to the criterion

`thm:transfer`'s spectral half is that the exterior transfer block `K_hat` has a real spectrum.
The tree reaches it through oscillation: a totally nonnegative matrix some power of which is
totally positive has a real, positive spectrum.  Four theorems establish the Gantmacher--Krein
criterion for `K_hat` from concrete hypotheses on the symbol -- the staircase tests, a single
rectangular Toeplitz minor, the hook law, and the paper's own rational sequence -- and the
classical implication `criterion implies oscillatory` closes the gap between them.

Each corollary below is that composition.  Oscillation is no longer a hypothesis at any of the
four entry points, and neither is the compound positivity that `TransferSpectrum` carries: that
one does not follow from the criterion at all (`not_forall_compoundPos_of_oscillatoryCriterion`),
which is why the route runs through oscillation instead.
-/

namespace EdreiRecon

open Matrix

section Spectrum

variable {d : ℕ → ℝ}

/-- **The spectral half from the staircase tests.**  Positive straight tests at the `k + 2`
staircases `((k+1)^j, k^{s-j})` force the transfer block's characteristic polynomial to split
over `ℝ`. -/
theorem exists_charpoly_eq_prod_transferBlock_of_windowShapes {k m s : ℕ} (hn : k + m = s + 1)
    (hm : m + k = s + 1) (hk : 1 ≤ k) (hTN : IsTN (toeplitzMat (extendZ d)))
    (hW : ∀ r, MinorsNonneg r (symbolWindow d k (s + 1)))
    (hdet : 0 < (symbolWindow d k (s + 1)).det)
    (hc : ((symbolWindow d k (s + 1)).submatrix (highIdx hm) (lowIdx hn)).det ≠ 0)
    (hstep : ∀ j ≤ k + 1, 0 < jacobiTrudi (extendZ d) (windowShape s k j)) :
    ∃ ν : Fin m → ℝ,
      (transferBlock hn hm (symbolWindow d k (s + 1))).charpoly
        = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  exists_charpoly_eq_prod_transferBlock_of_isOscillatory hn hm hW hdet
    (isOscillatory_of_oscillatoryCriterion
      (oscillatoryCriterion_transferBlock_of_windowShapes hn hm hk hTN hW hdet hc hstep))

/-- **The spectral half from one rectangular Toeplitz minor.**  Nothing is quoted here: on a
strict rank-`k` stratum whose window at shift `k+1` and size `s` is also nonsingular, the
spectrum is real. -/
theorem exists_charpoly_eq_prod_transferBlock_of_toeplitzMinor {k m s : ℕ} (hn : k + m = s + 1)
    (hm : m + k = s + 1) (hk : 1 ≤ k) (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hW : ∀ r, MinorsNonneg r (symbolWindow d k (s + 1)))
    (hdet : 0 < (symbolWindow d k (s + 1)).det)
    (hc : ((symbolWindow d k (s + 1)).submatrix (highIdx hm) (lowIdx hn)).det ≠ 0)
    (hrect : 0 < toeplitzMinor (extendZ d) s ((k : ℤ) + 1)) :
    ∃ ν : Fin m → ℝ,
      (transferBlock hn hm (symbolWindow d k (s + 1))).charpoly
        = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  exists_charpoly_eq_prod_transferBlock_of_isOscillatory hn hm hW hdet
    (isOscillatory_of_oscillatoryCriterion
      (oscillatoryCriterion_transferBlock_of_toeplitzMinor hn hm hk hd0 hTN hW hdet hc hrect))

end Spectrum

section Rational

variable {b a : ℕ} {β α d : ℕ → ℝ}

/-- **The spectral half on every strict rank-`k` stratum with `k < R`**, for a rational symbol
given through the hook law. -/
theorem exists_charpoly_eq_prod_transferBlock_of_hook (hβ : ∀ i, i < b → 0 < β i)
    (hα : ∀ i, i < a → 0 < α i) (hd : ∀ m, d m = Shields.superHom b a m β α)
    {k m s : ℕ} (hn : k + m = s + 1) (hm : m + k = s + 1) (hk : 1 ≤ k)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hW : ∀ r, MinorsNonneg r (symbolWindow d k (s + 1)))
    (hdet : 0 < (symbolWindow d k (s + 1)).det)
    (hc : ((symbolWindow d k (s + 1)).submatrix (highIdx hm) (lowIdx hn)).det ≠ 0)
    (hka : k ≤ a) (hscope : k + 1 ≤ max a b ∨ s ≤ b) :
    ∃ ν : Fin m → ℝ,
      (transferBlock hn hm (symbolWindow d k (s + 1))).charpoly
        = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  exists_charpoly_eq_prod_transferBlock_of_isOscillatory hn hm hW hdet
    (isOscillatory_of_oscillatoryCriterion
      (oscillatoryCriterion_transferBlock_of_hook hβ hα hd hn hm hk hTN hW hdet hc hka hscope))

/-- **`thm:transfer`'s spectral half on the paper's own rational class.**  For a rational
Schoenberg--Edrei symbol with positive parameters, the exterior transfer block's characteristic
polynomial splits over `ℝ` on every strict rank-`k` stratum inside the paper's scope.  Total
nonnegativity of the symbol's Toeplitz matrix, oscillation, and compound positivity are all
discharged; what remains are the window's own nonsingularity hypotheses, which is what a strict
stratum is, and the scope condition `k < R`. -/
theorem exists_charpoly_eq_prod_transferBlock_superSeq (hβ : ∀ i, i < b → 0 < β i)
    (hα : ∀ i, i < a → 0 < α i) {k m s : ℕ} (hn : k + m = s + 1) (hm : m + k = s + 1)
    (hk : 1 ≤ k)
    (hW : ∀ r, MinorsNonneg r (symbolWindow (superSeq β α b a) k (s + 1)))
    (hdet : 0 < (symbolWindow (superSeq β α b a) k (s + 1)).det)
    (hc : ((symbolWindow (superSeq β α b a) k (s + 1)).submatrix
      (highIdx hm) (lowIdx hn)).det ≠ 0)
    (hka : k ≤ a) (hscope : k + 1 ≤ max a b ∨ s ≤ b) :
    ∃ ν : Fin m → ℝ,
      (transferBlock hn hm (symbolWindow (superSeq β α b a) k (s + 1))).charpoly
        = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  exists_charpoly_eq_prod_transferBlock_of_isOscillatory hn hm hW hdet
    (isOscillatory_of_oscillatoryCriterion
      (oscillatoryCriterion_transferBlock_superSeq hβ hα hn hm hk hW hdet hc hka hscope))

end Rational

end EdreiRecon
