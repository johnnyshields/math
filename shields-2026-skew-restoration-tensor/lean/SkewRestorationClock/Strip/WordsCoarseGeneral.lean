/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsCoarseGeneral.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsCoarseLetters

/-!
# Coarse letters `h_{q i + s} / h_s` of the row-strip signal

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`).

For a signal with coefficients `σ_i = h_{q i + s}` (the row strip, whose signal is `jtSeries`),
the coarse letters `c_i = σ_i / σ_0 = h_{q i + s} / h_s` are the image of the Jacobi--Trudi letters
under an injective ring homomorphism.  Hence for every profile `P` the coarse square of `P` at these
letters has a padded inverse (`exists_paddedInverse_ratio`), with no condition on the letters beyond
`s > 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix

theorem hh_natCast (k : ℕ) : hh (k : ℤ) = hPos k := by
  unfold hh
  simp

/-- The series with coefficients `h_{q i + s} / h_s` is the coarse series of the injective
homomorphism `h_k ↦ h_{q k + s} / h_s`. -/
theorem ratio_series_eq (q s : ℕ) (hq : 0 < q) (hs : 0 < s) (Hc : LambdaField⟦X⟧)
    (hHc : ∀ i, coeff i Hc = coeff (i * q + s) jtSeries / coeff s jtSeries) :
    Hc = coarseSeries (coarsePhi q s hq hs) := by
  ext i
  rw [hHc i, coeff_coarseSeries]
  unfold jtSeries
  rw [coeff_mk, coeff_mk, hh_natCast, hh_natCast]
  by_cases hi : 0 < i
  · have h1 : hPos i = MvPolynomial.X (⟨i, hi⟩ : ℕ+) := by unfold hPos; rw [dif_pos hi]; rfl
    have h2 : hPos (i * q + s) = MvPolynomial.X (coarseIdx q s hq hs (⟨i, hi⟩ : ℕ+)) := by
      unfold hPos
      rw [dif_pos (by positivity)]
      congr 1
      apply PNat.eq
      simp [coarseIdx, Nat.mul_comm]
    have h3 : hPos s = coarseT s hs := by
      unfold hPos coarseT; rw [dif_pos hs]
    rw [h1, h2, h3]
    exact (coarsePhi_X q s hq hs ⟨i, hi⟩).symm
  · have h0 : i = 0 := by omega
    subst h0
    have h1 : hPos 0 = 1 := by unfold hPos; rw [dif_neg (lt_irrefl 0)]
    have hne : algebraMap Lambda LambdaField (hPos s) ≠ 0 := by
      have := coeff_jtSeries_ne_zero s
      unfold jtSeries at this
      rwa [coeff_mk, hh_natCast] at this
    rw [h1, map_one, zero_mul, zero_add, div_self hne]

/-- **Padded inverses of the coarse squares of every profile at the letters `h_{q i + s} / h_s`.** -/
theorem exists_paddedInverse_ratio (q s : ℕ) (hq : 0 < q) (hs : 0 < s) {n : ℕ} (P : Profile n)
    (Hc : LambdaField⟦X⟧)
    (hHc : ∀ i, coeff i Hc = coeff (i * q + s) jtSeries / coeff s jtSeries) :
    ∃ L : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField,
      IsPaddedInverse (mulMat (Prof.span P) Hc) L
        (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P)) := by
  rw [ratio_series_eq q s hq hs Hc hHc]
  exact exists_coarse_paddedInverse P (coarsePhi_injective q s hq hs)

end SkewRestorationClock.Strip
