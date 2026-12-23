/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHeadSchur

/-!
# The head product from the monic

A realized head of the same monic as the mark `W` has the same whole, hence the same cap product
through degree `w`, so `trunc (Rs * Ls)` is the source series.
-/

open scoped Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- A connected head with the monic of `Wd` has `Rs * Ls ≡ S₀` through degree `w`. -/
theorem product_eq_of_monic {w : ℕ} {L : Type*} [Field L] [Algebra L PhysicalCoframeField]
    (V Wd : Diagram) (hV : IsConnectedSkew V) (hW : IsConnectedSkew Wd)
    (hs : span V = span Wd) (hsw : span V = w)
    (hmonic : noTailPanelMonic (cellProfile V).2 = noTailPanelMonic (cellProfile Wd).2)
    (Rs Ls S₀ : PowerSeries L)
    (hR : ∀ i ≤ w, algebraMap L PhysicalCoframeField (PowerSeries.coeff i Rs) =
      (cellPhysicalCoframe V).coeff i)
    (hL : ∀ i ≤ w, algebraMap L PhysicalCoframeField (PowerSeries.coeff i Ls) =
      (cellPhysicalCoframe (rotate V)).coeff i)
    (hS0 : ∀ i ≤ w, algebraMap L PhysicalCoframeField (PowerSeries.coeff i S₀) =
      (cellPhysicalCoframe Wd * cellPhysicalCoframe (rotate Wd)).coeff i) :
    PowerSeries.trunc (w + 1) (Rs * Ls) = PowerSeries.trunc (w + 1) S₀ := by
  have hschur := ordinary_no_tail_same_monic_schur hV hW hmonic
  have hprod := whole_cap_product_eq_inclusive hV hW hs hschur
  apply Polynomial.ext
  intro k
  by_cases hk : k ≤ w
  · simp only [PowerSeries.coeff_trunc, Nat.lt_succ_of_le hk, if_true]
    apply (algebraMap L PhysicalCoframeField).injective
    rw [← coeff_mul_of_agree (algebraMap L PhysicalCoframeField) _ _ Rs Ls hR hL k hk, hS0 k hk,
      ← wholeCapProduct_eq_physical hV, ← wholeCapProduct_eq_physical hW]
    exact hprod k (by omega)
  · simp only [PowerSeries.coeff_trunc, show ¬ k < w + 1 by omega, if_false]

end SkewRestorationBash
