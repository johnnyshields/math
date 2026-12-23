/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.IntervalProjection
import SkewRestorationClock.Probes.PrincipalBlockConj
import SkewRestorationClock.Windows.BordersWinInitBlock

/-!
# The blocks of the mate at the private windows inside a large interval

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`,
proof): "On a whole large interval the bare inverse is that of `T_K`.  The outside cuts localize both
triangular multiplications ... The covered words were already known."

* `blk_eq_of_winSel_eq`: two padded inverses of `M_H` with cuts at both ends of a window and equal
  window selections have equal blocks there (the component of the mate and of the trial).
* `blk_blk`: the block at a window inside `[A, A + w]` is the block of `blk X A A (w + 1)` at the
  offset.
* `covered_window_block_eq`: for a mate `L` and a trial `LT` with cuts at the ends `A`,
  `A + w + 1` of an interval, the same block there, the gauge ratio `R = U / UT` with `S = R⁻¹`, `R`
  gridded of constant term `1` through degree `D`, and the entries of the trial's projection from a window to a later
  window vanishing: the principal block of the mate's projection at every private window inside the
  interval is that of the trial's.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewRestorationClock.Operators SkewRestorationClock.Windows PowerSeries Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- **Equal window selections give equal blocks** of two padded inverses with cuts at both ends. -/
theorem blk_eq_of_winSel_eq {H : K⟦X⟧} {L LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I CT IT : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) L C I)
    (hT : IsPaddedInverse (mulMat m H) LT CT IT) {A w : ℕ} (hw : A + (w + 1) ≤ m + 1)
    (hc1 : IsCut L A) (hc2 : IsCut L (A + (w + 1))) (hd1 : IsCut LT A)
    (hd2 : IsCut LT (A + (w + 1))) (hC : winSel A w hw C = winSel A w hw CT)
    (hI : winSel A w hw I = winSel A w hw IT) :
    blk L A A (w + 1) = blk LT A A (w + 1) := by
  have a := isPaddedInverse_blk hL hw hc1 hc2
  have b := isPaddedInverse_blk hT hw hd1 hd2
  unfold winSel at hC hI
  rw [hC, hI] at a
  exact a.unique b

/-- A block inside a block. -/
theorem blk_blk (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {A w c ℓ : ℕ} (hac : A ≤ c)
    (hc : c + ℓ ≤ A + (w + 1)) :
    blk X c c ℓ = blk (blk X A A (w + 1)) (c - A) (c - A) ℓ := by
  ext i j
  rw [blk_sub X hac hc i j]
  rfl

/-- **The principal block of the mate's projection at a private window inside a large interval is
the trial's.** -/
theorem covered_window_block_eq (L LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U UT : K⟦X⟧)
    {A w a' ℓ i p D : ℕ} (hw : A + (w + 1) ≤ m + 1) (hc1 : IsCut L A) (hc2 : IsCut L (A + (w + 1)))
    (hd1 : IsCut LT A) (hd2 : IsCut LT (A + (w + 1)))
    (hL : blk L A A (w + 1) = blk LT A A (w + 1)) (hUT : constantCoeff UT ≠ 0)
    (hp : 0 < p) (hal : a' + ℓ ≤ p) (hwin : a' + i * p + ℓ ≤ w + 1)
    (hS0 : coeff 0 (U * UT⁻¹)⁻¹ = 1) (hR0 : coeff 0 (U * UT⁻¹) = 1)
    (hD1 : (i + 1) * p ≤ D) (hD2 : w + 1 ≤ D + a' + i * p)
    (hSg : ∀ d, d < D → ¬ p ∣ d → coeff d (U * UT⁻¹)⁻¹ = 0)
    (hRg : ∀ d, d < D → ¬ p ∣ d → coeff d (U * UT⁻¹) = 0)
    (hcross : ∀ i' i'' x y, i' < i'' → x ≤ w → y ≤ w → InWindow a' ℓ p i' x →
      InWindow a' ℓ p i'' y → ext (projOpOf LT H UT) (A + x) (A + y) = 0) :
    blk (projOpOf L H U) (A + (a' + i * p)) (A + (a' + i * p)) ℓ =
      blk (projOpOf LT H UT) (A + (a' + i * p)) (A + (a' + i * p)) ℓ := by
  have hcA : A ≤ A + (a' + i * p) := by omega
  have hcw : A + (a' + i * p) + ℓ ≤ A + (w + 1) := by omega
  rw [blk_blk (projOpOf L H U) hcA hcw, blk_blk (projOpOf LT H UT) hcA hcw,
    show A + (a' + i * p) - A = a' + i * p by omega,
    blk_projOpOf_trial L LT H U UT hw hc1 hc2 hd1 hd2 hL hUT]
  refine principalBlock_conj (m := w) (blk (projOpOf LT H UT) A A (w + 1)) _ _ hp hal hwin hS0 hR0
    hD1 hD2 hSg hRg ?_
  intro i' i'' x y hlt hx hy
  by_cases hxw : x ≤ w
  · by_cases hyw : y ≤ w
    · rw [ext_blk_shift (by omega) (by omega)]
      exact hcross i' i'' x y hlt hxw hyw hx hy
    · unfold Operators.ext; simp; intro _; omega
  · unfold Operators.ext; simp; intro h; omega

end SkewRestorationClock.Probes
