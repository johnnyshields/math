/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.CoveredWindowGridded

/-!
# The covered-window trace for a mate and a trial of different index sets

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The mate and the trial are padded inverses of Toeplitz matrices of different sizes `m`, `m'` (two
boards of the same span, indexed by their own profiles).  Only blocks of the two boards are
compared, so no transport between the index sets is needed:

* `blk_eq_of_winSel_eq_sizes`: equal window selections give equal blocks;
* `covered_window_trace_sizes`: the trace form of `covered_window_trace` with `L` of size `m` and
  `LT` of size `m'`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  PowerSeries Matrix

variable {K : Type*} [Field K] {m m' : ℕ}

/-- **Equal window selections give equal blocks**, for boards of different sizes. -/
theorem blk_eq_of_winSel_eq_sizes {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {LT : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K} {C I : Finset (Fin (m + 1))}
    {CT IT : Finset (Fin (m' + 1))} (hL : IsPaddedInverse (mulMat m H) L C I)
    (hT : IsPaddedInverse (mulMat m' H) LT CT IT) {A w : ℕ} (hw : A + (w + 1) ≤ m + 1)
    (hw' : A + (w + 1) ≤ m' + 1) (hc1 : IsCut L A) (hc2 : IsCut L (A + (w + 1)))
    (hd1 : IsCut LT A) (hd2 : IsCut LT (A + (w + 1)))
    (hC : winSel A w hw C = winSel A w hw' CT) (hI : winSel A w hw I = winSel A w hw' IT) :
    blk L A A (w + 1) = blk LT A A (w + 1) := by
  have a := isPaddedInverse_blk hL hw hc1 hc2
  have b := isPaddedInverse_blk hT hw' hd1 hd2
  unfold winSel at hC hI
  rw [hC, hI] at a
  exact a.unique b

theorem blk_projOpOf_trial_sizes (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (LT : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K) (H U UT : K⟦X⟧)
    {A w : ℕ} (hw : A + (w + 1) ≤ m + 1) (hw' : A + (w + 1) ≤ m' + 1)
    (hc1 : IsCut L A) (hc2 : IsCut L (A + (w + 1)))
    (hd1 : IsCut LT A) (hd2 : IsCut LT (A + (w + 1)))
    (hL : blk L A A (w + 1) = blk LT A A (w + 1)) (hUT : constantCoeff UT ≠ 0) :
    blk (projOpOf L H U) A A (w + 1) =
      mulMat w (U * UT⁻¹)⁻¹ * blk (projOpOf LT H UT) A A (w + 1) * mulMat w (U * UT⁻¹) := by
  have hU : U = UT * (U * UT⁻¹) := by
    rw [mul_comm U, ← mul_assoc, PowerSeries.mul_inv_cancel UT hUT, one_mul]
  rw [blk_projOpOf_conj L H U UT (U * UT⁻¹) hw hc1 hc2 hU, hL,
    blk_projOpOf LT H UT hw' hd1 hd2]
  rfl

theorem covered_window_trace_sizes (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (LT : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K) (H U UT : K⟦X⟧)
    {a i p w Wd D : ℕ} (hp2 : w + 2 ≤ p) (hw : a * p + (Wd + 1) ≤ m + 1)
    (hw' : a * p + (Wd + 1) ≤ m' + 1)
    (hc1 : IsCut L (a * p)) (hc2 : IsCut L (a * p + (Wd + 1)))
    (hd1 : IsCut LT (a * p)) (hd2 : IsCut LT (a * p + (Wd + 1)))
    (hL : blk L (a * p) (a * p) (Wd + 1) = blk LT (a * p) (a * p) (Wd + 1))
    (hUT : constantCoeff UT ≠ 0) (hwin : (w + 1) + i * p + (p - w - 2 + 1) ≤ Wd + 1)
    (hR0 : coeff 0 (U * UT⁻¹) = 1) (hgr : Grid.GriddedBelow p D (U * UT⁻¹))
    (hD1 : (i + 1) * p ≤ D) (hD2 : Wd + 1 ≤ D + (w + 1) + i * p)
    (hcross : ∀ i' i'' x y, i' < i'' → x ≤ Wd → y ≤ Wd →
      InWindow (w + 1) (p - w - 2 + 1) p i' x → InWindow (w + 1) (p - w - 2 + 1) p i'' y →
      ext (projOpOf LT H UT) (a * p + x) (a * p + y) = 0)
    (hstp : blk (projOpOf LT H UT) ((w + 1) + (a + i) * p) ((w + 1) + (a + i) * p)
        (p - w - 2 + 1) = blk (projOpOf LT H UT) (w + 1) (w + 1) (p - w - 2 + 1))
    (v : ℕ) :
    Matrix.trace (shiftMat (p - w - 2 + 1) v *
        blk (projOpOf L H U) ((w + 1) + (a + i) * p) ((w + 1) + (a + i) * p) (p - w - 2 + 1)) =
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
        blk (projOpOf LT H UT) (w + 1) (w + 1) (p - w - 2 + 1)) := by
  have hp0 : p ≠ 0 := by omega
  have hc : constantCoeff (U * UT⁻¹) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hR0]; exact one_ne_zero
  have hS0 : coeff 0 (U * UT⁻¹)⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      ← coeff_zero_eq_constantCoeff_apply, hR0]; simp
  have e : (w + 1) + (a + i) * p = a * p + ((w + 1) + i * p) := by ring
  have hcA : a * p ≤ a * p + ((w + 1) + i * p) := by omega
  have hcw : a * p + ((w + 1) + i * p) + (p - w - 2 + 1) ≤ a * p + (Wd + 1) := by omega
  have h : blk (projOpOf L H U) (a * p + ((w + 1) + i * p)) (a * p + ((w + 1) + i * p))
      (p - w - 2 + 1) =
      blk (projOpOf LT H UT) (a * p + ((w + 1) + i * p)) (a * p + ((w + 1) + i * p))
      (p - w - 2 + 1) := by
    rw [blk_blk (projOpOf L H U) hcA hcw, blk_blk (projOpOf LT H UT) hcA hcw,
      show a * p + ((w + 1) + i * p) - a * p = (w + 1) + i * p by omega,
      blk_projOpOf_trial_sizes L LT H U UT hw hw' hc1 hc2 hd1 hd2 hL hUT]
    refine principalBlock_conj (m := Wd) (blk (projOpOf LT H UT) (a * p) (a * p) (Wd + 1)) _ _
      (by omega) (by omega) hwin hS0 hR0 hD1 hD2
      (fun d hd hnd => (hgr.inv hp0 hc) d hd hnd) (fun d hd hnd => hgr d hd hnd) ?_
    intro i' i'' x y hlt hx hy
    by_cases hxw : x ≤ Wd
    · by_cases hyw : y ≤ Wd
      · rw [ext_blk_shift (by omega) (by omega)]
        exact hcross i' i'' x y hlt hxw hyw hx hy
      · unfold Operators.ext; simp; intro _; omega
    · unfold Operators.ext; simp; intro hh; omega
  rw [e] at hstp ⊢
  rw [h, hstp]

end SkewRestorationClock.Probes
