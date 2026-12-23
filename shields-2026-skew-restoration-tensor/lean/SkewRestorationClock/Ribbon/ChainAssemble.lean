/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ChainAssemble.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.PoleChain

/-!
# One step of the leading pole along the chain

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "The input at `x_i` has leading pole of order `i`
with numerator the product of the first `i` negative reduced entries."

`leadS_step`: if `u` is `LeadS _ i`, `s` is a power series of positive constant term, `g` has pole
order at most `i - 1` and `s u + T v = g`, then `v` is `LeadS _ (i + 1)`.  (This is the inductive step
of `chain_leadS`, stated for independent states.)

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open HahnSeries SkewRestorationClock.Operators

theorem leadS_step {u v s g : LaurentSeries KK} {i : ℕ} (hu : LeadS u i)
    (hs : ∃ σ : PowerSeries KK, s = HahnSeries.ofPowerSeries ℤ KK σ ∧ 0 < PowerSeries.coeff 0 σ)
    (hg : PoleLE g ((i : ℤ) - 1)) (hrel : s * u + HahnSeries.single (1 : ℤ) (1 : KK) * v = g) :
    LeadS v (i + 1) := by
  obtain ⟨γ, hγ, hγpos⟩ := hu
  obtain ⟨σ, hσ, hσpos⟩ := hs
  obtain ⟨g', hg'⟩ := hg
  refine ⟨PowerSeries.X * g' - σ * γ, ?_, ?_⟩
  · have e1 : (HahnSeries.single ((i + 1 : ℕ) : ℤ) (1 : KK) : LaurentSeries KK) * v =
        HahnSeries.single (i : ℤ) (1 : KK) * (HahnSeries.single (1 : ℤ) (1 : KK) * v) := by
      rw [← mul_assoc, ← single_one_eq_mul ((i + 1 : ℕ) : ℤ) (i : ℤ) 1 (by push_cast; ring)]
    have e2 : HahnSeries.single (1 : ℤ) (1 : KK) * v = g - s * u := by
      rw [← hrel]; ring
    have e3 : (HahnSeries.single (i : ℤ) (1 : KK) : LaurentSeries KK) * g =
        HahnSeries.ofPowerSeries ℤ KK (PowerSeries.X * g') := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, hg', ← mul_assoc,
        ← single_one_eq_mul (i : ℤ) 1 ((i : ℤ) - 1) (by ring)]
    rw [e1, e2, mul_sub, e3, map_sub, map_mul (HahnSeries.ofPowerSeries ℤ KK) σ γ, ← hγ, ← hσ]
    ring
  · rw [map_sub, PowerSeries.coeff_zero_X_mul, zero_sub]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hσpos hγpos ⊢
    rw [map_mul]
    have := mul_pos hσpos hγpos
    calc (0 : KK) < (-1) ^ (i + 1) * -((PowerSeries.constantCoeff σ) *
        (PowerSeries.constantCoeff γ)) := by
          have e : (-1 : KK) ^ (i + 1) * -(PowerSeries.constantCoeff σ *
              PowerSeries.constantCoeff γ) =
            (PowerSeries.constantCoeff σ) * ((-1) ^ i * PowerSeries.constantCoeff γ) := by
            ring
          rw [e]; exact this
      _ = _ := by ring

end SkewRestorationClock.Ribbon
