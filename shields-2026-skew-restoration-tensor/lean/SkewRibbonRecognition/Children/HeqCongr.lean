-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/HeqCongr.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/HeqCongr.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/HeqCongr.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.PrefixLowLetters
import SkewRibbonRecognition.Children.SecondCutoffs

/-!
# The cutoff identity depends only on the low coefficients of `f` and `r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: the prefix sum
`C(a,D)` vanishes for `D + a > M`, so `∑_D C(a,D) [z^{D+a-2}] f` reads `f` only through `z^{M-2}`,
and `∑_b J_b [z^{a-1-b}] r` reads `r` only through `z^{M-3}`.  Hence the identity for one pair
of series transfers to any pair with the same low coefficients, and `r ↦ -r` flips the sign of the
second sum.

* `hcut_congr`, `hterm_congr`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset SkewRibbonRecognition.Comparison

variable {E : Type*} [CommRing E]

theorem hcut_congr (A : ℤ → ℤ → E) (M : ℕ) (Hs f0 r0 f r : PowerSeries E) (a : ℕ)
    (ha : 1 ≤ a) (haM : a ≤ M - 1)
    (hf : ∀ p, p + 2 ≤ M → PowerSeries.coeff p f = PowerSeries.coeff p f0)
    (hr : ∀ p, p + 3 ≤ M → PowerSeries.coeff p r = -PowerSeries.coeff p r0)
    (h : -(∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 2 then PowerSeries.coeff (D + a - 2).toNat f0 else 0))
      + ∑ b ∈ Icc 2 (a - 1), jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (a - 1 - b) r0 = 0) :
    (∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 2 then PowerSeries.coeff (D + a - 2).toNat f else 0))
      + ∑ b ∈ Icc 2 (a - 1), jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (a - 1 - b) r = 0 := by
  have h1 : ∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 2 then PowerSeries.coeff (D + a - 2).toNat f else 0) =
      ∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 2 then PowerSeries.coeff (D + a - 2).toNat f0 else 0) := by
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases hD : (M : ℤ) < D + a
    · rw [keyedPrefix_eq_zero_of_gt A M a D (by omega) hD]; simp
    · by_cases h0 : 0 ≤ D + a - 2
      · rw [if_pos h0, if_pos h0, hf _ (by omega)]
      · rw [if_neg h0, if_neg h0]
  have h2 : ∑ b ∈ Icc 2 (a - 1), jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (a - 1 - b) r =
      -∑ b ∈ Icc 2 (a - 1), jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (a - 1 - b) r0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have := Finset.mem_Icc.mp hb
    rw [hr _ (by omega)]; ring
  rw [h1, h2]
  linear_combination -h

theorem hterm_congr (A : ℤ → ℤ → E) (M : ℕ) (Hs r0 r : PowerSeries E)
    (hr : ∀ p, p + 3 ≤ M → PowerSeries.coeff p r = -PowerSeries.coeff p r0)
    (h : ∑ b ∈ Icc 2 (M - 1), jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (M - 1 - b) r0 = 0) :
    ∑ b ∈ Icc 2 (M - 1), jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (M - 1 - b) r = 0 := by
  have : ∑ b ∈ Icc 2 (M - 1), jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (M - 1 - b) r =
      -∑ b ∈ Icc 2 (M - 1), jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (M - 1 - b) r0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have := Finset.mem_Icc.mp hb
    rw [hr _ (by omega)]; ring
  rw [this, h, neg_zero]

end SkewRibbonRecognition
