/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/MixedCut.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.LayoutReading
import SkewRestorationClock.Grid.FreeCutsInputs

/-!
# The start cut of a head free in one reading and covered in the other

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "A cross-band upper entry of reach below `p` cannot run from a grid opening
to a phase-`w` close.  Thus the paired source `𝒦` vanishes there by at least one of the two restrictions,
and so does the contribution from any covering large component by the preceding comparison."

For a head `i` covered in the turned reading by an interval of a `CoveredBlock` of the turned
projection `P'`, the crossing entries of `P'` of reach below `p` at the boundary `i p` vanish
(`CoveredBlock.crossZero`: a nongrid row has no entry beyond its band, a row before the interval is cut,
a grid row has reach `≥ p`).  With the forward small extremes (`hsmall₁`) and the vanishing paired sum, the
forward board has the cut `IsCut LH (i p)` (`isCut_start_of_turned_zero`).  The end cut `i p + w + 1` of
such a head is not covered by this argument (the rows of the band `i` are unrestricted there).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m : ℕ}

namespace CoveredBlock

variable {P T : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {S R : K⟦X⟧} {p a0 l w Mt : ℕ}

/-- **The crossing entries of reach below `p` at the boundary `i p` of a head inside the interval
vanish.** -/
theorem crossZero (hC : CoveredBlock P T S R p a0 l w Mt) {i : ℕ} (h1 : a0 ≤ i) (h2 : i ≤ a0 + l)
    {k j : ℕ} (hk : k < i * p) (hj : i * p ≤ j) (hreach : j - k < p) : ext P k j = 0 := by
  have hp := hC.hp
  by_cases hk0 : k < a0 * p
  · exact hC.cutP1 k j hk0 (le_trans (Nat.mul_le_mul_right p h1) hj)
  · obtain ⟨t', rfl⟩ : ∃ t', k = a0 * p + t' := ⟨k - a0 * p, by omega⟩
    have hip : i * p = a0 * p + (i - a0) * p := by
      obtain ⟨c, rfl⟩ : ∃ c, i = a0 + c := ⟨i - a0, by omega⟩
      rw [Nat.add_sub_cancel_left]; ring
    have hlp : (i - a0) * p ≤ l * p := Nat.mul_le_mul_right p (by omega)
    have ht : t' < (i - a0) * p := by omega
    have hnd : ¬ p ∣ t' := by
      rintro ⟨c, rfl⟩
      have e1 : p * c = c * p := Nat.mul_comm _ _
      have hc : c < i - a0 := by
        by_contra hcon
        have h' : (i - a0) * p ≤ c * p := Nat.mul_le_mul_right p (by omega)
        omega
      have h' : (c + 1) * p ≤ (i - a0) * p := Nat.mul_le_mul_right p (by omega)
      have e : (c + 1) * p = c * p + p := by ring
      omega
    have hdiv : t' / p < i - a0 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    have hb : (t' / p + 1) * p ≤ (i - a0) * p := Nat.mul_le_mul_right p (by omega)
    exact hC.rows hnd (by omega) (by omega)

end CoveredBlock

end SkewRestorationClock.Operators

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries

/-- **The start cut of a head free forward and covered in the turned reading**: from the forward small
extremes at the boundary, the vanishing of the turned crossing entries of reach below `p`, and the
vanishing source crossing entries. -/
theorem isCut_start_of_turned_zero {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries)) (i p : ℕ)
    (hsmall₁ : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) →
      projOp m LH jtSeries a b ≠ 0 → (b : ℕ) - (a : ℕ) < p)
    (hturned0 : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) - (a : ℕ) < p →
      projOp m (antiT LH) jtSeries a b = 0)
    (hsrc : SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries) i p) :
    IsCut LH i := by
  have hsum := paired_sum_vanishes hF hH h0F h0H hlastF hlastH hχ i p hsrc
  refine isCut_of_cutAt_jt hH h0H (fun a b ha hb => ?_)
  by_contra hne
  have hr := hsmall₁ a b ha hb hne
  have := hsum a b ha hb hr
  rw [hturned0 a b ha hb hr, add_zero] at this
  exact hne this

end SkewRestorationClock.Probes
