/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/LeadingAverages.lean (cited tensor)
import SkewRestorationTensor.CyclicConvolution
import SkewRestorationTensor.LeadingPeriod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.CharZero

/-!
# Averages of the leading list on divisor fibers

The mean and residual decomposition `eq:exceptional` in
`shields-2026-skew-restoration-tensor.tex`, `sec:leading`.
-/

open Finset
open scoped BigOperators

namespace SkewRestorationTensor
namespace LeadingAverages

variable {p q : ℕ} {K : Type*}

/-- Reduction of the pitch cycle to its divisor cycle. -/
def reduction (hq : q ∣ p) : ZMod p →+ ZMod q := (ZMod.castHom hq (ZMod q)).toAddMonoidHom

/-- Reduction is onto. -/
theorem reduction_surjective (hq : q ∣ p) : Function.Surjective (reduction hq) :=
  ZMod.castHom_surjective hq

@[simp] theorem reduction_natCast (hq : q ∣ p) (j : ℕ) :
    reduction hq (j : ZMod p) = (j : ZMod q) := map_natCast (ZMod.castHom hq (ZMod q)) j

variable [NeZero p]

private theorem reduction_eq_val (hq : q ∣ p) (x : ZMod p) :
    reduction hq x = (x.val : ZMod q) := ZMod.cast_eq_val x

/-- A pitch index belongs to the zero fiber exactly when its representative is divisible by `q`. -/
theorem reduction_eq_zero_iff (hq : q ∣ p) (x : ZMod p) :
    reduction hq x = 0 ↔ q ∣ x.val := by
  rw [reduction_eq_val, ZMod.natCast_eq_zero_iff]

/-- The fiber of a residue in the divisor cycle. -/
def fiber (hq : q ∣ p) (a : ZMod q) : Finset (ZMod p) :=
  univ.filter (fun x ↦ reduction hq x = a)

@[simp] theorem mem_fiber (hq : q ∣ p) {a : ZMod q} {x : ZMod p} :
    x ∈ fiber hq a ↔ reduction hq x = a := by simp [fiber]

private theorem card_fiber_eq_zero_card (hq : q ∣ p) (a : ZMod q) :
    (fiber hq a).card = (fiber hq 0).card := by
  obtain ⟨b, hb⟩ := reduction_surjective hq a
  refine Finset.card_bij' (fun x _ ↦ x - b) (fun x _ ↦ x + b) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_fiber, map_sub, (mem_fiber hq).mp hx, hb, sub_self]
  · intro x hx
    rw [mem_fiber, map_add, (mem_fiber hq).mp hx, hb, zero_add]
  · intro x _
    exact sub_add_cancel x b
  · intro x _
    exact add_sub_cancel_right x b

/-- Every fiber of reduction modulo `q` has exactly `p / q` elements. -/
theorem card_fiber [NeZero q] (hq : q ∣ p) (a : ZMod q) : (fiber hq a).card = p / q := by
  have hcard := Finset.card_eq_sum_card_fiberwise (f := reduction hq)
    (s := (univ : Finset (ZMod p))) (t := (univ : Finset (ZMod q))) (by simp)
  change Fintype.card (ZMod p) = ∑ b : ZMod q, (fiber hq b).card at hcard
  simp only [card_fiber_eq_zero_card hq, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at hcard
  have he : p / q = (fiber hq 0).card := calc
    _ = (q * (fiber hq 0).card) / q := congrArg (· / q) hcard
    _ = _ := Nat.mul_div_cancel_left _ (NeZero.pos q)
  exact (card_fiber_eq_zero_card hq a).trans he.symm

/-- The canonical lift of a divisor residue is its least nonnegative representative. -/
def residueLift (a : ZMod q) : ZMod p := (a.val : ZMod p)

variable [NeZero q]

omit [NeZero p] in
@[simp] theorem reduction_residueLift (hq : q ∣ p) (a : ZMod q) :
    reduction hq (residueLift a) = a := by
  rw [residueLift, reduction_natCast, ZMod.natCast_zmod_val]

omit [NeZero q] in
private theorem eq_lift_add_multiple (hq : q ∣ p) (x : ZMod p) :
    x = residueLift (reduction hq x) + ((q * (x.val / q) : ℕ) : ZMod p) := by
  rw [residueLift, reduction_eq_val, ZMod.val_natCast, ← Nat.cast_add, Nat.mod_add_div,
    ZMod.natCast_zmod_val]

/-- The period relation at step `q`, restricted to a single fiber, makes the list constant
on that fiber. -/
theorem eq_on_fiber_of_period (hq : q ∣ p) (f : ZMod p → K) {a : ZMod q}
    (h : ∀ x, reduction hq x = a → f (x + q) = f x) {x : ZMod p} (hx : reduction hq x = a) :
    f x = f (residueLift a) := by
  have step (k : ℕ) : f (residueLift a + ((q * k : ℕ) : ZMod p)) = f (residueLift a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, h _ ?_, ih]
      rw [map_add, reduction_residueLift, reduction_natCast]
      simp [Nat.cast_mul]
  calc
    f x = f (residueLift a + ((q * (x.val / q) : ℕ) : ZMod p)) := by
      rw [← hx, ← eq_lift_add_multiple hq x]
    _ = f (residueLift a) := step (x.val / q)

/-- The descended list is obtained by evaluating at the canonical lift, not by modifying the
original list on the large cycle. -/
def periodicDescent (f : ZMod p → K) (a : ZMod q) : K := f (residueLift a)

/-- Actual pointwise descent of a `q`-periodic list. -/
theorem periodicDescent_apply (hq : q ∣ p) {f : ZMod p → K} (hf : PitchPeriod f q)
    (x : ZMod p) : periodicDescent f (reduction hq x) = f x :=
  (eq_on_fiber_of_period hq f (fun x _ ↦ hf x) rfl).symm

variable [Field K]

/-- Summation over a single reduction fiber. -/
def fiberSum (hq : q ∣ p) (f : ZMod p → K) (a : ZMod q) : K :=
  ∑ x ∈ fiber hq a, f x

/-- The mean on a reduction fiber, divided by its common size. -/
def fiberMean (hq : q ∣ p) (f : ZMod p → K) (a : ZMod q) : K :=
  fiberSum hq f a / (↑(p / q) : K)

/-- Subtract the mean of the input's own reduction fiber. -/
def fiberResidual (hq : q ∣ p) (f : ZMod p → K) (x : ZMod p) : K :=
  f x - fiberMean hq f (reduction hq x)

/-- Grouping the full sum by residue gives the sum of the fiber sums. -/
theorem sum_fiberSum (hq : q ∣ p) (f : ZMod p → K) :
    (∑ a : ZMod q, fiberSum hq f a) = ∑ x : ZMod p, f x :=
  Finset.sum_fiberwise univ (reduction hq) f

private theorem fiber_sum_constant (hq : q ∣ p) (g : ZMod q → K) (a : ZMod q) :
    (∑ x ∈ fiber hq a, g (reduction hq x)) = (↑(p / q) : K) * g a := by
  calc
    _ = ∑ _ ∈ fiber hq a, g a := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(mem_fiber hq).mp hx]
    _ = _ := by rw [Finset.sum_const, card_fiber, nsmul_eq_mul]

omit [NeZero q] in
/-- A negative reflection centered in the zero fiber makes the fiber means odd. -/
theorem fiberMean_odd (hq : q ∣ p) {f : ZMod p → K} {c : ZMod p} (hc : reduction hq c = 0)
    (hr : ∀ x, f (c - x) = -f x) (a : ZMod q) : fiberMean hq f (-a) = -fiberMean hq f a := by
  have hsum : fiberSum hq f (-a) = -fiberSum hq f a := by
    unfold fiberSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij' (fun x _ ↦ c - x) (fun x _ ↦ c - x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_fiber, map_sub, hc, (mem_fiber hq).mp hx, zero_sub, neg_neg]
    · intro x hx
      rw [mem_fiber, map_sub, hc, (mem_fiber hq).mp hx, zero_sub]
    · intro x _
      exact sub_sub_cancel c x
    · intro x _
      exact sub_sub_cancel c x
    · intro x _
      rw [hr, neg_neg]
  rw [fiberMean, fiberMean, hsum, neg_div]

omit [NeZero q] in
/-- A nonperiodic list has a nonzero residual because its lifted mean is periodic. -/
theorem fiberResidual_ne_zero (hq : q ∣ p) {f : ZMod p → K} (hf : ¬ PitchPeriod f q) :
    fiberResidual hq f ≠ 0 := by
  intro hzero
  have he (x : ZMod p) : f x = fiberMean hq f (reduction hq x) :=
    sub_eq_zero.mp (congrFun hzero x)
  apply hf
  intro x
  rw [he (x + q), he x, map_add, reduction_natCast, ZMod.natCast_self, add_zero]

variable [CharZero K]

private theorem fiber_count_ne_zero (hq : q ∣ p) : (↑(p / q) : K) ≠ 0 := by
  apply Nat.cast_ne_zero.mpr
  rw [← card_fiber hq 0]
  exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨0, (mem_fiber hq).mpr (map_zero _)⟩)

private theorem mul_fiberMean (hq : q ∣ p) (f : ZMod p → K) (a : ZMod q) :
    (↑(p / q) : K) * fiberMean hq f a = fiberSum hq f a :=
  mul_div_cancel₀ _ (fiber_count_ne_zero hq)

private theorem fiberMean_eq_of_period (hq : q ∣ p) (f : ZMod p → K) {a : ZMod q}
    (h : ∀ x, reduction hq x = a → f (x + q) = f x) {x : ZMod p} (hx : reduction hq x = a) :
    fiberMean hq f a = f x := by
  have hsum : fiberSum hq f a = ∑ _ ∈ fiber hq a, f (residueLift a) := by
    apply Finset.sum_congr rfl
    intro y hy
    exact eq_on_fiber_of_period hq f h ((mem_fiber hq).mp hy)
  rw [fiberMean, hsum, Finset.sum_const, card_fiber, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (fiber_count_ne_zero hq)]
  exact (eq_on_fiber_of_period hq f h hx).symm

/-- The residual has zero sum on each fiber, not just on the pitch cycle as a whole. -/
theorem fiberResidual_fiberSum (hq : q ∣ p) (f : ZMod p → K) (a : ZMod q) :
    fiberSum hq (fiberResidual hq f) a = 0 := by
  simp only [fiberSum, fiberResidual, Finset.sum_sub_distrib]
  rw [fiber_sum_constant, mul_fiberMean, fiberSum, sub_self]

/-- The total residual sum is zero. -/
theorem fiberResidual_sum (hq : q ∣ p) (f : ZMod p → K) :
    (∑ x : ZMod p, fiberResidual hq f x) = 0 := by
  rw [← sum_fiberSum hq]
  simp only [fiberResidual_fiberSum, Finset.sum_const_zero]

/-- The leading list with its exceptional phase moved to zero. -/
def centered (Θ : ZMod p → K) (h x : ZMod p) : K := Θ (h + x)

/-- Identities of the concrete averages and residual in `eq:exceptional`. -/
structure Decomposition (hq : q ∣ p) (Θ : ZMod p → K) (h : ZMod p) : Prop where
  reconstruct : ∀ x, Θ (h + x) =
    fiberMean hq (centered Θ h) (reduction hq x) + fiberResidual hq (centered Θ h) x
  odd : ∀ a, fiberMean hq (centered Θ h) (-a) = -fiberMean hq (centered Θ h) a
  zero_mean : fiberMean hq (centered Θ h) 0 = 0
  support_zero_fiber : ∀ x, fiberResidual hq (centered Θ h) x ≠ 0 → reduction hq x = 0
  sum_zero : (∑ x : ZMod p, fiberResidual hq (centered Θ h) x) = 0
  nonzero : fiberResidual hq (centered Θ h) ≠ 0

omit [NeZero q] [CharZero K] in
/-- Every active residual index is a multiple of the divisor period. -/
theorem Decomposition.dvd_of_residual_nonzero {hq : q ∣ p} {Θ : ZMod p → K} {h x : ZMod p}
    (hd : Decomposition hq Θ h) (hx : fiberResidual hq (centered Θ h) x ≠ 0) : q ∣ x.val :=
  (reduction_eq_zero_iff hq x).mp (hd.support_zero_fiber x hx)

/-- Confinement and the anchor congruence produce the mean-and-residual decomposition.
The means are computed over actual quotient fibers. -/
theorem leading_decomposition (hq : q ∣ p) (Θ : ZMod p → K) (w h : ZMod p)
    (reflection : ∀ x, Θ (w + h - x) = -Θ x)
    (anchor : reduction hq w = reduction hq h)
    (confined : ∀ x, Θ (x + q) ≠ Θ x → reduction hq x = reduction hq h)
    (not_periodic : ¬ PitchPeriod Θ q) : Decomposition hq Θ h := by
  have hp (x : ZMod p) (hx : reduction hq x ≠ 0) : centered Θ h (x + q) = centered Θ h x := by
    simp only [centered, ← add_assoc]
    by_contra hn
    have he := confined (h + x) hn
    rw [map_add] at he
    exact hx (add_left_cancel (he.trans (add_zero _).symm))
  have hc : reduction hq (w - h) = 0 := by rw [map_sub, anchor, sub_self]
  have href (x : ZMod p) : centered Θ h (w - h - x) = -centered Θ h x := by
    simpa only [centered, show h + (w - h - x) = w + h - (h + x) by abel] using reflection (h + x)
  have ho := fiberMean_odd hq hc href
  refine ⟨fun x ↦ ?_, ho, ?_, fun x hx ↦ ?_, fiberResidual_sum hq _, fiberResidual_ne_zero hq ?_⟩
  · simp [centered, fiberResidual]
  · exact CharZero.eq_neg_self_iff.mp (by simpa only [neg_zero] using ho 0)
  · by_contra hn
    have he := fiberMean_eq_of_period hq (centered Θ h)
      (fun y hy ↦ hp y (hy.symm ▸ hn)) (x := x) rfl
    exact hx (by rw [fiberResidual, he, sub_self])
  · intro he
    apply not_periodic
    intro x
    have hm := he (x - h)
    simpa only [centered, ← add_assoc, show h + (x - h) = x by abel] using hm

/-- Folding the full convolution along the fibers gives the quotient convolution with
the descended periodic list and the fiber mean, times the common fiber size. -/
theorem convolution_fold (hq : q ∣ p) {β : ZMod p → K} (period : PitchPeriod β q)
    (f : ZMod p → K) (y : ZMod p) :
    cyclicConvolution β f y =
      (↑(p / q) : K) * cyclicConvolution (periodicDescent β) (fiberMean hq f) (reduction hq y) := by
  calc
    _ = ∑ a : ZMod q, fiberSum hq (fun x ↦ β (y - x) * f x) a :=
      (sum_fiberSum hq _).symm
    _ = ∑ a : ZMod q, periodicDescent β (reduction hq y - a) * fiberSum hq f a := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [fiberSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [← periodicDescent_apply hq period (y - x), map_sub, (mem_fiber hq).mp hx]
    _ = _ := by
      simp only [cyclicConvolution, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_fiberMean hq f a, mul_left_comm]

/-- Vanishing full convolution implies vanishing convolution of the centered mean on the
divisor cycle with the descended periodic list. -/
theorem leading_mean_convolution_zero (hq : q ∣ p) {Θ β : ZMod p → K} (h : ZMod p)
    (period : PitchPeriod β q) (full : cyclicConvolution β Θ = 0) :
    cyclicConvolution (periodicDescent β) (fiberMean hq (centered Θ h)) = 0 := by
  have hfull : cyclicConvolution β (centered Θ h) = 0 := by
    have he : centered Θ h = fun x ↦ Θ (x + h) := by
      funext x
      simp only [centered, add_comm h]
    rw [he]
    exact translate_convolution_kernel β Θ h full
  funext a
  obtain ⟨y, rfl⟩ := reduction_surjective hq a
  have he := convolution_fold hq period (centered Θ h) y
  rw [hfull, Pi.zero_apply] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (fiber_count_ne_zero hq)

/-- `eq:exceptional`, with the vanishing full convolution as the remaining input
from the cost-zero equation. -/
theorem exceptional_decomposition (hq : q ∣ p) {Θ β : ZMod p → K} (w h : ZMod p)
    (reflection : ∀ x, Θ (w + h - x) = -Θ x)
    (anchor : reduction hq w = reduction hq h)
    (confined : ∀ x, Θ (x + q) ≠ Θ x → reduction hq x = reduction hq h)
    (not_periodic : ¬ PitchPeriod Θ q) (period : PitchPeriod β q)
    (full : cyclicConvolution β Θ = 0) :
    Decomposition hq Θ h ∧
      cyclicConvolution (periodicDescent β) (fiberMean hq (centered Θ h)) = 0 :=
  ⟨leading_decomposition hq Θ w h reflection anchor confined not_periodic,
    leading_mean_convolution_zero hq h period full⟩

end LeadingAverages
end SkewRestorationTensor
