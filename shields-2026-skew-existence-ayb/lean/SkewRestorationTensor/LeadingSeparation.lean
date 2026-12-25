/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/LeadingSeparation.lean (cited tensor)
import SkewRestorationTensor.CyclicSigns
import SkewRestorationTensor.LeadingAverages
import SkewRestorationTensor.LeadingResidual

/-!
# Separation of the leading shifts

Combines `lem:translation` with least-period extraction to prove the period clause of
`lem:leading` in `sec:leading`.
-/

namespace SkewRestorationTensor

open CyclicSigns LeadingAverages

variable {K : Type*} [Field K] [CharZero K]

/-- Separation yields a proper divisor that is the least period of one leading list but not a
period of the other. This is the period clause of `lem:leading`, before determining the residual
list. -/
theorem cyclic_leading_least_period {n w h b : ℕ} [NeZero n] {Θ β : ZMod n → K}
    (leading : LeadingEquation Θ β h b)
    (hΘref : ∀ i, Θ ((w : ZMod n) + h - i) = -Θ i)
    (hβref : ∀ i, β ((w : ZMod n) + b - i) = -β i)
    (hΘ : (Function.support Θ).Nonempty) (hβ : (Function.support β).Nonempty)
    (hΘzero : ∀ x : ℕ, x < h → Θ x = 0) (hβzero : ∀ x : ℕ, x < b → β x = 0) :
    ∃ q, q ∣ n ∧ 1 < q ∧ q < n ∧
      ((PitchPeriod β q ∧ ¬ PitchPeriod Θ q ∧ (∀ m, PitchPeriod β m → q ∣ m)) ∨
        (PitchPeriod Θ q ∧ ¬ PitchPeriod β q ∧ (∀ m, PitchPeriod Θ m → q ∣ m))) := by
  have nonconstant {f : ZMod n → K} {c : ZMod n} (hf : (Function.support f).Nonempty)
      (hRef : ∀ x, f (c - x) = -f x) : ∃ x y, f x ≠ f y := by
    obtain ⟨x, hx⟩ := hf
    refine ⟨c - x, x, ?_⟩
    rw [hRef x]
    exact fun he => hx (CharZero.neg_eq_self_iff.mp he)
  obtain ⟨H, hH, ⟨hΘP, hβP⟩ | ⟨hβP, hΘP⟩⟩ :=
    cyclic_translation_separation leading hΘref hβref hΘ hβ hΘzero hβzero
  · obtain ⟨q, hd, hq, hl, hP, hn, hmin⟩ :=
      exists_least_proper_pitch_period (nonconstant hΘ hΘref) hH hΘP hβP
    exact ⟨q, hd, hq, hl, Or.inr ⟨hP, hn, hmin⟩⟩
  · obtain ⟨q, hd, hq, hl, hP, hn, hmin⟩ :=
      exists_least_proper_pitch_period (nonconstant hβ hβref) hH hβP hΘP
    exact ⟨q, hd, hq, hl, Or.inl ⟨hP, hn, hmin⟩⟩

open scoped BigOperators in
private theorem sum_of_negatively_reflected_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → K) (c : G) (h : ∀ x, f (c - x) = -f x) : ∑ x, f x = 0 := by
  classical
  have e := Equiv.sum_comp (Equiv.subLeft c) f
  change (∑ x, f (c - x)) = ∑ x, f x at e
  simp only [h, Finset.sum_neg_distrib] at e
  linear_combination -e / 2

/-- Leading shifts can move only in the exceptional residue, the two anchors agree there, and
the full convolution vanishes. The orientation is the one in which `β` has period `q`. -/
theorem leading_residual_support_and_convolution {p q h b w : ℕ} [NeZero p]
    (hq : q ∣ p) {Θ β : ZMod p → K} (leading : LeadingEquation Θ β h b)
    (hΘ : ∀ i, Θ ((w : ZMod p) + h - i) = -Θ i)
    (hβ : ∀ i, β ((w : ZMod p) + b - i) = -β i)
    (period : PitchPeriod β q) (least : ∀ m, PitchPeriod β m → q ∣ m)
    (notPeriodic : ¬ PitchPeriod Θ q) :
    let reduce := ZMod.castHom hq (ZMod q)
    reduce w = reduce h ∧
      (∀ i, reduce i ≠ reduce h → Θ (i + q) = Θ i) ∧ cyclicConvolution β Θ = 0 := by
  have cyclic : CostZeroCyclic Θ β ((w : ZMod p) + h + b) := by
    intro i j
    dsimp only
    have hr : (w : ZMod p) + h + b - i - j = (w : ZMod p) + h - (i + j - b) := by abel
    have hs : (w : ZMod p) + h + b - i - j = (w : ZMod p) + b - (i + j - h) := by abel
    rw [show Θ ((w : ZMod p) + h + b - i - j) = -Θ (i + j - b) by rw [hr, hΘ],
      show β ((w : ZMod p) + h + b - i - j) = -β (i + j - h) by rw [hs, hβ]]
    linear_combination leading i j
  refine ⟨leading_anchor_cast hq Θ β w h b period least hβ hΘ cyclic notPeriodic, ?_, ?_⟩
  · intro i hi
    by_contra hm
    exact hi (leading_exceptional_cast hq Θ β w h b period least hβ cyclic i hm)
  · exact cost_zero_convolution_vanish Θ β _ (sum_of_negatively_reflected_eq_zero _ _ hΘ)
      (sum_of_negatively_reflected_eq_zero _ _ hβ) cyclic

/-- The period, anchor, decomposition, and quotient convolution of the two leading lists
in a chosen orientation of `lem:leading`. -/
def ExceptionalLeadingData {p : ℕ} [NeZero p] (Θ β : ZMod p → K) (w h : ZMod p) : Prop :=
  ∃ (q : ℕ) (hq : q ∣ p) (hq1 : 1 < q),
    letI : NeZero q := ⟨by omega⟩
    q < p ∧ PitchPeriod β q ∧ (∀ m, PitchPeriod β m → q ∣ m) ∧ ¬ PitchPeriod Θ q ∧
      reduction hq w = reduction hq h ∧ Decomposition hq Θ h ∧
      cyclicConvolution (periodicDescent β) (fiberMean hq (centered Θ h)) = 0

private theorem exceptional_leading_data_of_period {p q h b w : ℕ} [NeZero p]
    (hq : q ∣ p) (hq1 : 1 < q) (hq' : q < p) {Θ β : ZMod p → K}
    (leading : LeadingEquation Θ β h b)
    (hΘ : ∀ i, Θ ((w : ZMod p) + h - i) = -Θ i)
    (hβ : ∀ i, β ((w : ZMod p) + b - i) = -β i)
    (period : PitchPeriod β q) (least : ∀ m, PitchPeriod β m → q ∣ m)
    (notPeriodic : ¬ PitchPeriod Θ q) : ExceptionalLeadingData Θ β w h := by
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨ha, hc, hv⟩ :=
    leading_residual_support_and_convolution hq leading hΘ hβ period least notPeriodic
  have conf (x : ZMod p) (hx : Θ (x + q) ≠ Θ x) : reduction hq x = reduction hq h := by
    by_contra he
    exact hx (hc x he)
  have hd := exceptional_decomposition hq (w : ZMod p) (h : ZMod p) hΘ ha conf notPeriodic period hv
  exact ⟨q, hq, hq1, hq', period, least, notPeriodic, ha, hd.1, hd.2⟩

/-- `lem:leading`: in one of the two readings, the second list has its least proper period and
the first list has the exceptional mean-and-residual decomposition. -/
theorem cyclic_exceptional_leading_data {p w h b : ℕ} [NeZero p] {Θ β : ZMod p → K}
    (leading : LeadingEquation Θ β h b)
    (hΘref : ∀ i, Θ ((w : ZMod p) + h - i) = -Θ i)
    (hβref : ∀ i, β ((w : ZMod p) + b - i) = -β i)
    (hΘ : (Function.support Θ).Nonempty) (hβ : (Function.support β).Nonempty)
    (hΘzero : ∀ x : ℕ, x < h → Θ x = 0) (hβzero : ∀ x : ℕ, x < b → β x = 0) :
    ExceptionalLeadingData Θ β w h ∨ ExceptionalLeadingData β Θ w b := by
  obtain ⟨q, hq, hq1, hq', ⟨hP, hn, hmin⟩ | ⟨hP, hn, hmin⟩⟩ :=
    cyclic_leading_least_period leading hΘref hβref hΘ hβ hΘzero hβzero
  · exact Or.inl (exceptional_leading_data_of_period hq hq1 hq' leading hΘref hβref hP hmin hn)
  · have swapped : LeadingEquation β Θ b h := fun i j => by linear_combination leading i j
    exact Or.inr (exceptional_leading_data_of_period hq hq1 hq' swapped hβref hΘref hP hmin hn)

end SkewRestorationTensor
