/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/LeadingResidual.lean (cited tensor)
import SkewRestorationTensor.LeadingPeriod
import SkewRestorationTensor.LastPartner
import SkewRestorationTensor.CyclicConvolution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Leading residual support

The cost-zero cyclic identity confines the variation of the first list under a
period of the second list to one residue class.
-/

open scoped BigOperators

namespace SkewRestorationTensor

variable {G K : Type*} [AddCommGroup G] [Finite G] [Field K] [CharZero K]

/-- The cost-zero cyclic identity, with the third index determined by the total. -/
def CostZeroCyclic (Θ β : G → K) (t : G) : Prop :=
  ∀ i j, let k := t - i - j
    Θ i * (β j + β k) + Θ j * (β k + β i) + Θ k * (β i + β j) = 0

omit [Finite G] [CharZero K] in
/-- Subtracting the cyclic identity after shifting the first and third indices. -/
theorem cost_zero_shift_difference (Θ β : G → K) (t s : G)
    (period : ∀ x, β (x + s) = β x) (cyclic : CostZeroCyclic Θ β t) :
    ∀ i j, let k := t - i - j
      (Θ (i + s) - Θ i) * (β j + β k) +
        (Θ (k - s) - Θ k) * (β i + β j) = 0 := by
  intro i j
  dsimp only
  have period_neg : ∀ x, β (x - s) = β x := by
    intro x
    have h := period (x - s)
    simpa using h.symm
  have h₁ := cyclic i j
  have h₂ := cyclic (i + s) j
  dsimp only at h₁ h₂
  have he : t - (i + s) - j = (t - i - j) - s := by abel
  rw [he, period (i), period_neg (t - i - j)] at h₂
  linear_combination h₂ - h₁

/-- On a finite shift orbit, the second term of the difference identity disappears. -/
theorem cost_zero_shift_product (Θ β : G → K) (t s : G)
    (period : ∀ x, β (x + s) = β x) (cyclic : CostZeroCyclic Θ β t) :
    ∀ i j, (Θ (i + s) - Θ i) * (β j + β (t - i - j)) = 0 := by
  intro i j
  let V : G → K := fun k => (β i + β (t - i - k)) * Θ k
  have hβk : ∀ k, β (t - i - (k + s)) = β (t - i - k) := by
    intro k
    have he : t - i - (k + s) = (t - i - k) - s := by abel
    rw [he]
    have hh := period ((t - i - k) - s)
    simpa using hh.symm
  have hdiff : ∀ k, V (k + s) - V (k + s + s) = V k - V (k + s) := by
    intro k
    let j' := t - i - k - s
    have h₁ := cost_zero_shift_difference Θ β t s period cyclic i j'
    have h₂ := cost_zero_shift_difference Θ β t s period cyclic i (j' - s)
    dsimp only at h₁ h₂
    have hj : β (j' - s) = β j' := by
      have hh := period (j' - s)
      simpa using hh.symm
    have hj' : β j' = β (t - i - k) := by
      dsimp [j']
      have hh := period ((t - i - k) - s)
      simpa using hh.symm
    have hk₁ : t - i - j' = k + s := by dsimp [j']; abel
    have hk₂ : t - i - (j' - s) = k + s + s := by dsimp [j']; abel
    rw [hj, hj', hk₂, period (k + s)] at h₂
    rw [hj', hk₁] at h₁
    simp only [add_sub_cancel_right] at h₁ h₂
    dsimp only [V]
    rw [hβk k, hβk (k + s), hβk k]
    linear_combination h₂ - h₁
  have hz := difference_eq_zero_of_shift_invariant V s hdiff (t - i - j - s)
  have hmain := cost_zero_shift_difference Θ β t s period cyclic i j
  dsimp only at hmain
  dsimp [V] at hz
  have he : t - i - j - s + s = t - i - j := by abel
  have heβ : t - i - (t - i - j - s) = j + s := by abel
  have heβ' : t - i - (t - i - j) = j := by abel
  rw [he, heβ, period j, heβ'] at hz
  linear_combination hmain - hz

/-- A moving entry of the first list gives a period of the second list,
measured from the exceptional anchor. -/
theorem moving_index_gives_beta_period (Θ β : G → K) (w h b s i : G)
    (period : ∀ x, β (x + s) = β x)
    (reflection : ∀ x, β (w + b - x) = -β x)
    (cyclic : CostZeroCyclic Θ β (w + h + b))
    (moving : Θ (i + s) ≠ Θ i) :
    ∀ j, β (j + (i - h)) = β j := by
  intro j
  have hd : Θ (i + s) - Θ i ≠ 0 := sub_ne_zero.mpr moving
  have hp := cost_zero_shift_product Θ β (w + h + b) s period cyclic i j
  have hz := (mul_eq_zero.mp hp).resolve_left hd
  have hr := reflection (w + h + b - i - j)
  have he : w + b - (w + h + b - i - j) = j + (i - h) := by abel
  rw [he] at hr
  linear_combination hr - hz

/-- Negative reflection of both lists sends the exceptional class to the
reflected anchor class, so their difference is also a period of the second list. -/
theorem anchors_difference_is_beta_period (Θ β : G → K) (w h b s : G)
    (period : ∀ x, β (x + s) = β x)
    (reflectionβ : ∀ x, β (w + b - x) = -β x)
    (reflectionΘ : ∀ x, Θ (w + h - x) = -Θ x)
    (cyclic : CostZeroCyclic Θ β (w + h + b))
    (moving : ∃ i, Θ (i + s) ≠ Θ i) :
    ∀ j, β (j + (w - h)) = β j := by
  obtain ⟨i, hi⟩ := moving
  let i' := w + h - i - s
  have hmove' : Θ (i' + s) ≠ Θ i' := by
    have h1 := reflectionΘ i
    have h2 := reflectionΘ (i + s)
    have he1 : i' + s = w + h - i := by dsimp [i']; abel
    have he2 : i' = w + h - (i + s) := by dsimp [i']; abel
    rw [he1, he2, h1, h2]
    intro heq
    apply hi
    exact (neg_inj.mp heq).symm
  have hpi := moving_index_gives_beta_period Θ β w h b s i period reflectionβ cyclic hi
  have hpj := moving_index_gives_beta_period Θ β w h b s i' period reflectionβ cyclic hmove'
  intro j
  have he : w - h = (i - h) + (i' - h) + s := by dsimp [i']; abel
  rw [he, ← add_assoc, ← add_assoc, period, hpj, hpi]

omit [Field K] [CharZero K] in
/-- A period on the pitch cycle is divisible by the least positive period,
even when it is specified as an element of the cycle. -/
theorem period_val_dvd {p q : ℕ} [NeZero p] (β : ZMod p → K) (t : ZMod p)
    (least : ∀ m, PitchPeriod β m → q ∣ m)
    (period : ∀ x, β (x + t) = β x) :
    q ∣ t.val := by
  apply least
  intro x
  simpa only [ZMod.natCast_zmod_val] using period x

/-- The moving entry and its reflected anchor agree modulo the least period. -/
theorem leading_exceptional_class {p q : ℕ} [NeZero p]
    (Θ β : ZMod p → K) (w h b : ZMod p)
    (period : PitchPeriod β q)
    (least : ∀ m, PitchPeriod β m → q ∣ m)
    (reflectionβ : ∀ x, β (w + b - x) = -β x)
    (cyclic : CostZeroCyclic Θ β (w + h + b))
    (i : ZMod p) (moving : Θ (i + q) ≠ Θ i) :
    q ∣ (i - h).val := by
  apply period_val_dvd β (i - h) least
  exact moving_index_gives_beta_period Θ β w h b q i period reflectionβ cyclic moving

/-- Reflection of a moving entry forces the two anchors to agree modulo the
least period. -/
theorem leading_anchor_congruence {p q : ℕ} [NeZero p]
    (Θ β : ZMod p → K) (w h b : ZMod p)
    (period : PitchPeriod β q)
    (least : ∀ m, PitchPeriod β m → q ∣ m)
    (reflectionβ : ∀ x, β (w + b - x) = -β x)
    (reflectionΘ : ∀ x, Θ (w + h - x) = -Θ x)
    (cyclic : CostZeroCyclic Θ β (w + h + b))
    (not_periodic : ¬ PitchPeriod Θ q) :
    q ∣ (w - h).val := by
  apply period_val_dvd β (w - h) least
  have moving : ∃ i, Θ (i + q) ≠ Θ i := by
    simpa [PitchPeriod] using not_periodic
  exact anchors_difference_is_beta_period Θ β w h b q period reflectionβ reflectionΘ cyclic moving

/-- Divisibility of a difference's representative is equality after reduction
to a divisor cycle. -/
theorem pitch_class_eq_of_dvd_val {p q : ℕ} [NeZero p] (hq : q ∣ p)
    (x y : ZMod p) (h : q ∣ (x - y).val) :
    ZMod.castHom hq (ZMod q) x = ZMod.castHom hq (ZMod q) y := by
  have hz : ZMod.castHom hq (ZMod q) (x - y) = 0 := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    exact (ZMod.natCast_eq_zero_iff _ _).2 h
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

/-- A moving entry lies in the exceptional class in the divisor cycle. -/
theorem leading_exceptional_cast {p q : ℕ} [NeZero p] (hq : q ∣ p)
    (Θ β : ZMod p → K) (w h b : ZMod p)
    (period : PitchPeriod β q)
    (least : ∀ m, PitchPeriod β m → q ∣ m)
    (reflectionβ : ∀ x, β (w + b - x) = -β x)
    (cyclic : CostZeroCyclic Θ β (w + h + b))
    (i : ZMod p) (moving : Θ (i + q) ≠ Θ i) :
    ZMod.castHom hq (ZMod q) i = ZMod.castHom hq (ZMod q) h :=
  pitch_class_eq_of_dvd_val hq i h
    (leading_exceptional_class Θ β w h b period least reflectionβ cyclic i moving)

/-- The two anchors agree in the divisor cycle. -/
theorem leading_anchor_cast {p q : ℕ} [NeZero p] (hq : q ∣ p)
    (Θ β : ZMod p → K) (w h b : ZMod p)
    (period : PitchPeriod β q)
    (least : ∀ m, PitchPeriod β m → q ∣ m)
    (reflectionβ : ∀ x, β (w + b - x) = -β x)
    (reflectionΘ : ∀ x, Θ (w + h - x) = -Θ x)
    (cyclic : CostZeroCyclic Θ β (w + h + b))
    (not_periodic : ¬ PitchPeriod Θ q) :
    ZMod.castHom hq (ZMod q) w = ZMod.castHom hq (ZMod q) h :=
  pitch_class_eq_of_dvd_val hq w h
    (leading_anchor_congruence Θ β w h b period least reflectionβ reflectionΘ cyclic not_periodic)

omit [Finite G] in
/-- The cost-zero cyclic identity and zero sums annihilate the full convolution. -/
theorem cost_zero_convolution_vanish [Fintype G] (Θ β : G → K) (t : G)
    (sumΘ : ∑ x : G, Θ x = 0) (sumβ : ∑ x : G, β x = 0)
    (cyclic : CostZeroCyclic Θ β t) :
    cyclicConvolution β Θ = 0 := by
  classical
  funext u
  have hΘ : (∑ i : G, Θ (u - i)) = 0 := by
    calc
      _ = ∑ i : G, Θ i := Equiv.sum_comp (Equiv.subLeft u) Θ
      _ = 0 := sumΘ
  have hβ : (∑ i : G, β (u - i)) = 0 := by
    calc
      _ = ∑ i : G, β i := Equiv.sum_comp (Equiv.subLeft u) β
      _ = 0 := sumβ
  have hs : (∑ i : G, Θ (u - i) * β i) = ∑ i : G, Θ i * β (u - i) := by
    simpa using Equiv.sum_comp (Equiv.subLeft u) (fun i => Θ i * β (u - i))
  have heach : ∀ i, Θ i * β (u - i) + Θ (u - i) * β i +
      (Θ i + Θ (u - i)) * β (t - u) +
      Θ (t - u) * (β i + β (u - i)) = 0 := by
    intro i
    have hc := cyclic i (u - i)
    dsimp only at hc
    have hk : t - i - (u - i) = t - u := by abel
    rw [hk] at hc
    linear_combination hc
  have hsum : (∑ i : G, (Θ i * β (u - i) + Θ (u - i) * β i +
      (Θ i + Θ (u - i)) * β (t - u) +
      Θ (t - u) * (β i + β (u - i)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact heach i
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  rw [sumΘ, hΘ, sumβ, hβ, hs] at hsum
  simp only [zero_mul, mul_zero, add_zero] at hsum
  have hz : (∑ i : G, Θ i * β (u - i)) = 0 := by
    have htwo : (2 : K) ≠ 0 := by exact_mod_cast (show (2 : ℕ) ≠ 0 by decide)
    apply (mul_eq_zero.mp (show (2 : K) * (∑ i : G, Θ i * β (u - i)) = 0 by
      linear_combination hsum)).resolve_left htwo
  change (∑ i : G, β (u - i) * Θ i) = 0
  simpa only [mul_comm] using hz

omit [CharZero K] in
/-- The signed induction forces equality of the fresh coefficients on lifts
outside the exceptional phase (`lem:propagation`). -/
theorem fresh_coefficients_eq_off_exceptional {q : ℕ} [NeZero q] [IsFormallyReal K] {J : Type*}
    (S : Finset J) (β : ZMod q → K) (f : J → ZMod q → K) (scale : J → K)
    (u v : J → ZMod q) (center phase : ZMod q) (a a' : K)
    (reflection : ∀ x, β (center - x) = -β x)
    (least : ∀ m, PitchPeriod β m → q ∣ m) (phase_ne : phase ≠ 0)
    (kernel : ∀ i ∈ S, cyclicConvolution β (f i) = 0)
    (identity : ∀ y, (a' - a) * (β y - β (y + phase)) +
      ∑ i ∈ S, scale i * (f i (y + u i) - f i (y + v i)) = 0) : a' = a := by
  have h := signed_induction_join S β f scale u v center 0 (-phase) (a' - a) reflection kernel
    (fun y => by simpa only [sub_zero, sub_neg_eq_add] using identity y)
  by_contra hn
  have hp (y : ZMod q) : β (y + phase) = β y := by
    have he := h.1 y
    rw [sub_zero, sub_neg_eq_add] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn))).symm
  obtain ⟨k, hk⟩ := period_val_dvd β phase least hp
  have hlt := phase.val_lt
  by_cases hz : k = 0
  · exact phase_ne ((ZMod.val_eq_zero phase).mp (by simp [hk, hz]))
  · have hle := Nat.mul_le_mul_left q (Nat.one_le_iff_ne_zero.mpr hz)
    rw [mul_one, ← hk] at hle
    omega

end SkewRestorationTensor
