/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CyclicMeasurement.lean (cited tensor)
import SkewRestorationTensor.PrivateLiftIndependence
import SkewRestorationTensor.ShiftContraction

/-!
# The physical measurements of the first lift family

The top direct cost in `eq:cyclic` is the fresh term of `eq:common`. Once the leading partner
factors through the residues, the actual mixed response at fitting columns supplies the raw
pulse equations for the first family of `lem:private`.
-/

namespace SkewRestorationTensor

open ShiftContraction PrivateLiftIndependence
open scoped BigOperators

variable {K : Type*} [Field K] {p g N w : ℕ}

/-- The fresh direct cost is split off from the lower-cost terms in the cyclic family. -/
def cyclicMeasurementData (F G : ℕ → ZMod p → K) (μ : ℕ → ZMod g → K)
    (β : ZMod g → K) (A : ℕ) : MeanData (ZMod p) (ZMod g) K where
  fresh := F A
  beta := β
  direct := F
  mean := μ
  partner := fun u => G (A - u)
  count := A
  sign := -1

/-- The raw measured expression is the full cyclic cost coefficient, including the fresh term. -/
theorem common_eq_cyclicContraction (π : ZMod p →+ ZMod g) (F G : ℕ → ZMod p → K)
    (μ : ℕ → ZMod g → K) (β : ZMod g → K) (A : ℕ)
    (hβ : ∀ x, G 0 x = β (π x)) (i j k : ZMod p) :
    common (cyclicMeasurementData F G μ β A) π i j k = cyclicContraction F G A i j k := by
  unfold cyclicContraction
  rw [Finset.sum_range_succ, Nat.sub_self, hβ i, hβ j, hβ k]
  have hs : (∑ u ∈ Finset.range A,
      ((F u j - (-1 : K) * F u k) * G (A - u) i + (F u i + F u k) * G (A - u) j -
        (-1 : K) * (F u i + F u j) * G (A - u) k)) =
      ∑ u ∈ Finset.range A, (F u i * (G (A - u) j + G (A - u) k) +
        F u j * (G (A - u) k + G (A - u) i) + F u k * (G (A - u) i + G (A - u) j)) := by
    apply Finset.sum_congr rfl
    intro u _
    ring
  simp only [common, cyclicMeasurementData, hs]
  ring

/-- Physical mixed responses of a cyclic family give all the measured lifts used by
`first_family_lift_independence`. The pulse set and all of its coefficient fits are explicit. -/
theorem measured_cyclic_of_mixedAt [NeZero p] {Z B : Block K N}
    (π : ZMod p →+ ZMod g) (grid : ZMod g) (I : Set (ZMod p))
    (hZ : StripRules Z p w) (hB : StripRules B p w) (hN : N = 2 * p + w) (hw : w < p)
    {h b : ℤ} (leadZ : ReachBound Z p h) (leadB : ReachBound B p b)
    (hZneg : AntidiagonalSign Z (-1)) (hBneg : AntidiagonalSign B (-1))
    (μ : ℕ → ZMod g → K) (β : ZMod g → K) (A : ℕ)
    (hβ : ∀ x, costList B p b 0 x = β (π x))
    (hfitZ : ∀ a ≤ A, ReachFits p w (h - a)) (hfitB : ∀ a ≤ A, ReachFits p w (b - a))
    (fitting : ∀ i ∈ I, ∀ j : ZMod p, (i.val : ℤ) + j.val - h - b + A ≤ N)
    (mixed : ∀ i ∈ I, ∀ j : ZMod p, MixedAt Z B i.val j.val) :
    Measured π grid ((w : ZMod p) + (h : ZMod p) + (b : ZMod p) - A) I
      (common (cyclicMeasurementData (costList Z p h) (costList B p b) μ β A) π) := by
  intro i hi j j' _ _
  have hraw (u : ZMod p) :
      common (cyclicMeasurementData (costList Z p h) (costList B p b) μ β A) π i u
        ((w : ZMod p) + (h : ZMod p) + (b : ZMod p) - A - i - u) = 0 := by
    have hiN : i.val ≤ N := by have := i.val_lt; omega
    have huN : u.val ≤ N := by have := u.val_lt; omega
    have he := cyclic_coefficient hZ hB hN hw leadZ leadB hZneg hBneg hiN huN A
      (fitting i hi u) hfitZ hfitB (mixed i hi u)
    rw [common_eq_cyclicContraction π _ _ μ β A hβ]
    simpa only [thirdPhase, ZMod.natCast_zmod_val] using he
  rw [hraw, hraw]

end SkewRestorationTensor
