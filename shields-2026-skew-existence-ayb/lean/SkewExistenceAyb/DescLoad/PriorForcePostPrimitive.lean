/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForcePostReads
import SkewExistenceAyb.LastCol.OneIncrease
import SkewExistenceAyb.Signal2.Units

/-! # Physical first-post cycle normalization

The one-increase column-sum average produces the integer `B / d - 1` and the
actual measured column ratio. The latter is not discarded as if it were rational. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn SkewExistenceAyb.ClosingInternal
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Slab SkewExistenceAyb.LastCol

variable {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}

/-- The actual one-increase first-post test, directly from the ordered column
sums. At the chosen real lost representative the two increments and both
measured column weights are nonzero. The integer multiplier can equal one. -/
theorem physical_one_increase_normalization {G C B d c e : ℕ} [NeZero B]
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField)
    (lists : SlabLists B d c e Q) (succ : IsSucc c e Q d B) (dB : d < B) (cB : c < B)
    (A0 : 0 < c - c % d)
    (low : ∀ y, 0 < y → y < c - c % d →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0)
    (lead : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d) ≠ 0)
    (column : ∀ i, 0 < i → i < d → ∀ s : ZMod B, s + (i : ZMod B) ∉ Slab.H B d →
      (∀ l : ℕ, e < l → l + c % d < i → s ≠ -(l : ZMod B)) →
      closingSum Q (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col)
        (c - c % d + i) s = 0) :
    ∃ v l, 0 < v ∧ v < d ∧ e < l ∧ l + c % d < v ∧
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) ≠ 0 ∧
      Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B)) ≠ 0 ∧
      Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B)) ≠ 0 ∧
      Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B)) =
        (((B / d : ℕ) : HField) - 1) *
          (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) /
            columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d)) *
          (Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B))) ∧
      (2 ≤ B / d) ∧ (B / d = 2 ∨ 3 ≤ B / d) := by
  let w := columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
  obtain ⟨v, step⟩ := one_increase lists succ dB cB A0 low lead column
  obtain ⟨l, el, lv, moved⟩ := step.moves
  have v0 : 0 < v := by have := step.far; omega
  have inc := step.increment l el lv
  have move : Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B)) ≠ 0 :=
    sub_ne_zero.mpr moved
  have leadMove : Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B)) ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at inc
    exact move inc
  have d0 : 0 < d := by have := lists.e_lt; omega
  obtain ⟨m, hm⟩ := lists.d_dvd
  have m2 : 2 ≤ m := by
    by_contra no
    interval_cases m <;> simp_all
  have quotient : B / d = m := by rw [hm, Nat.mul_div_cancel_left _ d0]
  refine ⟨v, l, v0, step.lt_period, el, lv, step.top, move, leadMove, inc, ?_, ?_⟩
  · omega
  · omega

/-- For the physically averaged first-post equation, the actual field-valued
weight ratio is `(B/d−1)·(c_post/c_lead)`. The denominator and the leading
increment are nonzero; rationality of this product is a separate datum. -/
theorem physical_post_weight_factor {G C B d c v l : ℕ} [NeZero B]
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField)
    (lead : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d) ≠ 0)
    (post : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) ≠ 0)
    (inc0 : Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B)) ≠ 0)
    (equation :
      Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B)) =
        (((B / d : ℕ) : HField) - 1) *
          (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) /
            columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d)) *
          (Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B)))) :
    (Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B))) /
        (Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B))) =
      (((B / d : ℕ) : HField) - 1) *
        (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) /
          columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d)) ∧
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) /
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d) ≠ 0 := by
  constructor
  · rw [equation, mul_div_cancel_right₀ _ inc0]
  · exact div_ne_zero post lead

/-- In the real first-discrepancy cap reading, the measured column ratio is
itself a Gauss unit. If the two list increments are also independent primitive
first-cap differences, the averaged integer multiplier must be one. -/
theorem primitive_cycle_factor_forces_same_weight (m : ℕ) (eta cross post : HField)
    (etaUnit : GaussUnit eta) (crossUnit : GaussUnit cross)
    (postUnit : GaussUnit post)
    (equation : cross = (m : HField) * eta * post) : m = 1 := by
  have productUnit : GaussUnit (eta * post) := Signal2.gaussUnit_mul etaUnit postUnit
  have qeq : cross = algebraMap ℚ HField (m : ℚ) * (eta * post) := by
    push_cast
    simpa only [mul_assoc] using equation
  rcases GaussUnit.ratio_eq_one_or productUnit crossUnit (m : ℚ) qeq with same | opposite
  · exact_mod_cast same
  · have h : (0 : ℚ) ≤ m := Nat.cast_nonneg _
    linarith

/-- A physical two-row ending cap supplies the Gauss-unit property of its
measured ratio directly from its actual first input difference. -/
theorem measured_ratio_is_primitive_from_turned_cap {G C R : ℕ}
    (col : Fin (C + 1)) (fit : R < N)
    (lead₀ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN)
      G C col col.val ≠ 0)
    (lead₁ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN)
      G C col (col.val - R) ≠ 0)
    (E : Ending (uS (isConnectedSkew_rotate hX))
      (fun i => columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
        (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1) :
    GaussUnit (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col col.val /
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val - R)) := by
  obtain ⟨P, hP, spanP, _, low, value, nonzero⟩ :=
    turned_ending_companion (hX := hX) (hN := hN) col lead₀ lead₁ E
  obtain ⟨J, hJ, spanJ, padJ⟩ := exists_pad hP (L := span P + span (rotate X)) (by
    have h := SkewRestorationClock.Words.span_pos (isConnectedSkew_rotate hX)
    omega)
  obtain ⟨K, hK, spanK, padK⟩ := exists_pad (isConnectedSkew_rotate hX)
    (L := span P + span (rotate X)) (by
      have h := SkewRestorationClock.Words.span_pos hP
      omega)
  have rP : R < span P := by omega
  have rX : R < span (rotate X) := by rw [span_turn hN]; exact fit
  have primitive := gaussUnit_first_difference hK hJ (spanK.trans spanJ.symm) (l := R)
    (fun t ht => by rw [padK t (by omega), padJ t (by omega), low t ht]) ?_
  · rw [padK R rX, padJ R rP] at primitive
    rw [value] at primitive
    exact primitive
  · rw [padK R rX, padJ R rP]
    exact Ne.symm (sub_ne_zero.mp nonzero)

/-- A genuine cap reading of the measured ratio plus primitive readings of both
actual list increments forces the index-two same-weight case. This is conditional
on the physical cap/list identifications, not a rationality assumption on `eta`. -/
theorem primitive_physical_one_increase_index_two {G C B d c e : ℕ} [NeZero B]
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField)
    (lists : SlabLists B d c e Q) (succ : IsSucc c e Q d B) (dB : d < B) (cB : c < B)
    (A0 : 0 < c - c % d)
    (low : ∀ y, 0 < y → y < c - c % d →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0)
    (lead : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d) ≠ 0)
    (column : ∀ i, 0 < i → i < d → ∀ s : ZMod B, s + (i : ZMod B) ∉ Slab.H B d →
      (∀ l : ℕ, e < l → l + c % d < i → s ≠ -(l : ZMod B)) →
      closingSum Q (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col)
        (c - c % d + i) s = 0)
    (primitiveReads : ∀ v l, 0 < v → v < d → e < l → l + c % d < v →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) ≠ 0 →
      Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B)) ≠ 0 →
      GaussUnit (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) /
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d)) ∧
      GaussUnit (Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B))) ∧
      GaussUnit (Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B)))) :
    B / d = 2 := by
  obtain ⟨v, l, v0, vd, el, lv, post, moved, _, equation, two, _⟩ :=
    physical_one_increase_normalization (hX := hX) (hN := hN) col Q lists succ dB cB A0 low lead column
  have units := primitiveReads v l v0 vd el lv post moved
  have eq' :
      Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B)) =
        ((B / d - 1 : ℕ) : HField) *
          (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) /
            columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d)) *
          (Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B))) := by
    rw [Nat.cast_sub (by omega : 1 ≤ B / d), Nat.cast_one]
    exact equation
  have m := primitive_cycle_factor_forces_same_weight (B / d - 1) _ _ _
    units.1 units.2.1 units.2.2 eq'
  omega

end SkewExistenceAyb.DescLoad
