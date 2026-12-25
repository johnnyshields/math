/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForcePostColumn
import SkewExistenceAyb.DescLoad.PriorReads

/-! # Physical reads at the strict first post

The two retained increments are read at their own actual cycle positions. The
first discrepancy of a real cap is primitive; the post weight has a nonzero
physical denominator on the strict first-post branch. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn SkewExistenceAyb.ClosingInternal
  SkewExistenceAyb.Coefficient
open PowerSeries (coeff)
open SkewExistenceAyb.Slab

variable {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}

/-- Exact two increments in the strict first-post equation, on their own fitted
physical cycle representatives. No relative address is interpreted outside the span. -/
theorem first_post_profile_reads {Y : ℕ → ℕ → HField} {B C E p T : ℕ} [NeZero B]
    (per : PeriodicBelow Y N B C E) (eB : E < B) (long : 3 * B ≤ N)
    (cN : T - p < B) (cp : 0 < T - p)
    (h : ZMod B) (hpos : 0 < h.val + E) (hpN : h.val + E ≤ N)
    (hcN : h.val + (T - p) ≤ N)
    (crossRep : ℕ) (crossPhase : (crossRep : ZMod B) = h + p)
    (crosspos : 0 < crossRep + E) (crossN : crossRep + E ≤ N)
    (crossOut : crossRep + (T - p) ≤ N)
    (regularP : ¬(T - p = B - (C - E) ∧ h = ((C - E : ℕ) : ZMod B)))
    (regularP' : ¬(T - p = B - (C - E) ∧ h + p = ((C - E : ℕ) : ZMod B))) :
    columnProfile Y B E (T - p) (h + p) - columnProfile Y B E (T - p) h =
      Y (crossRep + (T - p)) (crossRep + E) - Y (h.val + (T - p)) (h.val + E) ∧
    columnProfile Y B E 0 (h + T) - columnProfile Y B E 0 h =
      Y (B + (h + T).val) (B + (h + T).val + E) - Y (B + h.val) (B + h.val + E) := by
  constructor
  · have base : (h.val : ZMod B) = h := ZMod.natCast_zmod_val h
    have ep := columnProfile_natCast (b := B) per eB long cp cN crosspos crossOut crossN (by
      simpa only [crossPhase] using regularP')
    have e0 := columnProfile_natCast (b := B) per eB long cp cN hpos hcN hpN (by
      simpa only [base] using regularP)
    rw [crossPhase] at ep
    rw [base] at e0
    rw [ep, e0]
  · rfl

/-- On an actual coequal pair, the two retained list increments are the stated
differences of four and four physical kernel entries at the fitted representatives. -/
theorem first_post_facing_reads {F G : Diagram} {B C E p T : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B C E)
    (eB : E < B) (long : 3 * B ≤ N) (cN : T - p < B) (cp : 0 < T - p)
    (h : ZMod B) (hpos : 0 < h.val + E) (hpN : h.val + E ≤ N)
    (hcN : h.val + (T - p) ≤ N)
    (crossRep : ℕ) (crossPhase : (crossRep : ZMod B) = h + p)
    (crosspos : 0 < crossRep + E) (crossN : crossRep + E ≤ N)
    (crossOut : crossRep + (T - p) ≤ N)
    (regularP : ¬(T - p = B - (C - E) ∧ h = ((C - E : ℕ) : ZMod B)))
    (regularP' : ¬(T - p = B - (C - E) ∧ h + p = ((C - E : ℕ) : ZMod B))) :
    columnProfile (facingY H) B E (T - p) (h + p) -
        columnProfile (facingY H) B E (T - p) h =
      (kernelEntry H.right H.span_right (crossRep + (T - p)) (crossRep + E) -
        kernelEntry H.left H.span_left (crossRep + (T - p)) (crossRep + E)) -
      (kernelEntry H.right H.span_right (h.val + (T - p)) (h.val + E) -
        kernelEntry H.left H.span_left (h.val + (T - p)) (h.val + E)) ∧
    columnProfile (facingY H) B E 0 (h + T) - columnProfile (facingY H) B E 0 h =
      (kernelEntry H.right H.span_right (B + (h + T).val) (B + (h + T).val + E) -
        kernelEntry H.left H.span_left (B + (h + T).val) (B + (h + T).val + E)) -
      (kernelEntry H.right H.span_right (B + h.val) (B + h.val + E) -
        kernelEntry H.left H.span_left (B + h.val) (B + h.val + E)) := by
  have reads := first_post_profile_reads (N := N) per eB long cN cp h hpos hpN hcN
    crossRep crossPhase crosspos crossN crossOut regularP regularP'
  simpa only [facingY] using reads

/-- The precise nonzero scale read from the two actual first-post weights. The
test itself fixes the field-valued ratio of the two physical increments. It is
not asserted rational. -/
theorem strict_post_actual_normalization {G G' C p T : ℕ} (col : Fin (C + 1))
    (cross post : HField)
    (postNe : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col T ≠ 0)
    (equation :
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p -
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p) * cross +
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col T * post = 0) :
    post = -((columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p -
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p) /
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col T) * cross := by
  apply (mul_left_cancel₀ postNe)
  field_simp [postNe]
  linear_combination equation

/-- Two independently fitted physical cap pairs produce the required primitive
increment differences from their real first inputs, including nonvanishing. -/
theorem two_actual_cap_first_discrepancies {P Q U V : Diagram} {H H' l m : ℕ}
    (hP : IsConnectedSkew P) (hQ : IsConnectedSkew Q)
    (hU : IsConnectedSkew U) (hV : IsConnectedSkew V)
    (sP : span P = H) (sQ : span Q = H) (sU : span U = H') (sV : span V = H')
    (lowPQ : ∀ i < l, uA hP i = uA hQ i) (lowUV : ∀ i < m, uA hU i = uA hV i)
    (nonzeroPQ : uA hP l ≠ uA hQ l) (nonzeroUV : uA hU m ≠ uA hV m) :
    GaussUnit (uA hQ l - uA hP l) ∧ GaussUnit (uA hV m - uA hU m) ∧
      uA hQ l - uA hP l ≠ 0 ∧ uA hV m - uA hU m ≠ 0 := by
  have a := gaussUnit_first_difference hP hQ (sP.trans sQ.symm) lowPQ nonzeroPQ
  have b := gaussUnit_first_difference hU hV (sU.trans sV.symm) lowUV nonzeroUV
  exact ⟨a, b, a.ne_zero, b.ne_zero⟩

/-- When that real normalized weight happens to be a rational multiple, two
genuine primitive cap discrepancies force the exact same/opposite-weight case.
Consequently no non-unit rational normalization can be asserted in this branch. -/
theorem primitive_caps_force_unit_weight (cross post : HField) (cUnit : GaussUnit cross)
    (pUnit : GaussUnit post) (q : ℚ)
    (measured : post = algebraMap ℚ HField q * cross) :
    q = 1 ∨ q = -1 :=
  GaussUnit.ratio_eq_one_or cUnit pUnit q measured

/-- Equivalently, an asserted non-unit rational ratio between the two actual
first-post weights contradicts the two genuine primitive first-discrepancy reads. -/
theorem strict_post_nonunit_weights_exclude_primitive_reads {G G' C p T : ℕ}
    (col : Fin (C + 1)) (cross post : HField) (cUnit : GaussUnit cross) (pUnit : GaussUnit post)
    (postNe : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col T ≠ 0)
    (equation :
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p -
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p) * cross +
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col T * post = 0)
    (q : ℚ) (q1 : q ≠ 1) (qneg : q ≠ -1)
    (normalization :
      -((columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p -
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p) /
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col T) = algebraMap ℚ HField q) :
    False := by
  have e := strict_post_actual_normalization (hX := hX) (hN := hN) col cross post postNe equation
  rw [normalization] at e
  rcases primitive_caps_force_unit_weight cross post cUnit pUnit q e with same | opposite
  · exact q1 same
  · exact qneg opposite

end SkewExistenceAyb.DescLoad
