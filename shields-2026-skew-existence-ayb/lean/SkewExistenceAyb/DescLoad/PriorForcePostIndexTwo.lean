/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForcePostGaussLink

/-! # The index-two same-column physical test

The two bases are `A` and `B`, not `A` and `B-A`. Their fitted kernel reads
remain distinct from the true-date transposed row of the loss. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn SkewExistenceAyb.ClosingInternal
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Slab SkewExistenceAyb.LastCol

variable {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}

/-- The actual one-increase crossing increment, at its two genuine bases,
is a difference of individual coequal-kernel comparisons. All input and output
coordinates are fitted by `columnProfile_tested`. -/
theorem index_two_bottom_physical_reads {F G : Diagram} {B d c e v l : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (vB : v < B) (el : e < l) (lv : l < v) (room : l < c - c % d) :
    columnProfile (facingY H) B e v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) -
        columnProfile (facingY H) B e v (-(l : ZMod B)) =
      (kernelEntry H.right H.span_right (c - c % d + (v - l)) (c - c % d - (l - e)) -
        kernelEntry H.left H.span_left (c - c % d + (v - l)) (c - c % d - (l - e))) -
      (kernelEntry H.right H.span_right (B + (v - l)) (B - (l - e)) -
        kernelEntry H.left H.span_left (B + (v - l)) (B - (l - e))) := by
  have row : c - c % d + c % d = c := Nat.sub_add_cancel (Nat.mod_le _ _)
  have tested := columnProfile_tested (b := B) per ec cb eb long
    (A := c - c % d) (R := c % d) (g := v) (p := l - e) (k := v - l)
    row (by omega) vB (by omega) (by omega) (by omega)
  have atA : ((c - c % d : ℕ) : ZMod B) - ((l - e) + e : ℕ) =
      -(l : ZMod B) + ((c - c % d : ℕ) : ZMod B) := by
    rw [show l - e + e = l by omega]
    ring
  have atl : -(((l - e) + e : ℕ) : ZMod B) = -(l : ZMod B) := by
    rw [show l - e + e = l by omega]
  rw [atA, atl] at tested
  rw [tested.1, tested.2]
  rfl

/-- A physical two-row ending of the same turned column supplies the exact
measured cycle factor as a genuine cap's first input difference. -/
theorem index_two_eta_from_same_ending {G C B d c e v : ℕ} [NeZero B]
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField)
    (step : OneIncrease B d c e v Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col))
    (lead : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d) ≠ 0)
    (colDate : col.val = c - c % d + v)
    (E : Ending (uS (isConnectedSkew_rotate hX))
      (fun i => columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
        (col.val - (if i = 0 then 0 else v)))
      (fun i => if i = 0 then 0 else v) 0 1) :
    ∃ (P : Diagram) (hP : IsConnectedSkew P), span P = v + 1 ∧
      (∀ t < v, uA hP t = uA (isConnectedSkew_rotate hX) t) ∧
      uA hP v - uA (isConnectedSkew_rotate hX) v =
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) /
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d) ∧
      uA hP v - uA (isConnectedSkew_rotate hX) v ≠ 0 := by
  have lead₀ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col col.val ≠ 0 := by
    rw [colDate]; exact step.top
  have lead₁ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val - v) ≠ 0 := by
    rw [colDate, Nat.add_sub_cancel_right]; exact lead
  obtain ⟨P, hP, spanP, _, before, eq, ne⟩ :=
    turned_ending_companion (hX := hX) (hN := hN) col lead₀ lead₁ E
  refine ⟨P, hP, spanP, before, ?_, ne⟩
  simpa only [colDate, Nat.add_sub_cancel_right] using eq

/-- In the actual index-two branch, the cycle equation at a lost representative
is the measured cap coefficient times the actual leading increment, with the
crossing read at the two physical bases. -/
theorem index_two_actual_cap_test {F G : Diagram} {G₀ C B d c e v l : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (col : Fin (C + 1))
    (step : OneIncrease B d c e v (columnProfile (facingY H) B e)
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G₀ C col))
    (lead : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G₀ C col (c - c % d) ≠ 0)
    (colDate : col.val = c - c % d + v) (index : B / d = 2)
    (E : Ending (uS (isConnectedSkew_rotate hX))
      (fun i => columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G₀ C col
        (col.val - (if i = 0 then 0 else v)))
      (fun i => if i = 0 then 0 else v) 0 1)
    (el : e < l) (lv : l + c % d < v) (vB : v < B) (room : l < c - c % d) :
    ∃ (P : Diagram) (hP : IsConnectedSkew P), span P = v + 1 ∧
      (∀ t < v, uA hP t = uA (isConnectedSkew_rotate hX) t) ∧
      (kernelEntry H.right H.span_right (c - c % d + (v - l)) (c - c % d - (l - e)) -
        kernelEntry H.left H.span_left (c - c % d + (v - l)) (c - c % d - (l - e))) -
      (kernelEntry H.right H.span_right (B + (v - l)) (B - (l - e)) -
        kernelEntry H.left H.span_left (B + (v - l)) (B - (l - e))) =
      (uA hP v - uA (isConnectedSkew_rotate hX) v) *
        (columnProfile (facingY H) B e 0 (-(l : ZMod B) + v) -
          columnProfile (facingY H) B e 0 (-(l : ZMod B))) ∧
      uA hP v - uA (isConnectedSkew_rotate hX) v ≠ 0 := by
  have lv' : l < v := by omega
  have read := index_two_bottom_physical_reads H per ec cb eb long vB el lv' room
  obtain ⟨P, hP, sp, low, eta, ne⟩ :=
    index_two_eta_from_same_ending (hX := hX) (hN := hN) col _ step lead colDate E
  have equation := step.increment l el lv
  rw [index] at equation
  norm_num at equation
  refine ⟨P, hP, sp, low, ?_, ne⟩
  rw [← read, eta]
  exact equation

/-- An independent actual kernel equality at the two bases excludes a moved
lost address. This is the precise extra physical comparison, not division of
the same-weight cycle equation. -/
theorem moved_loss_excluded_by_physical_comparison {F G : Diagram} {B d c e v l : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (vB : v < B) (el : e < l) (lv : l < v) (room : l < c - c % d)
    (moved : columnProfile (facingY H) B e v
      (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) ≠
        columnProfile (facingY H) B e v (-(l : ZMod B)))
    (physical :
      kernelEntry H.right H.span_right (c - c % d + (v - l)) (c - c % d - (l - e)) -
        kernelEntry H.left H.span_left (c - c % d + (v - l)) (c - c % d - (l - e)) =
      kernelEntry H.right H.span_right (B + (v - l)) (B - (l - e)) -
        kernelEntry H.left H.span_left (B + (v - l)) (B - (l - e))) : False := by
  have read := index_two_bottom_physical_reads H per ec cb eb long vB el lv room
  rw [physical, sub_self, sub_eq_zero] at read
  exact moved read

/-- Independent earlier loss certificates on both actual words give the exact
two-placement physical equality required at this lost address. Their true date
and offset add to `v-l`; they are not inferred from the index-two equation. -/
theorem paired_direct_loss_pays_moved_address {F G : Diagram}
    {B d c e v l a z : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (vB : v < B) (el : e < l) (lv : l < v) (room : l < c - c % d)
    (date : a + z = v - l)
    (paidG : LossPaid H.right H.span_right (c - c % d) B a (l - e) z)
    (paidF : LossPaid H.left H.span_left (c - c % d) B a (l - e) z) :
    columnProfile (facingY H) B e v
      (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) =
        columnProfile (facingY H) B e v (-(l : ZMod B)) := by
  have g := paidG.entry_eq
  have f := paidF.entry_eq
  have physical :
      kernelEntry H.right H.span_right (c - c % d + (v - l)) (c - c % d - (l - e)) -
        kernelEntry H.left H.span_left (c - c % d + (v - l)) (c - c % d - (l - e)) =
      kernelEntry H.right H.span_right (B + (v - l)) (B - (l - e)) -
        kernelEntry H.left H.span_left (B + (v - l)) (B - (l - e)) := by
    rw [show c - c % d + (v - l) = c - c % d + a + z by omega,
      show B + (v - l) = B + a + z by omega, g, f]
  have read := index_two_bottom_physical_reads H per ec cb eb long vB el lv room
  rw [physical, sub_self, sub_eq_zero] at read
  exact read

/-- For one actual moved address, the independently paid comparisons on the
two headings exclude it; no uniform hypothesis on other losses is needed. -/
theorem one_moved_address_excluded_by_independent_losses {F G : Diagram}
    {B d c e v l a z : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (vB : v < B) (el : e < l) (lv : l < v) (room : l < c - c % d)
    (date : a + z = v - l)
    (moved : columnProfile (facingY H) B e v
      (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) ≠
        columnProfile (facingY H) B e v (-(l : ZMod B)))
    (paidG : LossPaid H.right H.span_right (c - c % d) B a (l - e) z)
    (paidF : LossPaid H.left H.span_left (c - c % d) B a (l - e) z) : False :=
  moved (paired_direct_loss_pays_moved_address H per ec cb eb long vB el lv room date paidG paidF)

/-- At the actually moved lost representative, two independently proved direct
loss certificates would contradict the real column-sum movement. -/
theorem one_increase_excluded_by_independent_paired_losses {F G : Diagram}
    {G₀ C B d c e v : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (col : Fin (C + 1))
    (step : OneIncrease B d c e v (columnProfile (facingY H) B e)
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G₀ C col))
    (vB : v < B) (vA : v ≤ c - c % d)
    (independent : ∀ l, e < l → l + c % d < v →
      ∃ a z, a + z = v - l ∧
        LossPaid H.right H.span_right (c - c % d) B a (l - e) z ∧
        LossPaid H.left H.span_left (c - c % d) B a (l - e) z) :
    False := by
  obtain ⟨l, el, fit, moved⟩ := step.moves
  obtain ⟨a, z, date, paidG, paidF⟩ := independent l el fit
  have eq := paired_direct_loss_pays_moved_address H per ec cb eb long vB el
    (by omega) (by omega) date paidG paidF
  exact moved eq

end SkewExistenceAyb.DescLoad
