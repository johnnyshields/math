/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceIndexTwoLossPaid

/-! # The actual weak-tail comparison at the lost address

The initial matched block ends before the placement. The following windows need
only the directed inclusion and the shared low unit, not literal equality of a
single block through the output. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn SkewExistenceAyb.ClosingInternal
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Slab SkewExistenceAyb.LastCol

variable {X : Diagram} {N : ℕ}

/-- One actual heading: the cut-off matched negative block gives all earlier
solutions, and the included following window gives the physical kernel read
only through its actual length. -/
theorem weak_tail_one_heading (hX : IsConnectedSkew X) (hN : span X = N)
    {A B q m p : ℕ} (P : Included (N := N) hX A B q m) (p0 : 0 < p) (pfit : p ≤ q + 1) :
    (∀ r, 1 ≤ r → r ≤ q + 1 →
      solSeq hX hN (A - p) (A - r) = solSeq hX hN (B - p) (B - r)) ∧
    (∀ k, 0 < k → k ≤ m →
      kernelEntry hX hN (A + k) (A - p) = kernelEntry hX hN (B + k) (B - p)) := by
  constructor
  · intro r r0 rq
    exact negative_of_blocks P.room₁ P.room₂ P.cut₁₀ P.cut₁₁ P.cut₂₀ P.cut₂₁ P.blockS P.blockP
      (by have := P.cut₁₁.1; omega) (by have := P.cut₂₁.1; omega) pfit r r0 rq
  · intro k k0 km
    exact P.entry_eq hN k0 km p0 pfit

/-- The first physical word's weak-tail read pays exactly its side of the
lost-address kernel comparison. If the other word is not yet covered, its
actual high entry difference is retained on the right. -/
theorem weak_tail_one_sided_lost_read {F G : Diagram} {B d c e v l q m : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (vB : v < B) (el : e < l) (lv : l < v) (room : l < c - c % d)
    (P : Included (N := N) H.right (c - c % d) B q m)
    (pfit : l - e ≤ q + 1) (kfit : v - l ≤ m) :
    columnProfile (facingY H) B e v
      (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) -
        columnProfile (facingY H) B e v (-(l : ZMod B)) =
      -(kernelEntry H.left H.span_left (c - c % d + (v - l)) (c - c % d - (l - e)) -
        kernelEntry H.left H.span_left (B + (v - l)) (B - (l - e))) := by
  have g := (weak_tail_one_heading H.right H.span_right P (p := l - e) (by omega) pfit).2
    (v - l) (by omega) kfit
  have read := index_two_bottom_physical_reads H per ec cb eb long vB el lv room
  rw [read, g]
  ring

/-- Two independently included weak-tail windows pay the selected lost address.
The windows may have different widths and masks on the two actual words. -/
theorem paired_weak_tails_pay_lost_address {F G : Diagram} {B d c e v l qG qF mG mF : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (vB : v < B) (el : e < l) (lv : l < v) (room : l < c - c % d)
    (PG : Included (N := N) H.right (c - c % d) B qG mG)
    (PF : Included (N := N) H.left (c - c % d) B qF mF)
    (pG : l - e ≤ qG + 1) (pF : l - e ≤ qF + 1)
    (kG : v - l ≤ mG) (kF : v - l ≤ mF) :
    columnProfile (facingY H) B e v
      (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) =
        columnProfile (facingY H) B e v (-(l : ZMod B)) := by
  have read := weak_tail_one_sided_lost_read H per ec cb eb long vB el lv room PG pG kG
  have f := (weak_tail_one_heading H.left H.span_left PF (p := l - e) (by omega) pF).2
    (v - l) (by omega) kF
  rw [f, sub_self, neg_zero, sub_eq_zero] at read
  exact read

/-- An independently verified pair of genuine weak-tail inclusions excludes the
actual moved address, without a full literal input-to-output block. -/
theorem paired_weak_tails_exclude_moved {F G : Diagram} {B d c e v l qG qF mG mF : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (vB : v < B) (el : e < l) (lv : l < v) (room : l < c - c % d)
    (moved : columnProfile (facingY H) B e v
      (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) ≠
        columnProfile (facingY H) B e v (-(l : ZMod B)))
    (PG : Included (N := N) H.right (c - c % d) B qG mG)
    (PF : Included (N := N) H.left (c - c % d) B qF mF)
    (pG : l - e ≤ qG + 1) (pF : l - e ≤ qF + 1)
    (kG : v - l ≤ mG) (kF : v - l ≤ mF) : False :=
  moved (paired_weak_tails_pay_lost_address H per ec cb eb long vB el lv room PG PF pG pF kG kF)

/-- At the first uncovered output, the weak-tail low comparison still holds;
the exact remaining physical datum is the two-word high-column residual at
the true lost address, not a fictitious equality beyond either window. -/
theorem weak_tails_low_and_high_residual {F G : Diagram} {B d c e v l qG qF mG mF : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (vB : v < B) (el : e < l) (lv : l < v) (room : l < c - c % d)
    (PG : Included (N := N) H.right (c - c % d) B qG mG)
    (PF : Included (N := N) H.left (c - c % d) B qF mF)
    (pG : l - e ≤ qG + 1) (pF : l - e ≤ qF + 1) :
    (∀ k, 0 < k → k ≤ mG → k ≤ mF →
      kernelEntry H.right H.span_right (c - c % d + k) (c - c % d - (l - e)) -
        kernelEntry H.left H.span_left (c - c % d + k) (c - c % d - (l - e)) =
      kernelEntry H.right H.span_right (B + k) (B - (l - e)) -
        kernelEntry H.left H.span_left (B + k) (B - (l - e))) ∧
    (columnProfile (facingY H) B e v
      (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) -
        columnProfile (facingY H) B e v (-(l : ZMod B)) =
      if v - l ≤ mG ∧ v - l ≤ mF then 0 else
        (kernelEntry H.right H.span_right (c - c % d + (v - l)) (c - c % d - (l - e)) -
          kernelEntry H.left H.span_left (c - c % d + (v - l)) (c - c % d - (l - e))) -
        (kernelEntry H.right H.span_right (B + (v - l)) (B - (l - e)) -
          kernelEntry H.left H.span_left (B + (v - l)) (B - (l - e)))) := by
  constructor
  · intro k k0 kg kf
    have g := (weak_tail_one_heading H.right H.span_right PG (p := l - e) (by omega) pG).2 k k0 kg
    have f := (weak_tail_one_heading H.left H.span_left PF (p := l - e) (by omega) pF).2 k k0 kf
    rw [g, f]
  · by_cases fit : v - l ≤ mG ∧ v - l ≤ mF
    · rw [ite_eq_left fit]
      exact sub_eq_zero.2 (paired_weak_tails_pay_lost_address H per ec cb eb long vB el lv room
        PG PF pG pF fit.1 fit.2)
    · rw [ite_eq_right fit]
      exact index_two_bottom_physical_reads H per ec cb eb long vB el lv room

end SkewExistenceAyb.DescLoad
