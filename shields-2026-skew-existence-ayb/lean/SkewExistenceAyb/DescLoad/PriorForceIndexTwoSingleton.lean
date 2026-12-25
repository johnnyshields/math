/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceIndexTwoWindows

/-! # The first physical singleton at the shortest lost address

The input bit is read from the actual initial unit. A cut immediately after the
site propagates to its predecessor only for a balanced physical letter.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn SkewExistenceAyb.ClosingInternal
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Slab SkewExistenceAyb.LastCol
open PowerSeries (coeff)

variable {X : Diagram} {N : ℕ}

/-- On the actual positive initial prefix ending in a real cut, the unit's
coefficient is nonzero exactly at the physical Y/input boundary bit. -/
theorem initial_unit_bit_at_cut (hX : IsConnectedSkew X) {s : ℕ} (cut : IsCut X s) :
    s ∈ boundaryY X ↔ uA hX s ≠ 0 := by
  obtain ⟨head, mem, total⟩ := initial_window hX cut
  have e := input_support total mem (by simpa only [vec, Fin.val_zero] using head) (Fin.last s)
  simpa only [vec, Fin.val_last, uS, PowerSeries.coeff_mk, gapS, mem_filter, mem_univ,
    true_and, zero_add] using e.symm

/-- A genuine cut after a balanced letter forces the immediately preceding cut.
The letter is read on the actual word, not inferred from a stopping convention. -/
theorem cut_before_balanced_letter {s : ℕ} (s0 : 0 < s) (after : IsCut X s)
    (balanced : wordX X s = wordY X s) : IsCut X (s - 1) := by
  refine ⟨by have := after.1; omega, ?_⟩
  have step := wordHeight_succ (wordX X) (wordY X) (s - 1)
  have after' : wordHeight (wordX X) (wordY X) s = 1 := after.2
  rw [show s - 1 + 1 = s by omega, after', balanced, sub_self, add_zero] at step
  exact step.symm

/-- The true selected placement cuts plus equal physical unit coefficients
and balanced predecessor letters construct the two singleton blocks. -/
theorem matched_singletons_of_physical_unit (hX : IsConnectedSkew X) {A B : ℕ}
    (roomA : 1 < A) (roomB : 1 < B)
    (baseA : IsCut X (A - 1)) (baseB : IsCut X (B - 1))
    (balancedA : wordX X (A - 1) = wordY X (A - 1))
    (balancedB : wordX X (B - 1) = wordY X (B - 1))
    (unitRead : uA hX (A - 1) = uA hX (B - 1)) :
    IsCut X (A - 2) ∧ IsCut X (B - 2) ∧
      (A - 1 ∈ boundaryY X ↔ B - 1 ∈ boundaryY X) ∧
      gapS X (A - 1) 0 = gapS X (B - 1) 0 ∧
      gapP X (A - 1) 0 = gapP X (B - 1) 0 := by
  have beforeA : IsCut X (A - 2) := by
    have e := cut_before_balanced_letter (X := X) (s := A - 1) (by omega) baseA balancedA
    simpa only [show A - 1 - 1 = A - 2 by omega] using e
  have beforeB : IsCut X (B - 2) := by
    have e := cut_before_balanced_letter (X := X) (s := B - 1) (by omega) baseB balancedB
    simpa only [show B - 1 - 1 = B - 2 by omega] using e
  have bits : A - 1 ∈ boundaryY X ↔ B - 1 ∈ boundaryY X := by
    rw [initial_unit_bit_at_cut hX baseA, initial_unit_bit_at_cut hX baseB, unitRead]
  have W : CutGap X (A - 1) 0 :=
    ⟨by omega, by simpa only [show A - 1 - 1 = A - 2 by omega] using beforeA, by simpa using baseA⟩
  have T : CutGap X (B - 1) 0 :=
    ⟨by omega, by simpa only [show B - 1 - 1 = B - 2 by omega] using beforeB, by simpa using baseB⟩
  have blocks := shortest_block_of_one_input_bit hX W T bits
  exact ⟨beforeA, beforeB, bits, blocks.1, blocks.2⟩

/-- A nonzero actual unit-column scale is sufficient to match the singleton
input bits. Equality of the full input coefficients is not needed. -/
theorem matched_singletons_of_scaled_unit (hX : IsConnectedSkew X) {A B : ℕ}
    (roomA : 1 < A) (roomB : 1 < B)
    (baseA : IsCut X (A - 1)) (baseB : IsCut X (B - 1))
    (balancedA : wordX X (A - 1) = wordY X (A - 1))
    (balancedB : wordX X (B - 1) = wordY X (B - 1))
    (κ : HField) (κ0 : κ ≠ 0)
    (unitRead : uA hX (A - 1) = κ * uA hX (B - 1)) :
    IsCut X (A - 2) ∧ IsCut X (B - 2) ∧
      (A - 1 ∈ boundaryY X ↔ B - 1 ∈ boundaryY X) ∧
      gapS X (A - 1) 0 = gapS X (B - 1) 0 ∧
      gapP X (A - 1) 0 = gapP X (B - 1) 0 := by
  have beforeA : IsCut X (A - 2) := by
    have e := cut_before_balanced_letter (X := X) (s := A - 1) (by omega) baseA balancedA
    simpa only [show A - 1 - 1 = A - 2 by omega] using e
  have beforeB : IsCut X (B - 2) := by
    have e := cut_before_balanced_letter (X := X) (s := B - 1) (by omega) baseB balancedB
    simpa only [show B - 1 - 1 = B - 2 by omega] using e
  have bits : A - 1 ∈ boundaryY X ↔ B - 1 ∈ boundaryY X := by
    rw [initial_unit_bit_at_cut hX baseA, initial_unit_bit_at_cut hX baseB, unitRead]
    exact mul_ne_zero_iff_left κ0
  have W : CutGap X (A - 1) 0 :=
    ⟨by omega, by simpa only [show A - 1 - 1 = A - 2 by omega] using beforeA, by simpa using baseA⟩
  have T : CutGap X (B - 1) 0 :=
    ⟨by omega, by simpa only [show B - 1 - 1 = B - 2 by omega] using beforeB, by simpa using baseB⟩
  have blocks := shortest_block_of_one_input_bit hX W T bits
  exact ⟨beforeA, beforeB, bits, blocks.1, blocks.2⟩

/-- The preceding singleton is positioned at the actual input `A−1`; turning
reflects its physical label to the original word's X boundary. -/
theorem turned_singleton_input_read (hX : IsConnectedSkew X) (hN : span X = N)
    {A : ℕ} (A0 : 1 ≤ A) (AN : A ≤ N) :
    A - 1 ∈ boundaryY (rotate X) ↔ N - (A - 1) ∈ boundaryX X := by
  rw [mem_boundaryY_rotate hX, hN]
  exact and_iff_right (by omega)

/-- The actual scalar read on each word supplies its own two singleton cuts
and both one-site masks. The scales and input data are not shared across headings. -/
theorem paired_physical_singletons {F G : Diagram} (H : Coequal F G N) {A B : ℕ}
    (roomA : 1 < A) (roomB : 1 < B)
    (baseGA : IsCut G (A - 1)) (baseGB : IsCut G (B - 1))
    (baseFA : IsCut F (A - 1)) (baseFB : IsCut F (B - 1))
    (balGA : wordX G (A - 1) = wordY G (A - 1))
    (balGB : wordX G (B - 1) = wordY G (B - 1))
    (balFA : wordX F (A - 1) = wordY F (A - 1))
    (balFB : wordX F (B - 1) = wordY F (B - 1))
    (κG κF : HField) (κG0 : κG ≠ 0) (κF0 : κF ≠ 0)
    (readG : uA H.right (A - 1) = κG * uA H.right (B - 1))
    (readF : uA H.left (A - 1) = κF * uA H.left (B - 1)) :
    (IsCut G (A - 2) ∧ IsCut G (B - 2) ∧
      (A - 1 ∈ boundaryY G ↔ B - 1 ∈ boundaryY G) ∧
      gapS G (A - 1) 0 = gapS G (B - 1) 0 ∧ gapP G (A - 1) 0 = gapP G (B - 1) 0) ∧
    (IsCut F (A - 2) ∧ IsCut F (B - 2) ∧
      (A - 1 ∈ boundaryY F ↔ B - 1 ∈ boundaryY F) ∧
      gapS F (A - 1) 0 = gapS F (B - 1) 0 ∧ gapP F (A - 1) 0 = gapP F (B - 1) 0) :=
  ⟨matched_singletons_of_scaled_unit H.right roomA roomB baseGA baseGB balGA balGB κG κG0 readG,
    matched_singletons_of_scaled_unit H.left roomA roomB baseFA baseFB balFA balFB κF κF0 readF⟩

/-- The real scaled singleton and the actual directed ending window assemble
the shortest incoming weak-tail datum on one physical heading. -/
theorem included_of_scaled_singleton_and_window (hX : IsConnectedSkew X) {N A B m : ℕ}
    (roomA : 1 < A) (roomB : 1 < B)
    (baseA : IsCut X (A - 1)) (baseB : IsCut X (B - 1))
    (balancedA : wordX X (A - 1) = wordY X (A - 1))
    (balancedB : wordX X (B - 1) = wordY X (B - 1))
    (κ : HField) (κ0 : κ ≠ 0)
    (unitRead : uA hX (A - 1) = κ * uA hX (B - 1))
    (win : Window hX N A B (m + 1)) : Included (N := N) hX A B 0 m := by
  obtain ⟨beforeA, beforeB, _, S, P⟩ :=
    matched_singletons_of_scaled_unit hX roomA roomB baseA baseB balancedA balancedB κ κ0 unitRead
  refine ⟨roomA, roomB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using beforeA
  · exact baseA
  · simpa using beforeB
  · exact baseB
  · simpa using S
  · simpa using P
  · simpa using win.windowS
  · simpa using win.windowP
  · simpa using win.total
  · simpa using win.weak
  · simpa using win.unit
  · simpa using win.end₁
  · simpa using win.end₂

/-- At the shortest actual lost address, independent real singleton reads on
both words and the two actual directed ending windows prove the fitted profile
comparison. Movement at this particular address is a separate hypothesis. -/
theorem shortest_lost_of_paired_physical_singletons {F G : Diagram} {B d c e v mG mF : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (vB : v < B) (lost : e + 1 < v) (room : e + 1 < c - c % d)
    (roomA : 1 < c - c % d) (roomB : 1 < B)
    (baseGA : IsCut G (c - c % d - 1)) (baseGB : IsCut G (B - 1))
    (baseFA : IsCut F (c - c % d - 1)) (baseFB : IsCut F (B - 1))
    (balGA : wordX G (c - c % d - 1) = wordY G (c - c % d - 1))
    (balGB : wordX G (B - 1) = wordY G (B - 1))
    (balFA : wordX F (c - c % d - 1) = wordY F (c - c % d - 1))
    (balFB : wordX F (B - 1) = wordY F (B - 1))
    (κG κF : HField) (κG0 : κG ≠ 0) (κF0 : κF ≠ 0)
    (readG : uA H.right (c - c % d - 1) = κG * uA H.right (B - 1))
    (readF : uA H.left (c - c % d - 1) = κF * uA H.left (B - 1))
    (winG : Window H.right N (c - c % d) B (mG + 1))
    (winF : Window H.left N (c - c % d) B (mF + 1))
    (fitG : v - (e + 1) ≤ mG) (fitF : v - (e + 1) ≤ mF) :
    columnProfile (facingY H) B e v
      (-((e + 1 : ℕ) : ZMod B) + ((c - c % d : ℕ) : ZMod B)) =
        columnProfile (facingY H) B e v (-((e + 1 : ℕ) : ZMod B)) := by
  have PG := included_of_scaled_singleton_and_window H.right roomA roomB baseGA baseGB balGA balGB κG κG0 readG winG
  have PF := included_of_scaled_singleton_and_window H.left roomA roomB baseFA baseFB balFA balFB κF κF0 readF winF
  exact shortest_two_headings_pay_lost H per ec cb eb long vB lost room mG mF PG PF fitG fitF

end SkewExistenceAyb.DescLoad
