/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceTurn

/-!
# The true turned date in the branch `p = n + v`

The fresh date is `n`, not `R + n`. The masks below are the actual gaps at
`N - s + n`, `N - t + n`, and `n` on the turn. The unresolved input is the
whole post row at that date, not a zero at the later date `R + n`.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}

/-- The fitted column on the turned head is the difference of the two actual kernel entries. -/
theorem turn_fitted_column (hX : IsConnectedSkew X) (hN : span X = N)
    {G C y : ℕ} (col : Fin (C + 1)) (fit : y ≤ C) :
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y =
      kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (G + y) (G + col.val) -
      kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) y col.val := by
  simp [columnDifference, fit]

/-- The true-date row, conditional only on the whole measured row comparison. All three
weak masks are constructed from real cuts on the original word. The second placement repeats
initial labels through the entire window and gap; the first satisfies the directed inclusions. -/
theorem zeroRows_turn_at_distance_of_row (hX : IsConnectedSkew X) (hN : span X = N)
    {s t n M : ℕ} (n0 : 0 < n) (sN : s ≤ N) (tN : t ≤ N)
    (sn : n + M < s) (tn : n + M < t) (nN : n + M < N)
    (initBefore : IsCut X (N - n)) (initAfter : IsCut X (N - 1 - (n + M)))
    (firstBefore : IsCut X (N - (N - s + n)))
    (firstAfter : IsCut X (N - 1 - (N - s + n + M)))
    (secondBefore : IsCut X (N - (N - t + n)))
    (secondAfter : IsCut X (N - 1 - (N - t + n + M)))
    (inputs : ∀ x ≤ n - 1, s - x ∈ boundaryX X → N - x ∈ boundaryX X)
    (tests : ∀ x ≤ n - 1, N - x ∈ boundaryY X → s - x ∈ boundaryY X)
    (shiftX : ∀ x ≤ n + M, (t - x ∈ boundaryX X ↔ N - x ∈ boundaryX X))
    (shiftY : ∀ x ≤ n + M, (t - x ∈ boundaryY X ↔ N - x ∈ boundaryY X))
    (w : Fin (M + 1))
    (rows :
      let W₁ := (cutGap_turn hX hN (s := N - s + n) (m := M) (by omega)
        (by omega) firstBefore firstAfter).mask (isConnectedSkew_rotate hX)
      let W₂ := (cutGap_turn hX hN (s := N - t + n) (m := M) (by omega)
        (by omega) secondBefore secondAfter).mask (isConnectedSkew_rotate hX)
      postRow (uS (isConnectedSkew_rotate hX)) W₁.inverse w 0 =
        postRow (uS (isConnectedSkew_rotate hX)) W₂.inverse w 0) :
    ZeroRows (isConnectedSkew_rotate hX) N (N - s) (N - t) n
      ((cutGap_turn hX hN (s := N - s + n) (m := M) (by omega)
        (by omega) firstBefore firstAfter).mask (isConnectedSkew_rotate hX))
      ((cutGap_turn hX hN (s := N - t + n) (m := M) (by omega)
        (by omega) secondBefore secondAfter).mask (isConnectedSkew_rotate hX)) w := by
  let I := cutGap_turn hX hN n0 nN initBefore initAfter
  let W₁ := cutGap_turn hX hN (s := N - s + n) (m := M) (by omega)
    (by omega) firstBefore firstAfter
  let W₂ := cutGap_turn hX hN (s := N - t + n) (m := M) (by omega)
    (by omega) secondBefore secondAfter
  have inc := turn_inclusions hX hN (s := s) (m := n - 1) sN (by omega) inputs tests
  have shiftedY : ∀ x ≤ n + M, (N - t + x ∈ boundaryY (rotate X) ↔ x ∈ boundaryY (rotate X)) := by
    intro x hx
    have z := turn_boundaryY_iff hX hN (u := N) (x := x) le_rfl (by omega)
    rw [Nat.sub_self, zero_add] at z
    rw [turn_boundaryY_iff hX hN tN (by omega), z]
    exact shiftX x hx
  have shiftedX : ∀ x ≤ n + M, (N - t + x ∈ boundaryX (rotate X) ↔ x ∈ boundaryX (rotate X)) := by
    intro x hx
    have z := turn_boundaryX_iff hX hN (u := N) (x := x) le_rfl (by omega)
    rw [Nat.sub_self, zero_add] at z
    rw [turn_boundaryX_iff hX hN tN (by omega), z]
    exact shiftY x hx
  have win := window_of_translate (hX := isConnectedSkew_rotate hX) (N := N) I.before
    (fun x hx => shiftedY x (by omega)) (fun x hx => shiftedX x (by omega))
    inc.1 inc.2 (by omega) (by omega)
  have unit := I.unit_continues (isConnectedSkew_rotate hX)
  have gapEq := gap_congr (X := rotate X) (s := N - t + n) (t := n) (m := M)
    (fun x hx => by simpa only [Nat.add_assoc] using shiftedY (n + x) (by omega))
    (fun x hx => by simpa only [Nat.add_assoc] using shiftedX (n + x) (by omega))
  refine ⟨n0, win, rfl, rfl, rfl, rfl, by omega, by omega, ?_, ?_, rows⟩
  · intro x hx
    apply unit.1 x
    simpa only [CutGap.mask, gapMask, gapEq.1] using hx
  · intro q hq
    apply unit.2 q
    simpa only [CutGap.mask, gapMask, gapEq.2] using hq

/-- At the true date the entry being transposed is at row `N - s + (n + v)`,
not row `N - s + (R + n + v)`. -/
theorem turn_true_date_entry {s₁ s₂ s t n Q M : ℕ} {W₁ W₂ : WeakMask M}
    {v : Fin (M + 1)}
    (order : s = s₁ ∧ t = s₂ ∨ s = s₂ ∧ t = s₁)
    (Z : ZeroRows (isConnectedSkew_rotate hX) N (N - s) (N - t) n W₁ W₂ v)
    (room₁ : Q + 1 < s₁) (room₂ : Q + 1 < s₂) (s₁N : s₁ < N) (s₂N : s₂ < N)
    (base₁ : IsCut X s₁) (base₂ : IsCut X s₂)
    (r : ℕ) (r0 : 1 ≤ r) (rQ : r ≤ Q + 1) :
    kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (N - s₁ + (n + v.val))
        (N - s₁ + r) =
      kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (N - s₂ + (n + v.val))
        (N - s₂ + r) := by
  have c₁ : IsCut (rotate X) (N - s₁ - 1) :=
    Slab.isCut_rotate hX hN (p := s₁) (by omega) base₁
  have c₂ : IsCut (rotate X) (N - s₂ - 1) :=
    Slab.isCut_rotate hX hN (p := s₂) (by omega) base₂
  rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [Nat.add_assoc] using Z.entry_ahead (by omega) (by omega) c₁ c₂ r0
      (by omega) (by omega)
  · simpa only [Nat.add_assoc] using (Z.entry_ahead (by omega) (by omega) c₂ c₁ r0
      (by omega) (by omega)).symm

/-- The true turned zero row supplies the `p = n + v` negative continuation and hence
the loss, without identifying `n` with the later date `R + n`. -/
theorem lossPaid_of_true_turn_date {s₁ s₂ s t a n Q M M' : ℕ} {W₁ W₂ : WeakMask M}
    {o : Fin (M + 1)} {V₁ V₂ : WeakMask M'} {v : Fin (M' + 1)}
    (Z : ZeroRows hX N s₁ s₂ a W₁ W₂ o)
    (order : s = s₁ ∧ t = s₂ ∨ s = s₂ ∧ t = s₁)
    (Z' : ZeroRows (isConnectedSkew_rotate hX) N (N - s) (N - t) n V₁ V₂ v)
    (room₁ : Q + 1 < s₁) (room₂ : Q + 1 < s₂) (s₁N : s₁ < N) (s₂N : s₂ < N)
    (cut₁ : IsCut X (s₁ - Q - 2)) (cut₂ : IsCut X (s₂ - Q - 2))
    (base₁ : IsCut X s₁) (base₂ : IsCut X s₂) (pQ : n + v.val ≤ Q + 1) :
    LossPaid hX hN s₁ s₂ a (n + v.val) o.val :=
  lossPaid_of_turned_zeroRows Z order Z' rfl room₁ room₂ s₁N s₂N cut₁ cut₂ base₁ base₂ pQ

end SkewExistenceAyb.DescLoad
