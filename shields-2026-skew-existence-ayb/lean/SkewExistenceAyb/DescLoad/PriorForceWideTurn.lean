/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceMultiLevel
import SkewExistenceAyb.DescLoad.PriorForceTurnDate

/-! # Direct true-date rows from the wide two-level scalar

No R-strip shift is used. The two placed gaps agree with the actual fitted slab and
initial gap on both boundary alphabets. The true initial cut supplies the low unit. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N n M : ℕ}

/-- The actual date-n windows and gaps, with short touched wholes, turn the
true-date force scalar into a full row and then into `ZeroRows`. -/
theorem zeroRows_of_true_date_short_scalar (hA : IsConnectedSkew A)
    {s t b : ℕ} (n0 : 0 < n) (gap : CutGap A n M) (slab : CutGap A b M)
    (window : Window hA N s t n)
    (same₁Y : ∀ x ≤ M, (b + x ∈ boundaryY A ↔ s + n + x ∈ boundaryY A))
    (same₁X : ∀ x ≤ M, (b + x ∈ boundaryX A ↔ s + n + x ∈ boundaryX A))
    (same₂Y : ∀ x ≤ M, (n + x ∈ boundaryY A ↔ t + n + x ∈ boundaryY A))
    (same₂X : ∀ x ≤ M, (n + x ∈ boundaryX A ↔ t + n + x ∈ boundaryX A))
    (end₁ : s + n + M < N) (end₂ : t + n + M < N)
    (w : Fin (M + 1)) (shortGap : ((gap.mask hA).stopFrom w).val < n)
    (shortSlab : ((slab.mask hA).stopFrom w).val < n)
    (scalar : ∑ l, ((gap.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val = 0) :
    ZeroRows hA N s t n (slab.mask hA) (gap.mask hA) w := by
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have wt : w.val < n := by have := ((gap.mask hA).stopFrom_spec w).1; omega
  have rows := short_window_rows_eq_of_stops (gap.mask hA) (slab.mask hA) n0
    (uS hA) u0 (unit_low_before hA n0 gap.before) w wt shortGap shortSlab scalar
  have first := gap_congr (X := A) (s := b) (t := s + n) (m := M) same₁Y same₁X
  have second := gap_congr (X := A) (s := n) (t := t + n) (m := M) same₂Y same₂X
  have unit := gap.unit_continues hA
  refine ⟨n0, window, first.1, first.2, second.1, second.2, end₁, end₂,
    unit.1, unit.2, ?_⟩
  simpa only [stopPostRow_eq] using rows.symm

/-- A genuine wide two-level measured column gives the complete true-date row when
the actual touched stops are shorter than the date. The actual placed masks are identified
by their boundary labels, and no later-date strip transport is used. -/
theorem zeroRows_of_wide_two_level (hA : IsConnectedSkew A) (hN : span A = N)
    {G C R s t : ℕ} (head : CutGap A G C) (initial : IsCut A C) (col : Fin (C + 1))
    (n0 : 0 < n) (R0 : 0 < R) (Rc : R ≤ col.val) (wide : M < R)
    (gap₀ : CutGap A n M) (gap₁ : CutGap A (R + n) M)
    (slab : CutGap A (G + (col.val + n)) M) (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY A ↔
      col.val + n + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX A ↔
      col.val + n + x ∈ boundaryX A))
    (post : columnDifference hA hN G C col (col.val + n) ≠ 0)
    (lead₀ : columnDifference hA hN G C col col.val ≠ 0)
    (lead₁ : columnDifference hA hN G C col (col.val - R) ≠ 0)
    (least : ∀ y < col.val - R, columnDifference hA hN G C col y = 0)
    (chain : ∀ y, col.val - R ≤ y → y < col.val + n → y ≠ col.val → y ≠ col.val - R →
      columnDifference hA hN G C col y = 0)
    (w : Fin (M + 1)) (w0 : 0 < w.val)
    (shortGap : ((gap₀.mask hA).stopFrom w).val < n)
    (shortSlab : ((slab.mask hA).stopFrom w).val < n)
    (measured : columnDifference hA hN G C col (col.val + n + w.val) = 0)
    (cut : IsCut A R)
    (E : Ending (uS hA)
      (fun i => columnDifference hA hN G C col (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1)
    (window : Window hA N s t n)
    (same₁Y : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY A ↔ s + n + x ∈ boundaryY A))
    (same₁X : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX A ↔ s + n + x ∈ boundaryX A))
    (same₂Y : ∀ x ≤ M, (n + x ∈ boundaryY A ↔ t + n + x ∈ boundaryY A))
    (same₂X : ∀ x ≤ M, (n + x ∈ boundaryX A ↔ t + n + x ∈ boundaryX A))
    (end₁ : s + n + M < N) (end₂ : t + n + M < N) :
    0 < w.val ∧ w.val < R ∧ ZeroRows hA N s t n (slab.mask hA) (gap₀.mask hA) w := by
  have stops (W : WeakMask M) : (W.stopFrom w).val < R + n := by
    have := (W.stopFrom w).isLt
    omega
  have scalar := (two_level_true_scalar_wide hA hN head initial col n0 R0 Rc wide gap₀ gap₁
    slab fits sameY sameX post lead₀ lead₁ least chain w measured
    (stops (gap₀.mask hA)) (stops (gap₁.mask hA)) (stops (slab.mask hA)) cut E).2
  exact ⟨w0, by have := w.isLt; omega,
    zeroRows_of_true_date_short_scalar hA n0 gap₀ slab window same₁Y same₁X same₂Y same₂X
      end₁ end₂ w shortGap shortSlab scalar⟩

/-- The actual translated word builds the full before-date window and low continuation,
without assuming a window or any equal row. -/
theorem window_at_true_date (hA : IsConnectedSkew A) {s t : ℕ}
    (gap : CutGap A n M)
    (shiftY : ∀ x ≤ n - 1, (t + x ∈ boundaryY A ↔ x ∈ boundaryY A))
    (shiftX : ∀ x ≤ n - 1, (t + x ∈ boundaryX A ↔ x ∈ boundaryX A))
    (inputs : gapS A s (n - 1) ⊆ gapS A 0 (n - 1))
    (tests : gapP A 0 (n - 1) ⊆ gapP A s (n - 1))
    (end₁ : s + (n - 1) < N) (end₂ : t + (n - 1) < N) : Window hA N s t n :=
  window_of_translate gap.before shiftY shiftX inputs tests end₁ end₂

/-- Direct `p = n + v` turned loss in the short-wide two-level case. Both row production
and transposition use the true date `n`; the window and label assumptions are on the
actual turned word, and the low continuation comes from its initial gap. -/
theorem lossPaid_of_wide_turned_two_level {X : Diagram} {hX : IsConnectedSkew X} {hN : span X = N}
    {s₁ s₂ s t a G C R Q L : ℕ} {W₁ W₂ : WeakMask L} {o : Fin (L + 1)}
    (Z : ZeroRows hX N s₁ s₂ a W₁ W₂ o)
    (order : s = s₁ ∧ t = s₂ ∨ s = s₂ ∧ t = s₁)
    (head : CutGap (rotate X) G C) (initial : IsCut (rotate X) C) (col : Fin (C + 1))
    (n0 : 0 < n) (R0 : 0 < R) (Rc : R ≤ col.val) (wide : M < R)
    (gap₀ : CutGap (rotate X) n M) (gap₁ : CutGap (rotate X) (R + n) M)
    (slab : CutGap (rotate X) (G + (col.val + n)) M) (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY (rotate X) ↔
      col.val + n + x ∈ boundaryY (rotate X)))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX (rotate X) ↔
      col.val + n + x ∈ boundaryX (rotate X)))
    (post : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val + n) ≠ 0)
    (lead₀ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col col.val ≠ 0)
    (lead₁ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val - R) ≠ 0)
    (least : ∀ y < col.val - R,
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0)
    (chain : ∀ y, col.val - R ≤ y → y < col.val + n → y ≠ col.val → y ≠ col.val - R →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0)
    (w : Fin (M + 1)) (w0 : 0 < w.val)
    (shortGap : ((gap₀.mask (isConnectedSkew_rotate hX)).stopFrom w).val < n)
    (shortSlab : ((slab.mask (isConnectedSkew_rotate hX)).stopFrom w).val < n)
    (measured : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
      (col.val + n + w.val) = 0)
    (cut : IsCut (rotate X) R)
    (E : Ending (uS (isConnectedSkew_rotate hX))
      (fun i => columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
        (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1)
    (window : Window (isConnectedSkew_rotate hX) N (N - s) (N - t) n)
    (same₁Y : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY (rotate X) ↔
      N - s + n + x ∈ boundaryY (rotate X)))
    (same₁X : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX (rotate X) ↔
      N - s + n + x ∈ boundaryX (rotate X)))
    (same₂Y : ∀ x ≤ M, (n + x ∈ boundaryY (rotate X) ↔
      N - t + n + x ∈ boundaryY (rotate X)))
    (same₂X : ∀ x ≤ M, (n + x ∈ boundaryX (rotate X) ↔
      N - t + n + x ∈ boundaryX (rotate X)))
    (end₁ : N - s + n + M < N) (end₂ : N - t + n + M < N)
    (room₁ : Q + 1 < s₁) (room₂ : Q + 1 < s₂) (s₁N : s₁ < N) (s₂N : s₂ < N)
    (cut₁ : IsCut X (s₁ - Q - 2)) (cut₂ : IsCut X (s₂ - Q - 2))
    (base₁ : IsCut X s₁) (base₂ : IsCut X s₂) (pQ : n + w.val ≤ Q + 1) :
    0 < w.val ∧ w.val < R ∧ LossPaid hX hN s₁ s₂ a (n + w.val) o.val := by
  have result := zeroRows_of_wide_two_level (isConnectedSkew_rotate hX) (span_turn hN)
    head initial col n0 R0 Rc wide gap₀ gap₁ slab fits sameY sameX post lead₀ lead₁
    least chain w w0 shortGap shortSlab measured cut E window same₁Y same₁X same₂Y same₂X end₁ end₂
  exact ⟨result.1, result.2.1,
    lossPaid_of_true_turn_date Z order result.2.2 room₁ room₂ s₁N s₂N cut₁ cut₂ base₁ base₂ pQ⟩

end SkewExistenceAyb.DescLoad
