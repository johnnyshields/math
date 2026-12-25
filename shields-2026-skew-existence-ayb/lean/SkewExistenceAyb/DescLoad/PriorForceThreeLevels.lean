/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceSelectedWideTurn

/-! # Adjacent descent of a three-level force

The top dated force is removed using its actual low-coefficient equation. The
remaining two forces are then compared using the lower ending's measured ratio.
No earlier force is omitted. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {n M R S : ℕ}

/-- Separate the genuine third force and then cancel the genuine adjacent two-force
system. The spacing hypotheses keep all earlier force letters below the next date. -/
theorem three_level_wide_cancel (hA : IsConnectedSkew A)
    {s : ℕ} (wide₁ : M < R) (wide₂ : R + M < S)
    (gap₀ : CutGap A n M) (gap₁ : CutGap A (R + n) M)
    (gap₂ : CutGap A (S + n) M) (slab : CutGap A s M) (w : Fin (M + 1))
    (γ₀ γ₁ : HField) (γ₁0 : γ₁ ≠ 0) (γ₀0 : γ₀ ≠ 0)
    (low₀ : γ₀ ∈ lettersBefore (S + n)) (low₁ : γ₁ ∈ lettersBefore (S + n))
    (lowRatio : γ₀ / γ₁ ∈ lettersBefore (R + n))
    (eq : γ₀ * (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) +
      γ₁ * (∑ l, ((gap₁.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (R + n) l.val) +
      (∑ l, ((gap₂.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (S + n) l.val) = 0) :
    (gap₂.mask hA).stopPostRow (uS hA) w 0 = (slab.mask hA).stopPostRow (uS hA) w 0 ∧
    (gap₁.mask hA).stopPostRow (uS hA) w 0 = (slab.mask hA).stopPostRow (uS hA) w 0 ∧
    (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) = 0 := by
  have date0 : 0 < S + n := gap₂.pos
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have lowu := unit_low_before hA date0 gap₂.before
  have inv := unit_inv_low (uS hA) u0 lowu
  have stop (W : WeakMask M) : (W.stopFrom w).val < S + n := by
    have := (W.stopFrom w).isLt
    omega
  have wl : w.val < S + n := by have := w.isLt; omega
  have lowRow (W : WeakMask M) (l : Fin (M + 1)) :
      W.stopPostRow (uS hA) w 0 l ∈ lettersBefore (S + n) :=
    stopPostRow_low W (uS hA) w 0 (stop W) (fun k hk => inv k (by omega)) (zero_mem _) l
  have lowSum (W : WeakMask M) {d : ℕ} (dn : d < S + n) (dm : d + M < S + n) :
      (∑ l, (W.stopPostRow (uS hA) w 0 l - (slab.mask hA).stopPostRow (uS hA) w 0 l) *
        postForce (uS hA) d l.val) ∈ lettersBefore (S + n) := by
    refine sum_mem fun l _ => mul_mem (sub_mem (lowRow W l) (lowRow (slab.mask hA) l)) ?_
    apply postForce_mem (by have := l.isLt; omega)
    intro k hk
    exact lowu k (by omega)
  have lowA := lowSum (gap₀.mask hA) (d := n) (by omega) (by omega)
  have lowB := lowSum (gap₁.mask hA) (d := R + n) (by omega) (by omega)
  have lowTop :
      (∑ l, ((gap₂.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (S + n) l.val)
          ∈ lettersBefore (S + n) := by
    have e : (∑ l, ((gap₂.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (S + n) l.val) =
      -(γ₀ * (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) +
        γ₁ * (∑ l, ((gap₁.mask hA).stopPostRow (uS hA) w 0 l -
          (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (R + n) l.val)) :=
      eq_neg_of_add_eq_zero_right eq
    rw [e]
    exact neg_mem (add_mem (mul_mem low₀ lowA) (mul_mem low₁ lowB))
  have top : (gap₂.mask hA).stopPostRow (uS hA) w 0 =
      (slab.mask hA).stopPostRow (uS hA) w 0 := by
    funext l
    have z := force_separation_from date0 le_rfl (uS hA) u0 lowu
      (fun l => (gap₂.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l)
      (fun l => sub_mem (lowRow (gap₂.mask hA) l) (lowRow (slab.mask hA) l)) lowTop l (by omega)
    exact sub_eq_zero.1 z
  have lower : γ₀ * (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) +
      γ₁ * (∑ l, ((gap₁.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (R + n) l.val) = 0 := by
    simpa only [top, sub_self, zero_mul, sum_const_zero, add_zero] using eq
  have normalized : (γ₀ / γ₁) * (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) +
      (∑ l, ((gap₁.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (R + n) l.val) = 0 := by
    apply (mul_left_inj' γ₁0).mp
    rw [zero_mul]
    field_simp [γ₁0]
    linear_combination lower
  have stops (W : WeakMask M) : (W.stopFrom w).val < R + n := by
    have := (W.stopFrom w).isLt
    omega
  have tail := two_level_cancel_wide hA wide₁ gap₀ gap₁ slab w (stops _) (stops _) (stops _)
    (γ₀ / γ₁) (div_ne_zero γ₀0 γ₁0) lowRatio normalized
  exact ⟨top, tail.1, tail.2⟩

/-- The two actual adjacent endings supply the three low measured ratios needed
for the two separations; the later normalization is `c₀/c₁`, not a discarded term. -/
theorem three_level_ratio_lows (hA : IsConnectedSkew A) (c : ℕ → HField)
    (n0 : 0 < n) (R0 : 0 < R) (RS : R < S) (cutR : IsCut A R) (cutS : IsCut A S)
    (Etop : Ending (uS hA) c (fun i => if i = 0 then 0 else if i = 1 then R else S) 0 2)
    (Emid : Ending (uS hA) c (fun i => if i = 0 then 0 else if i = 1 then R else S) 0 1)
    (c₁ : c 1 ≠ 0) (c₂ : c 2 ≠ 0) :
    c 0 / c 2 ∈ lettersBefore (S + n) ∧ c 1 / c 2 ∈ lettersBefore (S + n) ∧
      (c 0 / c 2) / (c 1 / c 2) ∈ lettersBefore (R + n) := by
  let rem : ℕ → ℕ := fun i => if i = 0 then 0 else if i = 1 then R else S
  have rem0 : rem 0 = 0 := by simp [rem]
  have rem1 : rem 1 = R := by simp [rem]
  have rem2 : rem 2 = S := by simp [rem]
  have leTop : ∀ h ∈ Icc 0 2, rem h ≤ rem 2 := by
    intro h hh
    simp only [rem, rem2]
    split_ifs <;> omega
  have injTop : Set.InjOn rem (Icc 0 2 : Finset ℕ) := by
    intro a ha b hb eq
    have ha' := mem_Icc.1 (show a ∈ Icc 0 2 from ha)
    have hb' := mem_Icc.1 (show b ∈ Icc 0 2 from hb)
    simp only [rem] at eq
    split_ifs at eq <;> omega
  have leMid : ∀ h ∈ Icc 0 1, rem h ≤ rem 1 := by
    intro h hh
    simp only [mem_Icc] at hh
    simp only [rem, rem1]
    split_ifs <;> omega
  have injMid : Set.InjOn rem (Icc 0 1 : Finset ℕ) := by
    intro a ha b hb eq
    have ha' := mem_Icc.1 (show a ∈ Icc 0 1 from ha)
    have hb' := mem_Icc.1 (show b ∈ Icc 0 1 from hb)
    simp only [rem] at eq
    split_ifs at eq <;> omega
  have Etop' : Ending (uS hA) c rem 0 2 := Etop
  have Emid' : Ending (uS hA) c rem 0 1 := Emid
  have e₀ := ending_ratios_before_gap hA Etop' (by simpa only [rem2] using cutS) n0
    leTop injTop 0 (mem_Icc.2 ⟨by omega, by omega⟩)
  have e₁ := ending_ratios_before_gap hA Etop' (by simpa only [rem2] using cutS) n0
    leTop injTop 1 (mem_Icc.2 ⟨by omega, by omega⟩)
  have em := ending_ratios_before_gap hA Emid' (by simpa only [rem1] using cutR) n0
    leMid injMid 0 (mem_Icc.2 ⟨by omega, by omega⟩)
  refine ⟨by simpa only [rem2] using e₀, by simpa only [rem2] using e₁, ?_⟩
  have re : (c 0 / c 2) / (c 1 / c 2) = c 0 / c 1 := by
    field_simp
  rw [re]
  simpa only [rem1] using em

/-- The physical three-row column and its two adjacent endings supply the full
three-level cancellation and the true-date scalar in the separated-width case. -/
theorem three_level_true_scalar_wide {N G C : ℕ} (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G C) (initial : IsCut A C) (col : Fin (C + 1))
    (n0 : 0 < n) (R0 : 0 < R) (RS : R < S) (Sc : S ≤ col.val)
    (wide₁ : M < R) (wide₂ : R + M < S)
    (gap₀ : CutGap A n M) (gap₁ : CutGap A (R + n) M) (gap₂ : CutGap A (S + n) M)
    (slab : CutGap A (G + (col.val + n)) M) (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY A ↔
      col.val + n + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX A ↔
      col.val + n + x ∈ boundaryX A))
    (post : columnDifference hA hN G C col (col.val + n) ≠ 0)
    (lead₀ : columnDifference hA hN G C col col.val ≠ 0)
    (lead₁ : columnDifference hA hN G C col (col.val - R) ≠ 0)
    (lead₂ : columnDifference hA hN G C col (col.val - S) ≠ 0)
    (least : ∀ y < col.val - S, columnDifference hA hN G C col y = 0)
    (chain : ∀ y, col.val - S ≤ y → y < col.val + n →
      y ≠ col.val → y ≠ col.val - R → y ≠ col.val - S →
      columnDifference hA hN G C col y = 0)
    (w : Fin (M + 1))
    (measured : columnDifference hA hN G C col (col.val + n + w.val) = 0)
    (cutR : IsCut A R) (cutS : IsCut A S)
    (Etop : Ending (uS hA)
      (fun i => columnDifference hA hN G C col
        (col.val - (if i = 0 then 0 else if i = 1 then R else S)))
      (fun i => if i = 0 then 0 else if i = 1 then R else S) 0 2)
    (Emid : Ending (uS hA)
      (fun i => columnDifference hA hN G C col
        (col.val - (if i = 0 then 0 else if i = 1 then R else S)))
      (fun i => if i = 0 then 0 else if i = 1 then R else S) 0 1) :
    (gap₂.mask hA).stopPostRow (uS hA) w 0 = (slab.mask hA).stopPostRow (uS hA) w 0 ∧
    (gap₁.mask hA).stopPostRow (uS hA) w 0 = (slab.mask hA).stopPostRow (uS hA) w 0 ∧
    (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) = 0 := by
  let c : ℕ → HField := fun i => columnDifference hA hN G C col
    (col.val - (if i = 0 then 0 else if i = 1 then R else S))
  have c0 : c 0 = columnDifference hA hN G C col col.val := by simp [c]
  have c1 : c 1 = columnDifference hA hN G C col (col.val - R) := by simp [c]
  have c2 : c 2 = columnDifference hA hN G C col (col.val - S) := by simp [c]
  have lows := three_level_ratio_lows hA c n0 R0 RS cutR cutS Etop Emid
    (by simpa only [c1] using lead₁) (by simpa only [c2] using lead₂)
  have e := three_level_fitted_force hA hN head initial col n0 R0 RS Sc gap₀ gap₁ gap₂ slab
    fits sameY sameX post lead₂ least chain w measured
  refine three_level_wide_cancel hA wide₁ wide₂ gap₀ gap₁ gap₂ slab w
    (c 0 / c 2) (c 1 / c 2) (div_ne_zero ?_ ?_) (div_ne_zero ?_ ?_)
    lows.1 lows.2.1 lows.2.2 ?_
  · simpa only [c1] using lead₁
  · simpa only [c2] using lead₂
  · simpa only [c0] using lead₀
  · simpa only [c2] using lead₂
  · simpa only [c0, c1, c2] using e

/-- Direct turned `p=n+v` loss for the three-level separated-width case. The two
adjacent ending lines are both retained; no row is assumed equal. -/
theorem lossPaid_of_three_level_wide {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}
    {s₁ s₂ s t a G C Q L : ℕ} {W₁ W₂ : WeakMask L} {o : Fin (L + 1)}
    (Z : ZeroRows hX N s₁ s₂ a W₁ W₂ o)
    (order : s = s₁ ∧ t = s₂ ∨ s = s₂ ∧ t = s₁)
    (head : CutGap (rotate X) G C) (initial : IsCut (rotate X) C) (col : Fin (C + 1))
    (n0 : 0 < n) (R0 : 0 < R) (RS : R < S) (Sc : S ≤ col.val)
    (wide₁ : M < R) (wide₂ : R + M < S)
    (gap₀ : CutGap (rotate X) n M) (gap₁ : CutGap (rotate X) (R + n) M)
    (gap₂ : CutGap (rotate X) (S + n) M)
    (slab : CutGap (rotate X) (G + (col.val + n)) M) (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY (rotate X) ↔
      col.val + n + x ∈ boundaryY (rotate X)))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX (rotate X) ↔
      col.val + n + x ∈ boundaryX (rotate X)))
    (post : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val + n) ≠ 0)
    (lead₀ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col col.val ≠ 0)
    (lead₁ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val - R) ≠ 0)
    (lead₂ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val - S) ≠ 0)
    (least : ∀ y < col.val - S,
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0)
    (chain : ∀ y, col.val - S ≤ y → y < col.val + n →
      y ≠ col.val → y ≠ col.val - R → y ≠ col.val - S →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0)
    (w : Fin (M + 1)) (w0 : 0 < w.val)
    (shortGap : ((gap₀.mask (isConnectedSkew_rotate hX)).stopFrom w).val < n)
    (shortSlab : ((slab.mask (isConnectedSkew_rotate hX)).stopFrom w).val < n)
    (measured : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
      (col.val + n + w.val) = 0)
    (cutR : IsCut (rotate X) R) (cutS : IsCut (rotate X) S)
    (Etop : Ending (uS (isConnectedSkew_rotate hX))
      (fun i => columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
        (col.val - (if i = 0 then 0 else if i = 1 then R else S)))
      (fun i => if i = 0 then 0 else if i = 1 then R else S) 0 2)
    (Emid : Ending (uS (isConnectedSkew_rotate hX))
      (fun i => columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
        (col.val - (if i = 0 then 0 else if i = 1 then R else S)))
      (fun i => if i = 0 then 0 else if i = 1 then R else S) 0 1)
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
  have scalar := (three_level_true_scalar_wide (isConnectedSkew_rotate hX) (span_turn hN)
    head initial col n0 R0 RS Sc wide₁ wide₂ gap₀ gap₁ gap₂ slab fits sameY sameX
    post lead₀ lead₁ lead₂ least chain w measured cutR cutS Etop Emid).2.2
  have Z' := zeroRows_of_true_date_short_scalar (isConnectedSkew_rotate hX) n0 gap₀ slab
    window same₁Y same₁X same₂Y same₂X end₁ end₂ w shortGap shortSlab scalar
  refine ⟨w0, by have := w.isLt; omega, ?_⟩
  exact lossPaid_of_true_turn_date Z order Z' room₁ room₂ s₁N s₂N cut₁ cut₂ base₁ base₂ pQ

end SkewExistenceAyb.DescLoad
