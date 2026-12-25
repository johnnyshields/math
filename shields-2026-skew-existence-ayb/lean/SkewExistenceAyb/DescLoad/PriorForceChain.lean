/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceSelectedWideTurn

/-! # The finite fitted force chain

Every selected level retains its own actual dated gap and measured coefficient.
The descent removes a later term only after separation has proved its whole row zero.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N G C n M : ℕ}

/-- The finite actual force sum descends through every genuine ending when successive
dates are separated by the full fitted force width `M+1`. At the bottom it gives the
true scalar at date `rem j + n`; no bottom zero row is assumed. -/
theorem physical_chain_wide_descent (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G C) (initial : IsCut A C) (col : Fin (C + 1))
    {j k : ℕ} (jk : j ≤ k) (n0 : 0 < n) (rem : ℕ → ℕ)
    (bounds : ∀ i ∈ Icc j k, rem i ≤ col.val)
    (incr : ∀ i ∈ Icc j k, ∀ l ∈ Icc j k, i < l → rem i < rem l)
    (spacing : ∀ h i, j ≤ h → h < i → i ≤ k → rem h + (M + 1) ≤ rem i)
    (gaps : ∀ i ∈ Icc j k, CutGap A (rem i + n) M)
    (slab : CutGap A (G + (col.val + n)) M) (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY A ↔
      col.val + n + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX A ↔
      col.val + n + x ∈ boundaryX A))
    (post : columnDifference hA hN G C col (col.val + n) ≠ 0)
    (active : ∀ i ∈ Icc j k, columnDifference hA hN G C col (col.val - rem i) ≠ 0)
    (least : ∀ y < col.val - rem k, columnDifference hA hN G C col y = 0)
    (chain : ∀ y, col.val - rem k ≤ y → y < col.val + n →
      (∀ i ∈ Icc j k, col.val - rem i ≠ y) → columnDifference hA hN G C col y = 0)
    (cuts : ∀ i ∈ Icc j k, j < i → IsCut A (rem i))
    (endings : ∀ i ∈ Icc j k, j < i → Nonempty (Ending (uS hA)
      (fun h => columnDifference hA hN G C col (col.val - rem h)) rem j i))
    (w : Fin (M + 1))
    (measured : columnDifference hA hN G C col (col.val + n + w.val) = 0) :
    (∀ i (hi : i ∈ Icc j k), j < i →
      ((gaps i hi).mask hA).stopPostRow (uS hA) w 0 =
        (slab.mask hA).stopPostRow (uS hA) w 0) ∧
    (∑ l, (((gaps j (mem_Icc.2 ⟨le_rfl, jk⟩)).mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (rem j + n) l.val) = 0 := by
  classical
  let date : ℕ → ℕ := fun i => rem i + n
  let c : ℕ → HField := fun i => columnDifference hA hN G C col (col.val - rem i)
  let W : ℕ → WeakMask M := fun i => if hi : i ∈ Icc j k then (gaps i hi).mask hA else slab.mask hA
  have W_eq (i : ℕ) (hi : i ∈ Icc j k) : W i = (gaps i hi).mask hA := by
    simp only [W, dite_eq_left hi]
  have rate : ∀ i ∈ Icc j k, ∀ h ∈ Icc j i, rem h ≤ rem i := by
    intro i hi h hh
    rcases eq_or_lt_of_le (mem_Icc.1 hh).2 with rfl | lt
    · exact le_rfl
    · exact (incr h (mem_Icc.2 ⟨(mem_Icc.1 hh).1, (mem_Icc.1 hh).2.trans (mem_Icc.1 hi).2⟩)
        i hi lt).le
  have inj : ∀ i ∈ Icc j k, Set.InjOn rem (Icc j i : Finset ℕ) := by
    intro i hi a ha b hb eq
    have ha' := mem_Icc.1 (show a ∈ Icc j i from ha)
    have hb' := mem_Icc.1 (show b ∈ Icc j i from hb)
    have ai : a ∈ Icc j k := mem_Icc.2 ⟨ha'.1, ha'.2.trans (mem_Icc.1 hi).2⟩
    have bi : b ∈ Icc j k := mem_Icc.2 ⟨hb'.1, hb'.2.trans (mem_Icc.1 hi).2⟩
    rcases lt_trichotomy a b with lt | rfl | lt
    · exact (incr a ai b bi lt).ne.elim eq
    · rfl
    · exact (incr b bi a ai lt).ne.elim eq.symm
  have ratio : columnRatio (columnDifference hA hN G C col) (col.val + n) w.val = 0 := by
    rw [columnRatio, measured, zero_div]
  have topRaw := top_of_placed_column hA hN head initial col jk n0 rem bounds incr gaps slab fits
    sameY sameX post (active k (mem_Icc.2 ⟨jk, le_rfl⟩)) least chain w
  rw [ratio] at topRaw
  have top : ∑ h ∈ Icc j k, c h / c k * ∑ l : Fin (M + 1),
      ((W h).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (date h) l.val = 0 := by
    rw [← sum_attach]
    refine (sum_congr rfl fun i _ => ?_).trans topRaw
    simp only [W_eq i.val i.property, c, date]
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have result := upper_rows (m := M + 1) jk c date (uS hA)
    (fun h l => (W h).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) u0
    (by
      intro h hj hk
      have hi : h ∈ Icc j k := mem_Icc.2 ⟨hj, hk⟩
      exact unit_low_before hA (gaps h hi).pos (gaps h hi).before)
    (by intro h hj hk; exact active h (mem_Icc.2 ⟨hj, hk⟩))
    (by intro h hj hk; change 0 < rem h + n; omega)
    (by
      intro h i ji ik jh hi
      have ii : i ∈ Icc j k := mem_Icc.2 ⟨by omega, ik⟩
      obtain ⟨E⟩ := endings i ii ji
      have e := ending_ratios_before_gap hA E (cuts i ii ji) n0 (rate i ii) (inj i ii)
        h (mem_Icc.2 ⟨jh, hi⟩)
      exact e)
    (by
      intro h i ji ik jh hi l
      have ii : i ∈ Icc j k := mem_Icc.2 ⟨by omega, ik⟩
      have sp := spacing j i le_rfl ji ik
      have dpos : 0 < rem i + n := by omega
      have low := unit_low_before hA dpos (gaps i ii).before
      have inv := unit_inv_low (uS hA) u0 low
      have short (V : WeakMask M) : (V.stopFrom w).val < rem i + n := by
        have := (V.stopFrom w).isLt
        omega
      have row (V : WeakMask M) : V.stopPostRow (uS hA) w 0 l ∈ lettersBefore (rem i + n) :=
        stopPostRow_low V _ _ _ (short V) (fun x hx => inv x (by have := w.isLt; omega))
          (zero_mem _) l
      exact sub_mem (row (W h)) (row (slab.mask hA)))
    (by intro h i hj hi ik; change rem h + n + (M + 1) ≤ rem i + n; have := spacing h i hj hi ik; omega)
    top
  refine ⟨?_, ?_⟩
  · intro i hi ji
    have eq := result.1 i ji (mem_Icc.1 hi).2
    rw [W_eq i hi] at eq
    funext l
    have e := congrFun eq l
    exact sub_eq_zero.1 e
  · simpa only [W_eq j (mem_Icc.2 ⟨le_rfl, jk⟩), date] using result.2

/-- When the actual bottom remainder is zero, the whole finite-chain descent feeds
the true-date zero-row construction directly. The before-date window and all four
label equalities are on the actual two placements. -/
theorem zeroRows_of_physical_wide_chain (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G C) (initial : IsCut A C) (col : Fin (C + 1))
    {j k s t : ℕ} (jk : j ≤ k) (n0 : 0 < n) (rem : ℕ → ℕ) (bottom : rem j = 0)
    (bounds : ∀ i ∈ Icc j k, rem i ≤ col.val)
    (incr : ∀ i ∈ Icc j k, ∀ l ∈ Icc j k, i < l → rem i < rem l)
    (spacing : ∀ h i, j ≤ h → h < i → i ≤ k → rem h + (M + 1) ≤ rem i)
    (gaps : ∀ i ∈ Icc j k, CutGap A (rem i + n) M)
    (slab : CutGap A (G + (col.val + n)) M) (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY A ↔
      col.val + n + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX A ↔
      col.val + n + x ∈ boundaryX A))
    (post : columnDifference hA hN G C col (col.val + n) ≠ 0)
    (active : ∀ i ∈ Icc j k, columnDifference hA hN G C col (col.val - rem i) ≠ 0)
    (least : ∀ y < col.val - rem k, columnDifference hA hN G C col y = 0)
    (chain : ∀ y, col.val - rem k ≤ y → y < col.val + n →
      (∀ i ∈ Icc j k, col.val - rem i ≠ y) → columnDifference hA hN G C col y = 0)
    (cuts : ∀ i ∈ Icc j k, j < i → IsCut A (rem i))
    (endings : ∀ i ∈ Icc j k, j < i → Nonempty (Ending (uS hA)
      (fun h => columnDifference hA hN G C col (col.val - rem h)) rem j i))
    (w : Fin (M + 1))
    (measured : columnDifference hA hN G C col (col.val + n + w.val) = 0)
    (shortGap : (((gaps j (mem_Icc.2 ⟨le_rfl, jk⟩)).mask hA).stopFrom w).val < n)
    (shortSlab : ((slab.mask hA).stopFrom w).val < n)
    (window : Window hA N s t n)
    (same₁Y : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY A ↔ s + n + x ∈ boundaryY A))
    (same₁X : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX A ↔ s + n + x ∈ boundaryX A))
    (same₂Y : ∀ x ≤ M, (n + x ∈ boundaryY A ↔ t + n + x ∈ boundaryY A))
    (same₂X : ∀ x ≤ M, (n + x ∈ boundaryX A ↔ t + n + x ∈ boundaryX A))
    (end₁ : s + n + M < N) (end₂ : t + n + M < N) :
    ZeroRows hA N s t n (slab.mask hA) ((gaps j (mem_Icc.2 ⟨le_rfl, jk⟩)).mask hA) w := by
  let gap₀ : CutGap A n M := by simpa only [bottom, zero_add] using gaps j (mem_Icc.2 ⟨le_rfl, jk⟩)
  have scalar := (physical_chain_wide_descent hA hN head initial col jk n0 rem bounds incr spacing
    gaps slab fits sameY sameX post active least chain cuts endings w measured).2
  have scalar' : ∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val = 0 := by
    simpa only [gap₀, bottom, zero_add] using scalar
  have short' : ((gap₀.mask hA).stopFrom w).val < n := by
    simpa only [gap₀, bottom, zero_add] using shortGap
  have result := zeroRows_of_true_date_short_scalar hA n0 gap₀ slab window same₁Y same₁X
    same₂Y same₂X end₁ end₂ w short' shortSlab scalar'
  simpa only [gap₀, bottom, zero_add] using result

/-- The true-date negative response and `LossPaid` for a finite wide chain. Its
physical endings and cuts are retained at every level. -/
theorem lossPaid_of_physical_wide_chain {X : Diagram} {hX : IsConnectedSkew X} {hN : span X = N}
    {s₁ s₂ s t a L j k Q : ℕ} {W₁ W₂ : WeakMask L} {o : Fin (L + 1)}
    (Z : ZeroRows hX N s₁ s₂ a W₁ W₂ o)
    (order : s = s₁ ∧ t = s₂ ∨ s = s₂ ∧ t = s₁)
    (head : CutGap (rotate X) G C) (initial : IsCut (rotate X) C) (col : Fin (C + 1))
    (jk : j ≤ k) (n0 : 0 < n) (rem : ℕ → ℕ) (bottom : rem j = 0)
    (bounds : ∀ i ∈ Icc j k, rem i ≤ col.val)
    (incr : ∀ i ∈ Icc j k, ∀ l ∈ Icc j k, i < l → rem i < rem l)
    (spacing : ∀ h i, j ≤ h → h < i → i ≤ k → rem h + (M + 1) ≤ rem i)
    (gaps : ∀ i ∈ Icc j k, CutGap (rotate X) (rem i + n) M)
    (slab : CutGap (rotate X) (G + (col.val + n)) M) (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY (rotate X) ↔
      col.val + n + x ∈ boundaryY (rotate X)))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX (rotate X) ↔
      col.val + n + x ∈ boundaryX (rotate X)))
    (post : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val + n) ≠ 0)
    (active : ∀ i ∈ Icc j k,
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val - rem i) ≠ 0)
    (least : ∀ y < col.val - rem k,
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0)
    (chain : ∀ y, col.val - rem k ≤ y → y < col.val + n →
      (∀ i ∈ Icc j k, col.val - rem i ≠ y) →
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0)
    (cuts : ∀ i ∈ Icc j k, j < i → IsCut (rotate X) (rem i))
    (endings : ∀ i ∈ Icc j k, j < i → Nonempty (Ending (uS (isConnectedSkew_rotate hX))
      (fun h => columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
        (col.val - rem h)) rem j i))
    (w : Fin (M + 1)) (w0 : 0 < w.val)
    (measured : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
      (col.val + n + w.val) = 0)
    (shortGap : (((gaps j (mem_Icc.2 ⟨le_rfl, jk⟩)).mask (isConnectedSkew_rotate hX)).stopFrom w).val < n)
    (shortSlab : ((slab.mask (isConnectedSkew_rotate hX)).stopFrom w).val < n)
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
    0 < w.val ∧ (j < k → w.val < rem (j + 1)) ∧
      LossPaid hX hN s₁ s₂ a (n + w.val) o.val := by
  have Z' := zeroRows_of_physical_wide_chain (isConnectedSkew_rotate hX) (span_turn hN)
    head initial col jk n0 rem bottom bounds incr spacing gaps slab fits sameY sameX post active
    least chain cuts endings w measured shortGap shortSlab window same₁Y same₁X same₂Y same₂X end₁ end₂
  refine ⟨w0, ?_, ?_⟩
  · intro jk'
    have sp := spacing j (j + 1) le_rfl (by omega) (by omega)
    have := w.isLt
    omega
  · exact lossPaid_of_true_turn_date Z order Z' room₁ room₂ s₁N s₂N cut₁ cut₂ base₁ base₂ pQ

/-- An overlapping test can still be separated if the *combined* preceding
contribution is low at the current date. This is one scalar low-letter relation;
individual earlier force terms need not be low or vanish. -/
theorem physical_overlap_level_of_low_prior (hA : IsConnectedSkew A)
    {d s : ℕ} (gap : CutGap A d M) (slab : CutGap A s M) (w : Fin (M + 1))
    (shortGap : ((gap.mask hA).stopFrom w).val < d)
    (shortSlab : ((slab.mask hA).stopFrom w).val < d)
    (β prior : HField) (β0 : β ≠ 0) (lowβ : β ∈ lettersBefore d)
    (lowPrior : prior ∈ lettersBefore d)
    (equation : β * (∑ l, ((gap.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) d l.val) + prior = 0) :
    (gap.mask hA).stopPostRow (uS hA) w 0 = (slab.mask hA).stopPostRow (uS hA) w 0 := by
  have d0 : 0 < d := gap.pos
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have low := unit_low_before hA d0 gap.before
  have inv := unit_inv_low (uS hA) u0 low
  have wl : w.val < d := by have := ((gap.mask hA).stopFrom_spec w).1; omega
  have row (V : WeakMask M) (stop : (V.stopFrom w).val < d) (l : Fin (M + 1)) :
      V.stopPostRow (uS hA) w 0 l ∈ lettersBefore d :=
    stopPostRow_low V _ _ _ stop (fun x hx => inv x (by omega)) (zero_mem _) l
  have eqSum : (∑ l, ((gap.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) d l.val) = -prior / β := by
    apply (eq_div_iff β0).2
    simpa only [mul_comm] using eq_neg_of_add_eq_zero_left equation
  have lowSum : (∑ l, ((gap.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) d l.val)
        ∈ lettersBefore d := by
    rw [eqSum]
    exact div_mem (neg_mem lowPrior) lowβ
  funext l
  have e := force_separation_from d0 le_rfl (uS hA) u0 low
    (fun l => (gap.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l)
    (fun l => sub_mem (row (gap.mask hA) shortGap l) (row (slab.mask hA) shortSlab l))
    lowSum l (by omega)
  exact sub_eq_zero.1 e

end SkewExistenceAyb.DescLoad
