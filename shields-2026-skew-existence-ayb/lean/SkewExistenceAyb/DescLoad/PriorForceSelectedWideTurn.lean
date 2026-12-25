/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceSelectedEnding
import SkewExistenceAyb.DescLoad.PriorForceWideTurn

/-! # The selected two-level ending and the wide turned loss

The selected period must divide the actual column, and there must be exactly two
retained levels. The post, cut, window and labels below are physical inputs. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn
open PowerSeries (coeff)

variable {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}

/-- The genuine exactly-two-level terminal ending pays the direct true-date turned
loss in the short-stop wide case. All remaining hypotheses are comparisons or cuts on
the actual turned and original words. -/
theorem lossPaid_of_selected_wide_ending
    {s₁ s₂ s t a G C n M Q L j : ℕ} {W₁ W₂ : WeakMask L} {o : Fin (L + 1)}
    (Z : ZeroRows hX N s₁ s₂ a W₁ W₂ o)
    (order : s = s₁ ∧ t = s₂ ∨ s = s₂ ∧ t = s₁)
    (D : ColumnData) (col : Fin (C + 1)) (column : D.c = col.val) (n0 : 0 < n)
    (rows : activeRows D.c (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col) =
      (Icc j (j + 1)).image (fun i => D.site (D.t i)))
    (anti : StrictAntiOn (fun i => D.site (D.t i)) (Set.Icc j (j + 1)))
    (selected : D.t j ∣ D.c)
    (zeroAt0 : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col 0 = 0)
    (quiet : ∀ y, col.val < y → y < col.val + n →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0)
    (room : col.val - D.site (D.t (j + 1)) < D.site (D.t (j + 1)))
    (headCap : CutGap (rotate X) G col.val) (initialCap : IsCut (rotate X) col.val)
    (visible : ∀ i l : Fin (col.val + 1), i ≤ l → i ≠ 0 → l ≠ Fin.last col.val →
      kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (G + i.val) (G + l.val) =
        kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) i.val l.val)
    (head : CutGap (rotate X) G C) (initial : IsCut (rotate X) C)
    (wide : M < col.val - D.site (D.t (j + 1)))
    (gap₀ : CutGap (rotate X) n M)
    (gap₁ : CutGap (rotate X) (col.val - D.site (D.t (j + 1)) + n) M)
    (slab : CutGap (rotate X) (G + (col.val + n)) M) (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY (rotate X) ↔
      col.val + n + x ∈ boundaryY (rotate X)))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX (rotate X) ↔
      col.val + n + x ∈ boundaryX (rotate X)))
    (w : Fin (M + 1)) (w0 : 0 < w.val)
    (post : kernelEntry (isConnectedSkew_rotate hX) (span_turn hN)
      (G + (col.val + n)) (G + col.val) ≠
      kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (col.val + n) col.val)
    (measured : kernelEntry (isConnectedSkew_rotate hX) (span_turn hN)
      (G + (col.val + n + w.val)) (G + col.val) =
      kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (col.val + n + w.val) col.val)
    (cutR : IsCut (rotate X) (col.val - D.site (D.t (j + 1))))
    (k₁ k₂ : Fin (M + 1)) (wk₁ : w ≤ k₁) (wk₂ : w ≤ k₂)
    (kn₁ : k₁.val < n) (kn₂ : k₂.val < n)
    (stop₁ : IsCut (rotate X) (n + k₁.val))
    (stop₂ : IsCut (rotate X) (G + (col.val + n) + k₂.val))
    (shiftY : ∀ x ≤ n - 1, (N - t + x ∈ boundaryY (rotate X) ↔ x ∈ boundaryY (rotate X)))
    (shiftX : ∀ x ≤ n - 1, (N - t + x ∈ boundaryX (rotate X) ↔ x ∈ boundaryX (rotate X)))
    (inputs : gapS (rotate X) (N - s) (n - 1) ⊆ gapS (rotate X) 0 (n - 1))
    (tests : gapP (rotate X) 0 (n - 1) ⊆ gapP (rotate X) (N - s) (n - 1))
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
    0 < w.val ∧ w.val < col.val - D.site (D.t (j + 1)) ∧
      LossPaid hX hN s₁ s₂ a (n + w.val) o.val := by
  let A := rotate X
  let hA : IsConnectedSkew A := isConnectedSkew_rotate hX
  let hAN : span A = N := span_turn hN
  let a₀ := D.site (D.t (j + 1))
  let R := col.val - a₀
  obtain ⟨ac, activeA, activeC, support⟩ :=
    selected_two_level_physical_support hA hAN D col column rows anti selected zeroAt0 quiet
  have lead₀ : columnDifference hA hAN G C col col.val ≠ 0 := by
    rw [consecutive_fitted_address (G := G) hA hAN col le_rfl]
    exact sub_ne_zero.mpr activeC
  have lead₁ : columnDifference hA hAN G C col (col.val - R) ≠ 0 := by
    have e : col.val - R = a₀ := by dsimp [R]; omega
    rw [e, consecutive_fitted_address (G := G) hA hAN col (by omega)]
    exact sub_ne_zero.mpr activeA
  have least : ∀ y < col.val - R, columnDifference hA hAN G C col y = 0 := by
    intro y hy
    exact support y (by omega) (by omega) (by omega)
  have chain : ∀ y, col.val - R ≤ y → y < col.val + n → y ≠ col.val → y ≠ col.val - R →
      columnDifference hA hAN G C col y = 0 := by
    intro y _ hy yc ya
    exact support y hy (by dsimp [R]; omega) yc
  obtain ⟨E⟩ := terminal_chain_produces_ending hA hAN D col column n0 rows anti selected
    zeroAt0 quiet room headCap initialCap visible
  have reads := selected_post_of_physical_comparisons (G := G) hA hAN col
    (v := w.val) (by have := w.isLt; omega) post measured
  have stopG := selected_stop_of_physical_cut hA gap₀ w k₁ wk₁ kn₁ stop₁
  have stopS := selected_stop_of_physical_cut hA slab w k₂ wk₂ kn₂ stop₂
  have win : Window hA N (N - s) (N - t) n :=
    window_at_true_date hA gap₀ shiftY shiftX inputs tests (by omega) (by omega)
  exact lossPaid_of_wide_turned_two_level (R := col.val - D.site (D.t (j + 1)))
    Z order head initial col n0 (by omega) (by omega) wide gap₀ gap₁ slab fits sameY sameX reads.1 lead₀ lead₁
    least chain w w0 stopG stopS reads.2 cutR E win same₁Y same₁X same₂Y same₂X end₁ end₂
    room₁ room₂ s₁N s₂N cut₁ cut₂ base₁ base₂ pQ

/-- The missing zero-index and pre-post comparisons are exactly physical kernel
equalities at fitted addresses, not inferred from the selected ending. -/
theorem zero_and_quiet_iff_physical {A : Diagram} {N G C n : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (col : Fin (C + 1))
    (fit : col.val + n ≤ C) :
    (columnDifference hA hN G C col 0 = 0 ∧
      ∀ y, col.val < y → y < col.val + n → columnDifference hA hN G C col y = 0) ↔
    (kernelEntry hA hN G (G + col.val) = kernelEntry hA hN 0 col.val ∧
      ∀ y, col.val < y → y < col.val + n →
        kernelEntry hA hN (G + y) (G + col.val) = kernelEntry hA hN y col.val) := by
  simp only [columnDifference, ite_eq_left (Nat.zero_le C), Nat.add_zero, sub_eq_zero]
  constructor
  · rintro ⟨zero, quiet⟩
    refine ⟨zero, fun y lo hi => ?_⟩
    have e := quiet y lo hi
    rw [ite_eq_left (by omega)] at e
    exact sub_eq_zero.mp e
  · rintro ⟨zero, quiet⟩
    refine ⟨zero, fun y lo hi => ?_⟩
    rw [ite_eq_left (by omega), sub_eq_zero]
    exact quiet y lo hi

/-- A third genuine retained row contributes its own translated force. This is the
actual fitted three-level scalar, not a two-level equation with that row discarded. -/
theorem three_level_fitted_force {A : Diagram} {N G C n M R S : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G C) (initial : IsCut A C) (col : Fin (C + 1))
    (n0 : 0 < n) (R0 : 0 < R) (RS : R < S) (Sc : S ≤ col.val)
    (gap₀ : CutGap A n M) (gap₁ : CutGap A (R + n) M) (gap₂ : CutGap A (S + n) M)
    (slab : CutGap A (G + (col.val + n)) M) (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY A ↔
      col.val + n + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX A ↔
      col.val + n + x ∈ boundaryX A))
    (post : columnDifference hA hN G C col (col.val + n) ≠ 0)
    (lead₂ : columnDifference hA hN G C col (col.val - S) ≠ 0)
    (least : ∀ y < col.val - S, columnDifference hA hN G C col y = 0)
    (chain : ∀ y, col.val - S ≤ y → y < col.val + n →
      y ≠ col.val → y ≠ col.val - R → y ≠ col.val - S →
      columnDifference hA hN G C col y = 0)
    (w : Fin (M + 1))
    (measured : columnDifference hA hN G C col (col.val + n + w.val) = 0) :
    (columnDifference hA hN G C col col.val /
      columnDifference hA hN G C col (col.val - S)) *
      (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) +
    (columnDifference hA hN G C col (col.val - R) /
      columnDifference hA hN G C col (col.val - S)) *
      (∑ l, ((gap₁.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (R + n) l.val) +
      (∑ l, ((gap₂.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (S + n) l.val) = 0 := by
  let rem : ℕ → ℕ := fun i => if i = 0 then 0 else if i = 1 then R else S
  have rem0 : rem 0 = 0 := by simp [rem]
  have rem1 : rem 1 = R := by simp [rem]
  have rem2 : rem 2 = S := by simp [rem]
  have bounds : ∀ i ∈ Icc 0 2, rem i ≤ col.val := by
    intro i hi
    simp only [rem]
    split_ifs <;> omega
  have incr : ∀ i ∈ Icc 0 2, ∀ j ∈ Icc 0 2, i < j → rem i < rem j := by
    intro i hi j hj lt
    simp only [mem_Icc] at hi hj
    simp only [rem]
    split_ifs <;> omega
  let gaps : ∀ i ∈ Icc 0 2, CutGap A (rem i + n) M := fun i hi => by
    have bound := mem_Icc.1 hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · simpa only [rem0, zero_add] using gap₀
    · simpa only [rem1] using gap₁
    · simpa only [rem2] using gap₂
  have key := top_of_placed_column hA hN head initial col (j := 0) (k := 2) (by omega) n0
    rem bounds incr gaps slab fits sameY sameX post (by simpa only [rem2] using lead₂)
    (by simpa only [rem2] using least)
    (by
      intro y hy hy' no
      apply chain y (by simpa only [rem2] using hy) hy'
      · have e := no 0 (mem_Icc.2 ⟨by omega, by omega⟩)
        simpa only [rem0, Nat.sub_zero] using Ne.symm e
      · have e := no 1 (mem_Icc.2 ⟨by omega, by omega⟩)
        simpa only [rem1] using Ne.symm e
      · have e := no 2 (mem_Icc.2 ⟨by omega, by omega⟩)
        simpa only [rem2] using Ne.symm e) w
  have ratio : columnRatio (columnDifference hA hN G C col) (col.val + n) w.val = 0 := by
    rw [columnRatio, measured, zero_div]
  have eqset : (Icc 0 2 : Finset ℕ).attach =
      {⟨0, mem_Icc.2 ⟨by omega, by omega⟩⟩, ⟨1, mem_Icc.2 ⟨by omega, by omega⟩⟩,
        ⟨2, mem_Icc.2 ⟨by omega, by omega⟩⟩} := by
    ext x
    simp only [mem_attach, mem_insert, mem_singleton, true_iff, Subtype.ext_iff]
    have h := mem_Icc.1 x.property
    omega
  rw [eqset, sum_insert (by simp), sum_insert (by simp), sum_singleton] at key
  simpa only [rem0, rem1, rem2, Nat.sub_zero, zero_add, ratio, div_self lead₂, one_mul, gaps,
    ← add_assoc] using key

end SkewExistenceAyb.DescLoad
