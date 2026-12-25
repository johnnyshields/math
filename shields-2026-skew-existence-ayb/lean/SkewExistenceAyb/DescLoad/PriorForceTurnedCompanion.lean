/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceSuffixMeasured
import SkewExistenceAyb.Prefix.Inputs

/-! # A nonliteral companion on the genuine turn

The two selected turned rows are read at their actual reflected kernel addresses.
The companion cap is reconstructed from the actual ending mask and its head-one
input, not from a literal match with the initial mask. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.Coefficient
open PowerSeries (coeff X)
open SkewExistenceAyb.ClosingColumn

variable {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}

/-- The actual turned measured column at a fitted row is the difference of the
opposite word's two reflected and transposed kernel entries. -/
theorem turned_fitted_column_read {G C : ℕ} (col : Fin (C + 1)) {y : ℕ}
    (yC : y ≤ C) (gcol : G + col.val ≤ N) (gy : G + y ≤ N) :
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y =
      kernelEntry hX hN (N - (G + col.val)) (N - (G + y)) -
      kernelEntry hX hN (N - col.val) (N - y) := by
  have colN : col.val ≤ N := by omega
  have yN : y ≤ N := by omega
  rw [columnDifference, ite_eq_left yC]
  have one := kernelEntry_turn (hX := hX) (hN := hN) (span_turn hN)
    (i := N - (G + col.val)) (j := N - (G + y)) (by omega) (by omega)
  have two := kernelEntry_turn (hX := hX) (hN := hN) (span_turn hN)
    (i := N - col.val) (j := N - y) (by omega) (by omega)
  rw [show N - (N - (G + y)) = G + y by omega,
    show N - (N - (G + col.val)) = G + col.val by omega] at one
  rw [show N - (N - y) = y by omega, show N - (N - col.val) = col.val by omega] at two
  rw [one, two]

/-- Both turned weights and their exact ratio are read on the original fitted
kernel rectangle; the denominator's nonvanishing is a physical inequality. -/
theorem turned_two_weight_ratio {G C : ℕ} (col : Fin (C + 1)) {a : ℕ}
    (ac : a ≤ col.val) (gcol : G + col.val ≤ N)
    (actual₀ : kernelEntry hX hN (N - (G + col.val)) (N - (G + col.val)) ≠
      kernelEntry hX hN (N - col.val) (N - col.val))
    (actual₁ : kernelEntry hX hN (N - (G + col.val)) (N - (G + a)) ≠
      kernelEntry hX hN (N - col.val) (N - a)) :
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col col.val ≠ 0 ∧
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col a ≠ 0 ∧
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col col.val /
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col a =
      (kernelEntry hX hN (N - (G + col.val)) (N - (G + col.val)) -
        kernelEntry hX hN (N - col.val) (N - col.val)) /
      (kernelEntry hX hN (N - (G + col.val)) (N - (G + a)) -
        kernelEntry hX hN (N - col.val) (N - a)) := by
  have cC : col.val ≤ C := by have := col.isLt; omega
  have aC : a ≤ C := ac.trans cC
  have ga : G + a ≤ N := by omega
  have e₀ := turned_fitted_column_read (hX := hX) (hN := hN) col cC gcol gcol
  have e₁ := turned_fitted_column_read (hX := hX) (hN := hN) col aC gcol ga
  refine ⟨?_, ?_, ?_⟩
  · rw [e₀]; exact sub_ne_zero.mpr actual₀
  · rw [e₁]; exact sub_ne_zero.mpr actual₁
  · rw [e₀, e₁]

/-- The real ending itself supplies a connected cap: its two boundary masks and
all input coefficients through `R` are those of the measured ending. -/
theorem turned_ending_produces_cap {G C R : ℕ} (col : Fin (C + 1))
    (E : Ending (uS (isConnectedSkew_rotate hX))
      (fun i => columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
        (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1) :
    ∃ (P : Diagram) (hP : IsConnectedSkew P), span P = R + 1 ∧
      (∀ x : Fin (R + 1),
        (wordY P x.val = if x ∈ E.S then 1 else 0) ∧
        (wordX P x.val = if x ∈ E.P then 1 else 0) ∧
        coeff x.val (uS hP) = coeff x.val E.V) ∧
      PowerSeries.X ^ (R + 1) ∣ uS hP - E.V := by
  have head : vec R E.V 0 = 1 := by simpa only [vec, Fin.val_zero] using E.head
  obtain ⟨P, hP, spanP, labels, -⟩ := word_of_mask E.excess E.mem head
  refine ⟨P, hP, spanP, ?_, ?_⟩
  · intro x
    obtain ⟨a, b, c⟩ := labels x
    exact ⟨a, b, by simpa only [uS, PowerSeries.coeff_mk, vec] using c⟩
  · apply PowerSeries.X_pow_dvd_iff.2
    intro t ht
    rw [map_sub, sub_eq_zero, uS, PowerSeries.coeff_mk]
    have e := (labels ⟨t, ht⟩).2.2
    simpa only [vec] using e

/-- On the genuine turn, the two measured nonzero factors produce a real connected
cap and a nonzero first input discrepancy with the exact normalized column ratio. -/
theorem turned_ending_companion {G C R : ℕ} (col : Fin (C + 1))
    (lead₀ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col col.val ≠ 0)
    (lead₁ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val - R) ≠ 0)
    (E : Ending (uS (isConnectedSkew_rotate hX))
      (fun i => columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
        (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1) :
    ∃ (P : Diagram) (hP : IsConnectedSkew P), span P = R + 1 ∧
      (∀ x : Fin (R + 1),
        (wordY P x.val = if x ∈ E.S then 1 else 0) ∧
        (wordX P x.val = if x ∈ E.P then 1 else 0) ∧
        coeff x.val (uS hP) = coeff x.val E.V) ∧
      (∀ t < R, uA hP t = uA (isConnectedSkew_rotate hX) t) ∧
      uA hP R - uA (isConnectedSkew_rotate hX) R =
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col col.val /
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val - R) ∧
      uA hP R - uA (isConnectedSkew_rotate hX) R ≠ 0 := by
  obtain ⟨P, hP, spanP, labels, read⟩ :=
    turned_ending_produces_cap (hX := hX) (hN := hN) col E
  have difference := two_level_ending_cap_discrepancy (isConnectedSkew_rotate hX) (span_turn hN)
    hP col lead₀ lead₁ E read
  refine ⟨P, hP, spanP, labels, ?_, ?_, ?_⟩
  · intro t ht
    simpa only [uS, PowerSeries.coeff_mk] using difference.1 t ht
  · simpa only [uS, PowerSeries.coeff_mk] using difference.2.1
  · simpa only [uS, PowerSeries.coeff_mk, sub_ne_zero] using difference.2.2

/-- Padding the genuine ending cap to the turn's span preserves its fitted inputs
through `R`. The first-coefficient theorem then produces the actual first cut and
primitive nonzero companion on the turn. -/
theorem turned_padded_companion_first_cut {G C R : ℕ} (col : Fin (C + 1))
    (room : R + 1 < N)
    (lead₀ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col col.val ≠ 0)
    (lead₁ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val - R) ≠ 0)
    (E : Ending (uS (isConnectedSkew_rotate hX))
      (fun i => columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
        (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1) :
    ∃ (P J : Diagram) (hP : IsConnectedSkew P) (hJ : IsConnectedSkew J),
      span P = R + 1 ∧ span J = N ∧
      (∀ x : Fin (R + 1), (wordY P x.val = if x ∈ E.S then 1 else 0) ∧
        (wordX P x.val = if x ∈ E.P then 1 else 0) ∧
        coeff x.val (uS hP) = coeff x.val E.V) ∧
      (∀ t ≤ R, uA hJ t = uA hP t) ∧
      1 ≤ R ∧ R < N ∧ IsCut (rotate X) (R - 1) ∧
      (∀ t < R, wordX J t = wordX (rotate X) t ∧ wordY J t = wordY (rotate X) t) ∧
      GaussUnit (uA hJ R - uA (isConnectedSkew_rotate hX) R) ∧
      uA hJ R - uA (isConnectedSkew_rotate hX) R =
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col col.val /
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val - R) := by
  obtain ⟨P, hP, spanP, labels, read⟩ :=
    turned_ending_produces_cap (hX := hX) (hN := hN) col E
  obtain ⟨J, hJ, spanJ, pad⟩ := exists_pad hP (L := N) (by omega)
  have readJ : PowerSeries.X ^ (R + 1) ∣ uS hJ - E.V := by
    apply PowerSeries.X_pow_dvd_iff.2
    intro t ht
    rw [map_sub, sub_eq_zero, uS, PowerSeries.coeff_mk, pad t (by omega)]
    have e := (labels ⟨t, ht⟩).2.2
    simpa only [vec, uS, PowerSeries.coeff_mk] using e
  have first := two_level_ending_produces_first_cut (isConnectedSkew_rotate hX) (span_turn hN)
    hJ (span_turn hN) spanJ col lead₀ lead₁ E readJ
  exact ⟨P, J, hP, hJ, spanP, spanJ, labels, fun t ht => pad t (by omega), first⟩

/-- A real two-row turned head gives its own `Ending` and nonliteral companion.
Both nonzero weights are read on the original diagram at the reflected and
transposed physical kernel addresses. -/
theorem turned_selected_head_produces_companion {G C : ℕ} (col : Fin (C + 1)) {a : ℕ}
    (ac : a < col.val) (room : col.val - a < a)
    (headCap : CutGap (rotate X) G col.val) (initialCap : IsCut (rotate X) col.val)
    (visible : ∀ i l : Fin (col.val + 1), i ≤ l → i ≠ 0 → l ≠ Fin.last col.val →
      kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (G + i.val) (G + l.val) =
        kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) i.val l.val)
    (actual₀ : kernelEntry hX hN (N - (G + col.val)) (N - (G + col.val)) ≠
      kernelEntry hX hN (N - col.val) (N - col.val))
    (actual₁ : kernelEntry hX hN (N - (G + col.val)) (N - (G + a)) ≠
      kernelEntry hX hN (N - col.val) (N - a))
    (least : ∀ y < a,
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0)
    (chain : ∀ y, a ≤ y → y ≤ col.val → y ≠ a → y ≠ col.val →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0) :
    ∃ (E : Ending (uS (isConnectedSkew_rotate hX))
        (fun i => columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
          (col.val - (if i = 0 then 0 else col.val - a)))
        (fun i => if i = 0 then 0 else col.val - a) 0 1)
      (P J : Diagram) (hP : IsConnectedSkew P) (hJ : IsConnectedSkew J),
      span P = (col.val - a) + 1 ∧ span J = N ∧
      (∀ x : Fin ((col.val - a) + 1), (wordY P x.val = if x ∈ E.S then 1 else 0) ∧
        (wordX P x.val = if x ∈ E.P then 1 else 0) ∧
        coeff x.val (uS hP) = coeff x.val E.V) ∧
      (∀ t ≤ col.val - a, uA hJ t = uA hP t) ∧
      1 ≤ col.val - a ∧ col.val - a < N ∧ IsCut (rotate X) (col.val - a - 1) ∧
      (∀ t < col.val - a, wordX J t = wordX (rotate X) t ∧ wordY J t = wordY (rotate X) t) ∧
      GaussUnit (uA hJ (col.val - a) - uA (isConnectedSkew_rotate hX) (col.val - a)) ∧
      uA hJ (col.val - a) - uA (isConnectedSkew_rotate hX) (col.val - a) =
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col col.val /
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col a := by
  have gcol : G + col.val ≤ N := by
    have e := headCap.after.1
    rw [span_turn hN] at e
    omega
  have c0 : col.val ≤ C := by have := col.isLt; omega
  have aC : a ≤ C := by omega
  have ga : G + a ≤ N := by omega
  have lead₀ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col col.val ≠ 0 := by
    rw [turned_fitted_column_read (hX := hX) (hN := hN) col c0 gcol gcol]
    exact sub_ne_zero.mpr actual₀
  have leadA : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col a ≠ 0 := by
    rw [turned_fitted_column_read (hX := hX) (hN := hN) col aC gcol ga]
    exact sub_ne_zero.mpr actual₁
  obtain ⟨E⟩ := two_level_ending_of_selected_rows (isConnectedSkew_rotate hX) (span_turn hN)
    col ac room headCap initialCap visible leadA least chain
  have lead₁ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
      (col.val - (col.val - a)) ≠ 0 := by simpa only [Nat.sub_sub_self (by omega : a ≤ col.val)] using leadA
  have enough : (col.val - a) + 1 < N := by
    have g0 := headCap.pos
    omega
  obtain ⟨P, J, hP, hJ, hPspan, hJspan, labels, pad, pos, lt, cut, words, primitive, value⟩ :=
    turned_padded_companion_first_cut (hX := hX) (hN := hN) col enough lead₀ lead₁ E
  refine ⟨E, P, J, hP, hJ, hPspan, hJspan, labels, pad, pos, lt, cut, words, primitive, ?_⟩
  simpa only [Nat.sub_sub_self (by omega : a ≤ col.val)] using value

/-- Two independently measured turned columns on the same admissible ordered
direction cancel their entire common residual, including the low strip. The
remaining two terms are read only inside both fitted physical heads. -/
theorem turned_ordered_columns_clear_residual {G C G' C' B c e z x t p q : ℕ}
    (col : Fin (C + 1)) (col' : Fin (C' + 1)) (Q : ℕ → ZMod B → HField)
    (fit : x + t ≤ C) (fit' : x + t ≤ C') (phys : G + (x + t) ≤ N)
    (phys' : G' + (x + t) ≤ N)
    (first : ColumnDirections B c e z x Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col))
    (second : ColumnDirections B c e z x Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C' col'))
    (tz : t < z) (h : ℤ)
    (h₁ : 1 ≤ (e : ℤ) + h) (h₂ : (e : ℤ) + h ≤ B)
    (h₃ : 0 < (x + t : ℤ) + h) (h₄ : (x + t : ℤ) + h < B + ((c : ℤ) - e))
    (h₅ : ¬(B : ℤ) ∣ (x + t : ℤ) + h) (h₆ : (e : ℤ) + h ≠ c)
    (p0 : 0 < p) (pK : p ≤ x + t) (q0 : 0 < q) (qK : q ≤ x + t) (pq : p ≠ q)
    (otherP : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C' col' p = 0)
    (otherQ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C' col' q = 0)
    (sameRest : ∀ y ∈ Ioc 0 (x + t), y ≠ p → y ≠ q →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y =
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C' col' y) :
    x + t ≤ C ∧ x + t ≤ C' ∧ G + (x + t) ≤ N ∧ G' + (x + t) ≤ N ∧
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p *
        (Q (x + t - p) ((h : ZMod B) + p) - Q (x + t - p) (h : ZMod B)) +
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col q *
        (Q (x + t - q) ((h : ZMod B) + q) - Q (x + t - q) (h : ZMod B)) = 0 := by
  let W := columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
  let V := columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C' col'
  let F : ℕ → HField := fun y => (W y - V y) *
    (Q (x + t - y) ((h : ZMod B) + y) - Q (x + t - y) (h : ZMod B))
  have zeroW := first t tz h h₁ h₂ h₃ h₄ h₅ h₆
  have zeroV := second t tz h h₁ h₂ h₃ h₄ h₅ h₆
  have sum0 : ∑ y ∈ Ioc 0 (x + t), F y = 0 := by
    dsimp [F]
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (zeroW.trans zeroV.symm)
  have subset : ({p, q} : Finset ℕ) ⊆ Ioc 0 (x + t) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_Ioc.2 ⟨p0, pK⟩
    · exact mem_Ioc.2 ⟨q0, qK⟩
  have split : (∑ y ∈ Ioc 0 (x + t), F y) = F p + F q := by
    rw [← sum_subset subset (fun y hy hn => ?_), sum_insert (by simpa using pq), sum_singleton]
    have np : y ≠ p := fun eq => hn (by simp [eq])
    have nq : y ≠ q := fun eq => hn (by simp [eq])
    dsimp [F, W, V]
    rw [sameRest y hy np nq, sub_self, zero_mul]
  rw [split] at sum0
  have final : W p * (Q (x + t - p) ((h : ZMod B) + p) - Q (x + t - p) (h : ZMod B)) +
      W q * (Q (x + t - q) ((h : ZMod B) + q) - Q (x + t - q) (h : ZMod B)) = 0 := by
    simpa only [F, V, otherP, otherQ, sub_zero] using sum0
  exact ⟨fit, fit', phys, phys', final⟩

/-- Once the ordered-line residual is paid, the two actual readings give the
weighted equation with a nonzero denominator and non-unit rational slope. -/
theorem turned_slope_of_paid_ordered_sum {G C B K p q a b : ℕ}
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField) (h : ℤ)
    (lam : HField) (lam0 : lam ≠ 0) (a0 : 0 < a) (b0 : 0 < b) (unequal : a ≠ b)
    (weightP : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p =
      lam * (a : HField))
    (weightQ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col q =
      lam * (b : HField))
    (y₀ yS : PowerSeries HField) {J : Diagram} (hJ : IsConnectedSkew J) {r : ℕ}
    (companion : uA hJ r - uA (isConnectedSkew_rotate hX) r ≠ 0)
    (readP : Q (K - p) ((h : ZMod B) + p) - Q (K - p) (h : ZMod B) =
      coeff 0 y₀ - coeff 0 yS)
    (readQ : Q (K - q) ((h : ZMod B) + q) - Q (K - q) (h : ZMod B) =
      -(uA hJ r - uA (isConnectedSkew_rotate hX) r))
    (twoTerms : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p *
        (Q (K - p) ((h : ZMod B) + p) - Q (K - p) (h : ZMod B)) +
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col q *
        (Q (K - q) ((h : ZMod B) + q) - Q (K - q) (h : ZMod B)) = 0) :
    uA hJ r - uA (isConnectedSkew_rotate hX) r =
      algebraMap ℚ HField ((a : ℚ) / b) * (coeff 0 y₀ - coeff 0 yS) ∧
    coeff 0 y₀ - coeff 0 yS ≠ 0 ∧ ((a : ℚ) / b ≠ 1 ∧ (a : ℚ) / b ≠ -1) := by
  rw [weightP, weightQ, readP, readQ] at twoTerms
  have balanced : (a : HField) * (coeff 0 y₀ - coeff 0 yS) -
      (b : HField) * (uA hJ r - uA (isConnectedSkew_rotate hX) r) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left lam0
    linear_combination twoTerms
  have bc : (b : HField) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b0)
  have equation : uA hJ r - uA (isConnectedSkew_rotate hX) r =
      algebraMap ℚ HField ((a : ℚ) / b) * (coeff 0 y₀ - coeff 0 yS) := by
    have e : (a : HField) * (coeff 0 y₀ - coeff 0 yS) =
        (b : HField) * (uA hJ r - uA (isConnectedSkew_rotate hX) r) := sub_eq_zero.mp balanced
    calc
      uA hJ r - uA (isConnectedSkew_rotate hX) r =
          ((a : HField) * (coeff 0 y₀ - coeff 0 yS)) / (b : HField) :=
        (eq_div_iff bc).2 (by simpa only [mul_comm] using e.symm)
      _ = algebraMap ℚ HField ((a : ℚ) / b) * (coeff 0 y₀ - coeff 0 yS) := by
        push_cast
        ring
  have denom : coeff 0 y₀ - coeff 0 yS ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at equation
    exact companion equation
  have qb : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b0)
  have qpos : 0 < (a : ℚ) / b := by positivity
  have q1 : (a : ℚ) / b ≠ 1 := by
    intro e
    have same : (a : ℚ) = b := (div_eq_one_iff_eq qb).1 e
    exact unequal (by exact_mod_cast same)
  have qneg : (a : ℚ) / b ≠ -1 := by linarith
  exact ⟨equation, denom, q1, qneg⟩

/-- On an actually admissible turned column direction, retaining exactly the two
explicitly read terms yields the weighted slope. Every other fitted term is required
to be accounted for by `quiet`; no early input is silently deleted. -/
theorem turned_measured_direction_slope {G C B c e z x t p q a b : ℕ}
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField)
    (directions : ColumnDirections B c e z x Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col))
    (tz : t < z) (h : ℤ)
    (h₁ : 1 ≤ (e : ℤ) + h) (h₂ : (e : ℤ) + h ≤ B)
    (h₃ : 0 < (x + t : ℤ) + h) (h₄ : (x + t : ℤ) + h < B + ((c : ℤ) - e))
    (h₅ : ¬(B : ℤ) ∣ (x + t : ℤ) + h) (h₆ : (e : ℤ) + h ≠ c)
    (p0 : 0 < p) (pK : p ≤ x + t) (q0 : 0 < q) (qK : q ≤ x + t) (pq : p ≠ q)
    (quiet : ∀ y ∈ Ioc 0 (x + t), y ≠ p → y ≠ q →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y *
        (Q (x + t - y) ((h : ZMod B) + y) - Q (x + t - y) (h : ZMod B)) = 0)
    (lam : HField) (lam0 : lam ≠ 0) (a0 : 0 < a) (b0 : 0 < b) (unequal : a ≠ b)
    (weightP : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p =
      lam * (a : HField))
    (weightQ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col q =
      lam * (b : HField))
    (y₀ yS : PowerSeries HField) {J : Diagram} (hJ : IsConnectedSkew J) {r : ℕ}
    (companion : uA hJ r - uA (isConnectedSkew_rotate hX) r ≠ 0)
    (readP : Q (x + t - p) ((h : ZMod B) + p) - Q (x + t - p) (h : ZMod B) =
      coeff 0 y₀ - coeff 0 yS)
    (readQ : Q (x + t - q) ((h : ZMod B) + q) - Q (x + t - q) (h : ZMod B) =
      -(uA hJ r - uA (isConnectedSkew_rotate hX) r)) :
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p ≠ 0 ∧
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col q ≠ 0 ∧
    uA hJ r - uA (isConnectedSkew_rotate hX) r =
      algebraMap ℚ HField ((a : ℚ) / b) * (coeff 0 y₀ - coeff 0 yS) ∧
    coeff 0 y₀ - coeff 0 yS ≠ 0 ∧ ((a : ℚ) / b ≠ 1 ∧ (a : ℚ) / b ≠ -1) := by
  have wa : (a : HField) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt a0)
  have wb : (b : HField) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b0)
  have e := measured_slope_of_two_term_column_sum Q
    (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col)
    (directions t tz) h h₁ h₂ h₃ h₄ h₅ h₆ p0 pK q0 qK pq quiet
    lam lam0 a0 b0 unequal weightP weightQ y₀ yS (isConnectedSkew_rotate hX) hJ companion readP readQ
  exact ⟨by rw [weightP]; exact mul_ne_zero lam0 wa,
    by rw [weightQ]; exact mul_ne_zero lam0 wb, e.1, e.2.2.1, e.2.2.2⟩

end SkewExistenceAyb.DescLoad
