/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.ShortWindowClosed

/-!
# An instance of `lem:short-window-row`

A word of span `19`, equal to its turn, with inputs `{0, 7, 10}` and tests `{9, 12, 19}`, satisfies
every hypothesis of `short_window_row_of_short` with `τ = i = 3`, `κ = 0`, the bases `6` and `13`
and a table `C` which is zero away from the two placements.  Both conditions on `Θ` hold, for the
word and for its turn: `Θ_3` is nonzero and `Θ_4 = Θ_5 = 0`.
-/

namespace SkewExistenceAyb.LagMarker.WitnessShort

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.LagMarker
  SkewExistenceAyb.Forces SkewExistenceAyb.History SkewExistenceAyb.LastColumn
open PowerSeries (coeff)

/-- The diagram `A` has span `N` and the words with tests `xs` and inputs `ys`. -/
private structure Spec (A : Diagram) (N : ℕ) (xs ys : Finset ℕ) : Prop where
  conn : IsConnectedSkew A
  span_eq : span A = N
  bits : ∀ k ≤ N, wordX A k = (if k ∈ xs then 1 else 0) ∧ wordY A k = if k ∈ ys then 1 else 0

variable {A : Diagram} {N : ℕ} {xs ys : Finset ℕ}

private theorem Spec.mem (h : Spec A N xs ys) (k : ℕ) :
    (k ∈ boundaryX A ↔ k ≤ N ∧ k ∈ xs) ∧ (k ∈ boundaryY A ↔ k ≤ N ∧ k ∈ ys) := by
  simp only [boundaryX, boundaryY, mem_filter, mem_range, h.span_eq, Nat.lt_succ_iff]
  constructor <;> refine and_congr_right fun hk => ?_
  · rw [(h.bits k hk).1]
    split_ifs with m <;> simp [m]
  · rw [(h.bits k hk).2]
    split_ifs with m <;> simp [m]

private theorem Spec.cut (h : Spec A N xs ys) (c : ℕ) (cN : c < N)
    (e : ∑ i ∈ range (c + 1),
      ((if i ∈ ys then (1 : ℤ) else 0) - if i ∈ xs then 1 else 0) = 1) : IsCut A c := by
  refine ⟨by rw [h.span_eq]; exact cN, ?_⟩
  unfold heightB wordHeight
  rw [← e]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [(h.bits i (by omega)).1, (h.bits i (by omega)).2]

private theorem exists_spec (N : ℕ) (xs ys : Finset ℕ)
    (word : ClosedWord N (fun k => if k ∈ xs then 1 else 0) (fun k => if k ∈ ys then 1 else 0)) :
    ∃ A : Diagram, Spec A N xs ys := by
  obtain ⟨A, hA, hs, hw, -⟩ := exists_connectedSkew_of_closedWord word
  exact ⟨A, hA, hs, hw⟩

private theorem exists_long : ∃ A : Diagram, Spec A 19 {9, 12, 19} {0, 7, 10} := by
  refine exists_spec _ _ _ ⟨by omega, by decide, by decide, fun k _ _ => ?_, fun k hk => ?_, by
    unfold wordHeight; decide⟩
  · constructor <;> split_ifs <;> simp
  · unfold wordHeight
    interval_cases k <;> decide

private theorem exists_blank : ∃ A : Diagram, Spec A 6 {6} {0} := by
  refine exists_spec _ _ _ ⟨by omega, by decide, by decide, fun k _ _ => ?_, fun k hk => ?_, by
    unfold wordHeight; decide⟩
  · constructor <;> split_ifs <;> simp
  · unfold wordHeight
    interval_cases k <;> decide

private theorem exists_marked : ∃ A : Diagram, Spec A 6 {5, 6} {0, 3} := by
  refine exists_spec _ _ _ ⟨by omega, by decide, by decide, fun k _ _ => ?_, fun k hk => ?_, by
    unfold wordHeight; decide⟩
  · constructor <;> split_ifs <;> simp
  · unfold wordHeight
    interval_cases k <;> decide

private theorem Spec.turn (h : Spec A 19 {9, 12, 19} {0, 7, 10}) :
    Spec (rotate A) 19 {9, 12, 19} {0, 7, 10} where
  conn := isConnectedSkew_rotate h.conn
  span_eq := by rw [span_rotate, h.span_eq]
  bits k hk := by
    have hk' : k ≤ span A := by rw [h.span_eq]; exact hk
    rw [wordX_rotate h.conn hk', wordY_rotate h.conn hk', h.span_eq,
      (h.bits (19 - k) (by omega)).2, (h.bits (19 - k) (by omega)).1]
    interval_cases k <;> decide

private theorem zero_of_not (h : Spec A N xs ys) (hA : IsConnectedSkew A) {k : ℕ} (m : k ∉ ys) :
    uA hA k = 0 :=
  (isInput_uA hA).support k fun c => m ((h.mem k).2.1 c).2

/-- The inverse of the initial input is `1` in degrees `1` and `2`. -/
private theorem inv_low (h : Spec A 19 {9, 12, 19} {0, 7, 10}) (hA : IsConnectedSkew A) (w : ℕ)
    (w0 : 0 < w) (w3 : w < 3) : coeff w (uS hA)⁻¹ = 0 := by
  have z1 : coeff 1 (uS hA) = 0 := by
    rw [uS, PowerSeries.coeff_mk, zero_of_not h hA (by decide)]
  have z2 : coeff 2 (uS hA) = 0 := by
    rw [uS, PowerSeries.coeff_mk, zero_of_not h hA (by decide)]
  have z0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have e := PowerSeries.mul_inv_cancel (uS hA) (constantCoeff_uS hA)
  have e1 := congrArg (coeff 1) e
  have e2 := congrArg (coeff 2) e
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one, ite_eq_right (by norm_num)] at e1 e2
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    show 2 - 1 = 1 from rfl, z0, z1, z2, zero_mul, one_mul, add_zero] at e1 e2
  interval_cases w
  exacts [e1, e2]

/-- A gap of the continuing word has the labels of the gap of the long word at `s`. -/
private theorem continues {Q : Diagram} {qx qy : Finset ℕ} (h : Spec A 19 {9, 12, 19} {0, 7, 10})
    (q : Spec Q 6 qx qy) (hA : IsConnectedSkew A) (hQ : IsConnectedSkew Q) (s : ℕ)
    (y1 : 1 ∉ qy) (y2 : 2 ∉ qy)
    (c₀ : IsCut Q 2) (c₁ : IsCut Q 5)
    (inputs : ∀ k < 3, (3 + k ∈ qy ↔ s + k ≤ 19 ∧ s + k ∈ ({0, 7, 10} : Finset ℕ)))
    (tests : ∀ k < 3, (3 + k ∈ qx ↔ s + k ≤ 19 ∧ s + k ∈ ({9, 12, 19} : Finset ℕ))) :
    Continues hA hQ s 3 2 6 where
  low k hk := by
    interval_cases k
    · rw [uA_zero, uA_zero]
    · rw [zero_of_not q hQ y1, zero_of_not h hA (by decide)]
    · rw [zero_of_not q hQ y2, zero_of_not h hA (by decide)]
  cut_before := c₀
  cut_after := c₁
  room := by norm_num
  inputs := by
    ext k
    simp only [gapS, mem_filter, mem_univ, true_and, (q.mem _).2, (h.mem _).2]
    rw [← inputs k.val k.isLt]
    exact and_iff_right (by omega)
  tests := by
    ext k
    simp only [gapP, mem_filter, mem_univ, true_and, (q.mem _).1, (h.mem _).1]
    rw [← tests k.val k.isLt]
    exact and_iff_right (by omega)

/-- **Every hypothesis of `short_window_row_of_short` is satisfiable**, with `Θ` nonzero at `τ = 3`
and vanishing at `4` and `5`, for the word and for its turn.  The conclusion at the loss `j = 2`
is the equality of the two kernel entries. -/
theorem instance_of_row : ∃ (A : Diagram) (hA : IsConnectedSkew A) (hN : span A = 19),
    kernelEntry hA hN 8 4 = kernelEntry hA hN 15 11 := by
  obtain ⟨A, h⟩ := exists_long
  obtain ⟨Qb, b⟩ := exists_blank
  obtain ⟨Qm, m⟩ := exists_marked
  have hA := h.conn
  have hN := h.span_eq
  have hB := isConnectedSkew_rotate hA
  have t := h.turn
  have cA : ∀ c ∈ ({2, 6, 9, 13, 16} : Finset ℕ), IsCut A c := fun c hc => by
    fin_cases hc <;> exact h.cut _ (by norm_num) (by decide)
  have cB : ∀ c ∈ ({2, 6, 9, 13, 16} : Finset ℕ), IsCut (rotate A) c := fun c hc => by
    fin_cases hc <;> exact t.cut _ (by norm_num) (by decide)
  have cut0 : IsCut A 0 := h.cut 0 (by norm_num) (by decide)
  have qb₀ : IsCut Qb 2 := b.cut 2 (by norm_num) (by decide)
  have qb₁ : IsCut Qb 5 := b.cut 5 (by norm_num) (by decide)
  have qm₀ : IsCut Qm 2 := m.cut 2 (by norm_num) (by decide)
  have qm₁ : IsCut Qm 5 := m.cut 5 (by norm_num) (by decide)
  have C₁ : ∀ {D : Diagram} (d : Spec D 19 {9, 12, 19} {0, 7, 10}) (hD : IsConnectedSkew D),
      Continues hD m.conn 7 3 2 6 ∧ Continues hD b.conn 14 3 2 6 := fun d hD =>
    ⟨continues d m hD m.conn 7 (by decide) (by decide) qm₀ qm₁ (by decide)
        (by decide),
      continues d b hD b.conn 14 (by decide) (by decide) qb₀ qb₁ (by decide)
        (by decide)⟩
  -- the two inputs at and above `3`
  have b3 : ∀ k ∈ ({3, 4, 5} : Finset ℕ), uA b.conn k = 0 := fun k hk => by
    refine zero_of_not b b.conn ?_
    fin_cases hk <;> decide
  have m4 : uA m.conn 4 = 0 := zero_of_not m m.conn (by decide)
  have m5 : uA m.conn 5 = 0 := zero_of_not m m.conn (by decide)
  have m3 : uA m.conn 3 ≠ 0 := by
    intro c
    have test := (isInput_uA m.conn).test 5 ((m.mem 5).1.2 (by decide))
      (by rw [m.span_eq]; norm_num)
    have z : ∀ k ∈ ({1, 2, 4, 5} : Finset ℕ), uA m.conn k = 0 := fun k hk => by
      refine zero_of_not m m.conn ?_
      fin_cases hk <;> decide
    unfold heat at test
    simp only [sum_range_succ, sum_range_zero, zero_add, uA_zero, c, z 1 (by decide),
      z 2 (by decide), z 4 (by decide), z 5 (by decide), mul_zero, add_zero, mul_one,
      Nat.sub_zero] at test
    have d := Coefficient.dh_hK_self (5 : ℕ+)
    rw [show hK ((5 : ℕ+) : ℕ) = hK 5 from rfl, test, dh_zero] at d
    exact zero_ne_one d
  -- `Θ_{3+w} = 0`
  have van : ∀ {D : Diagram} (d : Spec D 19 {9, 12, 19} {0, 7, 10}) (hD : IsConnectedSkew D)
      {P Q : Diagram} (hP : IsConnectedSkew P) (hQ : IsConnectedSkew Q),
      (∀ j, 0 < j → j < 3 → uA hQ (3 + j) - uA hP (3 + j) = 0) → ∀ w < 3, 0 < w →
      ∑ j ∈ range (w + 1), coeff (w - j) (uS hD)⁻¹ * (uA hQ (3 + j) - uA hP (3 + j)) = 0 := by
    intro D d hD P Q hP hQ flat w w3 w0
    refine sum_eq_zero fun j hj => ?_
    have := mem_range.1 hj
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · rw [Nat.sub_zero, inv_low d hD w w0 w3, zero_mul]
    · rw [flat j j0 (by omega), mul_zero]
  have flat : ∀ j, 0 < j → j < 3 → uA b.conn (3 + j) - uA m.conn (3 + j) = 0 := by
    intro j j0 j3
    interval_cases j
    · rw [b3 4 (by decide), m4, sub_zero]
    · rw [b3 5 (by decide), m5, sub_zero]
  have flat' : ∀ j, 0 < j → j < 3 → uA m.conn (3 + j) - uA b.conn (3 + j) = 0 :=
    fun j j0 j3 => by rw [← neg_sub, flat j j0 j3, neg_zero]
  have lead : uA b.conn 3 ≠ uA m.conn 3 := by
    rw [b3 3 (by decide)]
    exact m3.symm
  -- no opening after either gap start
  have al : ∀ {D : Diagram}, Spec D 19 {9, 12, 19} {0, 7, 10} →
      ∀ s ∈ ({7, 14} : Finset ℕ), ∀ w : ℕ, w < 3 → ShortOpenings D s 3 w := by
    intro D d s hs w w3 a c l sa aw _ low above _
    by_contra long
    have up := above a le_rfl (by omega)
    have height : ∀ k ≤ 19, heightB D k = ∑ i ∈ range (k + 1),
        ((if i ∈ ({0, 7, 10} : Finset ℕ) then (1 : ℤ) else 0)
          - if i ∈ ({9, 12, 19} : Finset ℕ) then 1 else 0) := fun k hk => by
      unfold heightB wordHeight
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [(d.bits i (by omega)).1, (d.bits i (by omega)).2]
    have s14 : s ≤ 14 := by fin_cases hs <;> norm_num
    rw [height a (by omega)] at up
    rw [height (a - 1) (by omega)] at low
    have flat : heightB D a ≤ heightB D (a - 1) := by
      rw [height a (by omega), height (a - 1) (by omega)]
      fin_cases hs
      · have : a = 8 ∨ a = 9 := by omega
        rcases this with rfl | rfl <;> decide
      · have : a = 15 ∨ a = 16 := by omega
        rcases this with rfl | rfl <;> decide
    rw [height a (by omega), height (a - 1) (by omega), low] at flat
    omega
  set C : ℤ → ℤ → HField := fun x y =>
    if x = 102 ∧ y = 98 then kernelEntry hA hN 8 4
    else if x = 2 ∧ y = -2 then kernelEntry hA hN 15 11 else 0 with hC
  have row := short_window_row_of_short (A := A) (N := 19) (τ := 3) (ι := 3) hA hN C
    0 100 10 0 1 0 3
    (o₁ := 6) (o₂ := 13) (g₁ := 14) (g₂ := 7) (m := 0) (n := 2) (n' := 2) (κ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cut0
    (fun k hk => ?i₁) (fun k hk => ?i₂) (fun k hk => ?t₁) (fun k hk => ?t₂)
    (cA 6 (by decide)) (cA 9 (by decide)) (cA 13 (by decide)) (cA 16 (by decide))
    (by norm_num) (by norm_num) (by norm_num) (fun k hk => ?inp) (fun k hk => ?tst)
    (by norm_num) (cA 2 (by decide)) le_rfl (by norm_num) le_rfl le_rfl
    m.conn b.conn m.span_eq b.span_eq (C₁ h hA).1 (C₁ h hA).2 lead
    (van h hA m.conn b.conn flat)
    (fun w _ wi => ⟨al h 7 (by decide) _ wi, al h 14 (by decide) _ wi⟩)
    (by norm_num) (by norm_num)
    (cB 13 (by decide)) (cB 16 (by decide)) (cB 6 (by decide)) (cB 9 (by decide))
    (by norm_num) (by norm_num) (cB 13 (by decide)) (cB 6 (by decide)) (fun c => by omega)
    (cB 2 (by decide))
    b.conn m.conn b.span_eq m.span_eq (C₁ t hB).2 (C₁ t hB).1 lead.symm
    (van t hB b.conn m.conn flat')
    (fun w _ wi => ⟨al t 14 (by decide) _ wi, al t 7 (by decide) _ wi⟩)
    (fun j j0 j4 => ?refl) (fun x p x0 x1 _ _ => by omega) (fun w w0 wi _ wn => ?place)
    le_rfl (j := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact ⟨A, hA, hN, by simpa [hC] using row⟩
  case i₁ =>
    fin_cases k
    simp [gapS, (h.mem _).2] at hk
  case i₂ =>
    fin_cases k
    simp [gapS, (h.mem _).2] at hk
  case t₁ =>
    fin_cases k
    simp [gapP, (h.mem _).1] at hk
  case t₂ =>
    fin_cases k
    simp [gapP, (h.mem _).1] at hk
  case inp =>
    have := ((h.mem _).2.1 hk).2
    fin_cases k <;> simp at this
  case tst =>
    have := ((h.mem _).1.1 hk).2
    fin_cases k <;> simp at this
  case refl =>
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl <;> simp [hC]
  case place =>
    have w1 : w.val = 1 := by omega
    refine ⟨⟨4, by norm_num⟩, ⟨11, by norm_num⟩, ?_, ?_, ?_, ?_⟩ <;> simp [hC, w1]

end SkewExistenceAyb.LagMarker.WitnessShort
