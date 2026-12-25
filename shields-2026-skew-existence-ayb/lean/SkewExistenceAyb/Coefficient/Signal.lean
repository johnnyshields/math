/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Coefficient.LagCorner

/-!
# The signal fact of the alternating layer

`subsec:alternating` of `shields-2026-skew-existence-ayb.tex`: for two arbitrary connected words
`C, D`, at the first positive odd proper date at which one of `V_C[t]`, `U_D[t]` is nonzero the
two values differ.  The slopes of the two values in their highest letters are computed on
singletons and on positive items, and simultaneous openings are excluded by the two words with the
rise at `t` replaced by a unit, respectively a vacancy.

`slopes_or_opening` is the form used at a first bad date: outside simultaneous openings some letter
`h_k`, `k ≥ t`, separates the two values.

**Differs from the paper's route.**  The item slope is obtained from the uniqueness of the
solution below the closing, and the inputs of the two modified words are written down and checked
against their defining equations.
-/

namespace SkewExistenceAyb.Coefficient

open Finset SkewGluing SkewRestorationClock.Words

/-! ## Slopes on a positive item -/

section Item

variable {A D : Diagram} {a l : ℕ}

/-- The values of an item use only the letters below its width. -/
theorem dh_uA_item (hD : IsConnectedSkew D) {b : ℕ+} (hb : span D ≤ b) (r : ℕ) :
    dh b (uA hD r) = 0 := dh_uA hD hb r

theorem dh_vA_below (hD : IsConnectedSkew D) {b : ℕ+} {r : ℕ} (hr : r < b) (hb : span D ≤ b) :
    dh b (vA hD r) = 0 := by
  rw [vA, heat, dh_sum]
  refine sum_eq_zero fun y _ => ?_
  rw [dh_mul, dh_uA hD hb, mul_zero, add_zero, dh_hK, ite_eq_right (by omega), zero_mul]

/-- The test of an item inside the ambient word. -/
theorem item_test (h : ItemOf A a l D) {x : ℕ} (hx : x ≤ l) :
    a + x ∈ boundaryX A ↔ x ∈ boundaryX D := (h.mem_boundaryX hx).symm

/-- The list of an item, moved to its opening. -/
noncomputable def itemList (hD : IsConnectedSkew D) (a l : ℕ) (y : ℕ) : HField :=
  if a ≤ y ∧ y < a + l then uA hD (y - a) else 0

theorem heat_itemList (hD : IsConnectedSkew D) (hDs : span D = l) {x : ℕ} (hax : a ≤ x)
    (hx : x ≤ a + l) : heat (itemList hD a l) x = vA hD (x - a) := by
  obtain ⟨r, rfl⟩ : ∃ r, x = a + r := ⟨x - a, by omega⟩
  rw [Nat.add_sub_cancel_left, vA, heat, heat, show a + r + 1 = a + (r + 1) by omega,
    sum_range_add]
  have z : ∑ y ∈ range a, hK (a + r - y) * itemList hD a l y = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have := mem_range.mp hy
    rw [itemList, ite_eq_right (by omega), mul_zero]
  rw [z, zero_add]
  refine sum_congr rfl fun y hy => ?_
  have := mem_range.mp hy
  rw [show a + r - (a + y) = r - y by omega]
  congr 1
  unfold itemList
  split_ifs with c
  · rw [Nat.add_sub_cancel_left]
  · have : y = l := by omega
    rw [this, uA_of_le hD hDs.le]

theorem heat_itemList_low (hD : IsConnectedSkew D) {x : ℕ} (hx : x < a) :
    heat (itemList hD a l) x = 0 := by
  refine sum_eq_zero fun y hy => ?_
  have := mem_range.mp hy
  rw [itemList, ite_eq_right (by omega), mul_zero]

/-- **The slope of the input on a positive item** in the last letter `h_J`, `J = a + l`. -/
theorem slope_uA_item (hA : IsConnectedSkew A) (h : ItemOf A a l D) (J : ℕ+) (hJ : (J : ℕ) = a + l)
    {r : ℕ} (hr : r ≤ l) :
    dh J (uA hA (a + r)) = -(uA h.connected r / chi h.connected) := by
  have ha := h.one_le
  have hDs := h.span_eq
  have hD := h.connected
  have hlA := h.lt_span
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA h.cut_left
  have low : ∀ y < a, dh J (uA hA y) = 0 := by
    intro y hy
    rw [← hPu y (by omega)]
    exact dh_uA hP (by omega) y
  have zdh : ∀ x y : ℕ, x - y < J → dh J (hK (x - y)) = 0 := fun x y c => by
    rw [dh_hK, ite_eq_right (by omega)]
  have chi_ne := chi_ne_zero hD
  have l0 : 0 < l := hDs ▸ span_pos hD
  set v : ℕ → HField := fun y => if y ≤ a + l
    then dh J (uA hA y) + itemList hD a l y / chi hD else 0 with hv
  have vlow : ∀ y < a, v y = 0 := fun y hy => by
    simp only [hv, ite_eq_left (show y ≤ a + l by omega), low y hy, itemList,
      ite_eq_right (show ¬ (a ≤ y ∧ y < a + l) by omega), zero_div, add_zero]
  have zero : ∀ k, v k = 0 := by
    refine window_unique hA (D := a) (m := a + l) (by omega) h.cut_right v (fun k hk => ?_)
      (fun x hx hax hxJ => ?_)
    · simp only [hv] at hk
      split_ifs at hk with c
      swap
      · exact absurd rfl hk
      have hak : a ≤ k := by
        by_contra q
        have := vlow k (by omega)
        simp only [hv, ite_eq_left c] at this
        exact hk this
      refine ⟨hak, c, ?_⟩
      by_contra q
      apply hk
      have u0 : uA hA k = 0 := (isInput_uA hA).support k q
      have i0 : itemList hD a l k = 0 := by
        unfold itemList
        split_ifs with p
        · refine (isInput_uA hD).support _ fun m => q ?_
          have := (h.mem_boundaryY (k := k - a) (by omega)).mp m
          rwa [Nat.add_sub_cancel' p.1] at this
        · rfl
      rw [u0, i0, dh_zero, zero_div, add_zero]
    · have e : heat v x
          = heat (fun y => dh J (uA hA y)) x + heat (itemList hD a l) x / chi hD := by
        unfold heat
        rw [sum_div, ← sum_add_distrib]
        refine sum_congr rfl fun y hy => ?_
        have := mem_range.mp hy
        simp only [hv, ite_eq_left (show y ≤ a + l by omega)]
        ring
      have xA : x < span A := by omega
      have d := congrArg (dh J) ((isInput_uA hA).test x hx xA.ne)
      rw [heat, dh_sum, dh_zero] at d
      have split : ∑ y ∈ range (x + 1), dh J (hK (x - y) * uA hA y)
          = (∑ y ∈ range (x + 1), dh J (hK (x - y)) * uA hA y)
            + heat (fun y => dh J (uA hA y)) x := by
        unfold heat
        rw [← sum_add_distrib]
        exact sum_congr rfl fun y _ => dh_mul _ _ _
      have first : ∑ y ∈ range (x + 1), dh J (hK (x - y)) * uA hA y
          = if x = a + l then 1 else 0 := by
        split_ifs with c
        · rw [sum_eq_single 0, Nat.sub_zero, uA_zero, mul_one, dh_hK,
            ite_eq_left (show x = (J : ℕ) by omega)]
          · intro y _ hy
            rw [zdh x y (by omega), zero_mul]
          · intro q
            exact absurd (mem_range.mpr (Nat.succ_pos x)) q
        · exact sum_eq_zero fun y _ => by rw [zdh x y (by omega), zero_mul]
      rw [split, first] at d
      rw [e, heat_itemList hD hDs hax hxJ, eq_neg_of_add_eq_zero_right d]
      split_ifs with c
      · have : vA hD (x - a) = chi hD := by
          rw [show x - a = span D by omega]
          exact vA_span hD
        rw [this, div_self chi_ne, neg_add_cancel]
      · have : vA hD (x - a) = 0 := by
          refine vA_test hD ?_ (by omega)
          exact (h.mem_boundaryX (k := x - a) (by omega)).mpr (by rwa [Nat.add_sub_cancel' hax])
        rw [this, zero_div, neg_zero, zero_add]
  have := zero (a + r)
  simp only [hv, ite_eq_left (show a + r ≤ a + l by omega)] at this
  rw [eq_neg_of_add_eq_zero_left this]
  congr 2
  unfold itemList
  split_ifs with c
  · rw [Nat.add_sub_cancel_left]
  · have : r = l := by omega
    rw [this, uA_of_le hD hDs.le]

/-- No letter above the closing occurs in the input. -/
theorem high_uA_item (hA : IsConnectedSkew A) (h : ItemOf A a l D) {y : ℕ} (hy : y ≤ a + l)
    {b : ℕ+} (hb : a + l < (b : ℕ)) : dh b (uA hA y) = 0 := by
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA h.cut_right
  rw [← hPu y hy]
  exact dh_uA hP (by omega) y

/-- **The slope of the output on a positive item**, at a position before the closing. -/
theorem slope_vA_item (hA : IsConnectedSkew A) (h : ItemOf A a l D) (J : ℕ+) (hJ : (J : ℕ) = a + l)
    {r : ℕ} (hr : r < l) :
    dh J (vA hA (a + r)) = -(vA h.connected r / chi h.connected) := by
  have ha := h.one_le
  have hD := h.connected
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA h.cut_left
  have low : ∀ y < a, dh J (uA hA y) = 0 := by
    intro y hy
    rw [← hPu y (by omega)]
    exact dh_uA hP (by omega) y
  have e : dh J (vA hA (a + r))
      = heat (fun y => dh J (uA hA y)) (a + r) := by
    rw [vA, heat, heat, dh_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [dh_mul, dh_hK, ite_eq_right (by omega), zero_mul, zero_add]
  have e2 : heat (fun y => dh J (uA hA y)) (a + r)
      = -(heat (itemList hD a l) (a + r) / chi hD) := by
    unfold heat
    rw [sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun y hy => ?_
    have := mem_range.mp hy
    beta_reduce
    rcases Nat.lt_or_ge y a with c | c
    · rw [low y c, itemList, ite_eq_right (by omega), mul_zero, zero_div, neg_zero]
    · have s := slope_uA_item hA h J hJ (r := y - a) (by omega)
      rw [Nat.add_sub_cancel' c] at s
      rw [s, itemList, ite_eq_left (by omega)]
      ring
  rw [e, e2, heat_itemList hD h.span_eq (by omega) (by omega), Nat.add_sub_cancel_left]

theorem high_vA_item (hA : IsConnectedSkew A) (h : ItemOf A a l D) {x : ℕ} (hx : x ≤ a + l)
    {b : ℕ+} (hb : a + l < (b : ℕ)) : dh b (vA hA x) = 0 := by
  rw [vA, heat, dh_sum]
  refine sum_eq_zero fun y hy => ?_
  have := mem_range.mp hy
  rw [dh_mul, high_uA_item hA h (by omega) hb, mul_zero, add_zero, dh_hK,
    ite_eq_right (by omega), zero_mul]

end Item

/-! ## The owner of a position -/

/-- Every proper position is a neutral singleton or lies in a positive item. -/
theorem owner {A : Diagram} (hA : IsConnectedSkew A) {t : ℕ} (ht : 1 ≤ t) (htN : t < span A) :
    (IsCut A (t - 1) ∧ IsCut A t) ∨
      ∃ (a l : ℕ) (D : Diagram), ItemOf A a l D ∧ 0 < l ∧ a ≤ t ∧ t ≤ a + l := by
  classical
  have hcw := closedWord_wordX_wordY hA
  have cut0 : IsCut A 0 := ⟨by omega, hcw.height_first⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Nat.findGreatest (IsCut A) (t - 1) := ⟨_, rfl⟩
  have cc : IsCut A c := hc ▸ Nat.findGreatest_spec (P := IsCut A) (m := 0) (by omega) cut0
  have ct : c ≤ t - 1 := hc ▸ Nat.findGreatest_le _
  have nocut : ∀ x, c < x → x < t → ¬ IsCut A x := by
    intro x h1 h2 q
    have : x ≤ c := hc ▸ Nat.le_findGreatest (P := IsCut A) (by omega) q
    omega
  have h1 : wordHeight (wordX A) (wordY A) (c + 1 - 1) = 1 := cc.2
  rcases exists_item_of_cut hcw (a := c + 1) (by omega) (by omega) h1 with n | ⟨b, hb, item⟩
  · have e : c + 1 = t := by
      by_contra q
      exact nocut (c + 1) (by omega) (by omega) ⟨by omega, n.2.2⟩
    refine Or.inl ⟨?_, htN, e ▸ n.2.2⟩
    rwa [show t - 1 = c by omega]
  · have lt := item.lt
    have tb : t ≤ b := by
      by_contra q
      exact nocut b (by omega) (by omega) ⟨hb, item.ret⟩
    obtain ⟨D, hD⟩ := exists_itemOf hA item hb
    exact Or.inr ⟨c + 1, b - (c + 1), D, hD, by omega, by omega, by omega⟩

/-! ## Singletons -/

section Singleton

variable {A : Diagram} {t : ℕ}

/-- The two neutral singletons at `t`: a vacancy with `U[t] = 0`, a unit with `V[t] = 0` and
`U[t] = -χ_P`; the slopes in `h_t` and the absence of higher letters. -/
theorem singleton_slopes (hA : IsConnectedSkew A) (ht : 1 ≤ t) (htN : t < span A)
    (c1 : IsCut A (t - 1)) (c2 : IsCut A t) (T : ℕ+) (hT : (T : ℕ) = t) :
    (vA hA t ≠ 0 → uA hA t = 0 ∧ dh T (vA hA t) = 1) ∧
      (uA hA t ≠ 0 → vA hA t = 0 ∧ dh T (uA hA t) = -1) ∧
      ∀ b : ℕ+, t < (b : ℕ) → dh b (uA hA t) = 0 ∧ dh b (vA hA t) = 0 := by
  have hcw := closedWord_wordX_wordY hA
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA c1
  have hPs' : span P = t := by omega
  have lowU : ∀ y < t, ∀ b : ℕ+, t ≤ (b : ℕ) → dh b (uA hA y) = 0 := by
    intro y hy b hb
    rw [← hPu y (by omega)]
    exact dh_uA hP (by omega) y
  have cases : uA hA t = 0 ∨ uA hA t = -chi hP := by
    have hbin := hcw.binary t ht htN
    have hXY : wordX A t = wordY A t := by
      have e := wordHeight_succ (wordX A) (wordY A) (t - 1)
      have h1 : wordHeight (wordX A) (wordY A) (t - 1) = 1 := c1.2
      have h2 : wordHeight (wordX A) (wordY A) t = 1 := c2.2
      rw [show t - 1 + 1 = t by omega, h2, h1] at e
      omega
    rcases hbin.2 with hY | hY
    · refine Or.inl ((isInput_uA hA).support t fun hm => ?_)
      simp only [boundaryY, Finset.mem_filter] at hm
      rw [hY] at hm
      exact zero_ne_one hm.2
    refine Or.inr ?_
    have hX : wordX A t = 1 := hXY.trans hY
    have htest : heat (uA hA) t = 0 := by
      refine (isInput_uA hA).test t ?_ (by omega)
      simp only [boundaryX, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hX⟩
    have hchi : heat (uA hP) t = chi hP := by rw [← hPs']; exact vA_span hP
    have h0 : hK 0 = 1 := by simp [hK]
    have e : heat (uA hA) t = heat (uA hP) t + uA hA t := by
      unfold heat
      rw [sum_range_succ, sum_range_succ, Nat.sub_self, h0, one_mul, one_mul,
        uA_of_le hP hPs'.le, add_zero]
      exact congrArg (· + _) (sum_congr rfl fun j hj => by
        rw [hPu j (by have := mem_range.mp hj; omega)])
    rw [e, hchi] at htest
    exact eq_neg_of_add_eq_zero_right htest
  have highU : ∀ b : ℕ+, t < (b : ℕ) → dh b (uA hA t) = 0 := by
    intro b hb
    rcases cases with e | e
    · rw [e, dh_zero]
    · rw [e, dh_neg, dh_chi hP (by omega), ite_eq_right (by omega), neg_zero]
  have slopeV : ∀ b : ℕ+, t ≤ (b : ℕ) →
      dh b (vA hA t) = (if (b : ℕ) = t then 1 else 0) + dh b (uA hA t) := by
    intro b hb
    have h0 : hK 0 = 1 := by simp [hK]
    have one : dh b (1 : HField) = 0 := by simpa using dh_algebraMap b 1
    rw [vA, heat, dh_sum, sum_range_succ, Nat.sub_self, h0, one_mul]
    congr 1
    rw [sum_eq_single 0]
    · rw [Nat.sub_zero, uA_zero, mul_one, dh_hK]
      exact if_congr eq_comm rfl rfl
    · intro y hy hy0
      have := mem_range.mp hy
      rw [dh_mul, lowU y this b hb, mul_zero, add_zero, dh_hK, ite_eq_right (by omega),
        zero_mul]
    · intro q
      exact absurd (mem_range.mpr (show 0 < t by omega)) q
  have unit : uA hA t = -chi hP → vA hA t = 0 ∧ dh T (uA hA t) = -1 := by
    intro e
    have s : dh T (uA hA t) = -1 := by
      rw [e, dh_neg, dh_chi hP (by omega), ite_eq_left (by omega)]
    refine ⟨vA_test hA ?_ (by omega), s⟩
    have hX : wordX A t = 1 := by
      by_contra q
      have hbin := (hcw.binary t ht htN).1
      have x0 : wordX A t = 0 := hbin.resolve_right q
      have y0 : wordY A t = 0 := by
        have e := wordHeight_succ (wordX A) (wordY A) (t - 1)
        have h1 : wordHeight (wordX A) (wordY A) (t - 1) = 1 := c1.2
        have h2 : wordHeight (wordX A) (wordY A) t = 1 := c2.2
        rw [show t - 1 + 1 = t by omega, h2, h1] at e
        omega
      have : uA hA t = 0 := (isInput_uA hA).support t fun hm => by
        simp only [boundaryY, Finset.mem_filter] at hm
        rw [y0] at hm
        exact zero_ne_one hm.2
      rw [this] at e
      exact chi_ne_zero hP (neg_eq_zero.mp e.symm)
    simp only [boundaryX, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hX⟩
  refine ⟨fun hv => ?_, fun hu => ?_, fun b hb => ⟨highU b hb, ?_⟩⟩
  · rcases cases with e | e
    · refine ⟨e, ?_⟩
      rw [slopeV T (by omega), ite_eq_left hT, e, dh_zero, add_zero]
    · exact absurd (unit e).1 hv
  · rcases cases with e | e
    · exact absurd e hu
    · exact unit e
  · rw [slopeV b hb.le, ite_eq_right (by omega), highU b hb, add_zero]

end Singleton

/-! ## The words with the rise replaced -/

/-- At a rise `a` of an item `[a, J]` of `A`, the word on `[0, J]` with position `a` made
neutral, a unit (`ε = 1`) or a vacancy (`ε = 0`), is connected. -/
theorem exists_modified {A D : Diagram} (hA : IsConnectedSkew A) {a l : ℕ} (h : ItemOf A a l D)
    (hl : 0 < l) (item : IsPositiveItem (wordX A) (wordY A) a (a + l))
    (ε : ℤ)
    (hε : ε = 0 ∨ ε = 1) :
    ∃ (M : Diagram) (hM : IsConnectedSkew M), span M = a + l ∧
      (∀ k < a + l, k ≠ a → wordX M k = wordX A k ∧ wordY M k = wordY A k) ∧
      wordX M a = ε ∧ wordY M a = ε := by
  have hcw := closedWord_wordX_wordY hA
  have ha := h.one_le
  have hlA := h.lt_span
  set X' : ℕ → ℤ := fun k => if k = a then ε else if k < a + l then wordX A k else 1 with hX'
  set Y' : ℕ → ℤ := fun k => if k = a then ε else if k < a + l then wordY A k else 0 with hY'
  have rise : wordY A a - wordX A a = 1 := by
    have e := wordHeight_succ (wordX A) (wordY A) (a - 1)
    rw [show a - 1 + 1 = a by omega, item.cut] at e
    have h2 := item.above a le_rfl (by omega)
    have b1 := (hcw.binary a ha (by omega)).1
    have b2 := (hcw.binary a ha (by omega)).2
    omega
  have hh : ∀ k < a + l, wordHeight X' Y' k
      = wordHeight (wordX A) (wordY A) k - if a ≤ k then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [ite_eq_right (by omega), sub_zero]
      simp only [wordHeight, zero_add, sum_range_one, hX', hY', 
        ite_eq_right (show ¬ 0 = a by omega),
        ite_eq_left (show 0 < a + l by omega)]
    | succ k ih =>
      intro hk
      rw [wordHeight_succ, wordHeight_succ, ih (by omega)]
      simp only [hX', hY', ite_eq_left hk]
      by_cases c : k + 1 = a
      · rw [ite_eq_left c, ite_eq_left c, ite_eq_right (show ¬ a ≤ k by omega),
          ite_eq_left (show a ≤ k + 1 by omega), c]
        omega
      · rw [ite_eq_right c, ite_eq_right c]
        have : (a ≤ k + 1) ↔ a ≤ k := by omega
        simp only [this]
        ring
  have pos : ∀ k < a + l, 0 < wordHeight X' Y' k := by
    intro k hk
    rw [hh k hk]
    split_ifs with c
    · have := item.above k c hk
      omega
    · rw [sub_zero]
      exact hcw.height_pos k (by omega)
  have last : wordHeight (wordX A) (wordY A) (a + l - 1) = 2 := by
    have e := wordHeight_succ (wordX A) (wordY A) (a + l - 1)
    rw [show a + l - 1 + 1 = a + l by omega, item.ret] at e
    have h2 := item.above (a + l - 1) (by omega) (by omega)
    have b1 := (hcw.binary (a + l) (by omega) hlA).1
    have b2 := (hcw.binary (a + l) (by omega) hlA).2
    omega
  have hend : wordHeight X' Y' (a + l) = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, a + l = m + 1 := ⟨a + l - 1, by omega⟩
    have e1 := hh m (by omega)
    rw [show m = a + l - 1 by omega] at e1
    rw [last, ite_eq_left (show a ≤ a + l - 1 by omega)] at e1
    rw [hm, wordHeight_succ, show m = a + l - 1 by omega, e1]
    simp only [hX', hY', ite_eq_right (show ¬ a + l - 1 + 1 = a by omega),
      ite_eq_right (show ¬ a + l - 1 + 1 < a + l by omega)]
    norm_num
  have hword : ClosedWord (a + l) X' Y' := by
    refine ⟨by omega, ?_, ?_, fun k h1 h2 => ?_, pos, hend⟩
    · simp only [hX', hY', ite_eq_right (show ¬ 0 = a by omega),
        ite_eq_left (show 0 < a + l by omega)]
      exact hcw.cap_zero
    · simp only [hX', hY', ite_eq_right (show ¬ a + l = a by omega),
        ite_eq_right (lt_irrefl (a + l))]
      exact ⟨trivial, trivial⟩
    · simp only [hX', hY']
      by_cases c : k = a
      · simp only [ite_eq_left c]
        exact ⟨hε, hε⟩
      · simp only [ite_eq_right c, ite_eq_left h2]
        exact hcw.binary k h1 (by omega)
  obtain ⟨M, hM, hspan, hw, -⟩ := exists_connectedSkew_of_closedWord hword
  refine ⟨M, hM, hspan, fun k hk hka => ?_, ?_, ?_⟩
  · have := hw k hk.le
    simpa only [hX', hY', ite_eq_right hka, ite_eq_left hk] using this
  · simpa only [hX', ite_eq_left rfl] using (hw a (by omega)).1
  · simpa only [hY', ite_eq_left rfl] using (hw a (by omega)).2

/-! ## The signal fact -/

/-- A nonzero value at `t` sits on a singleton or on an item not yet closed. -/
private theorem value_owner {A : Diagram} (hA : IsConnectedSkew A) {t : ℕ} (t1 : 1 ≤ t)
    (htA : t < span A) (val : HField) (nz : val ≠ 0) (which : val = vA hA t ∨ val = uA hA t) :
    (IsCut A (t - 1) ∧ IsCut A t) ∨
      ∃ (a l : ℕ) (I : Diagram) (_ : ItemOf A a l I), 0 < l ∧ a ≤ t ∧ t < a + l := by
  rcases owner hA t1 htA with s | ⟨a, l, I, hI, l0, h1, h2⟩
  · exact Or.inl s
  refine Or.inr ⟨a, l, I, hI, l0, h1, lt_of_le_of_ne h2 fun c => nz ?_⟩
  have fall : wordY A t = 0 ∧ wordX A t = 1 := by
    have hcw := closedWord_wordX_wordY hA
    have h3 : heightB A t = 1 := c ▸ hI.cut_right.2
    have h4 : 1 < heightB A (t - 1) := by
      have := hcw.height_pos (t - 1) (by omega)
      have q : heightB A (t - 1) ≠ 1 := fun q => by
        have w := hI.wordX_eq
        have hD' := hI.connected
        have cw := closedWord_wordX_wordY hD'
        have ha := hI.one_le
        have e : heightB A (t - 1) = heightB A (a - 1) + wordHeight (wordX I) (wordY I)
            (t - 1 - a) ∨ t - 1 < a := by
          rcases Nat.lt_or_ge (t - 1) a with c' | c'
          · exact Or.inr c'
          left
          unfold heightB wordHeight
          rw [show t - 1 + 1 = a - 1 + 1 + (t - 1 - a + 1) by omega, sum_range_add]
          congr 1
          refine sum_congr rfl fun i hi => ?_
          have := mem_range.mp hi
          have := hI.span_eq
          rw [show a - 1 + 1 + i = a + i by omega, hI.wordX_eq i (by omega),
            hI.wordY_eq i (by omega)]
        rcases e with e | e
        · have pos := cw.height_pos (t - 1 - a) (by have := hI.span_eq; omega)
          have h5 : heightB A (a - 1) = 1 := hI.cut_left.2
          omega
        · have : t = a := by omega
          have := hI.span_eq
          omega
      change 0 < heightB A (t - 1) at this
      omega
    have e := wordHeight_succ (wordX A) (wordY A) (t - 1)
    rw [show t - 1 + 1 = t by omega] at e
    change heightB A t = heightB A (t - 1) + _ at e
    have b1 := (hcw.binary t t1 htA).1
    have b2 := (hcw.binary t t1 htA).2
    omega
  rcases which with q | q
  · rw [q]
    refine vA_test hA ?_ htA.ne
    simp only [boundaryX, mem_filter, mem_range]
    exact ⟨by omega, fall.2⟩
  · rw [q]
    refine (isInput_uA hA).support t fun m => ?_
    simp only [boundaryY, mem_filter] at m
    rw [fall.1] at m
    exact zero_ne_one m.2

/-- A nonzero value at `t` has a nonzero slope in some letter from `h_t` on. -/
theorem exists_slope {A : Diagram} (hA : IsConnectedSkew A) {t : ℕ} (t1 : 1 ≤ t)
    (htA : t < span A) {val : HField} (nz : val ≠ 0) (which : val = vA hA t ∨ val = uA hA t) :
    ∃ k : ℕ+, t ≤ (k : ℕ) ∧ dh k val ≠ 0 := by
  rcases value_owner hA t1 htA val nz which with ⟨c1, c2⟩ | ⟨a, l, I, hI, l0, at1, at2⟩
  · obtain ⟨T, hT⟩ : ∃ T : ℕ+, (T : ℕ) = t := ⟨⟨t, t1⟩, rfl⟩
    refine ⟨T, hT.ge, ?_⟩
    rcases which with e | e
    · rw [e] at nz ⊢
      rw [((singleton_slopes hA t1 htA c1 c2 T hT).1 nz).2]
      exact one_ne_zero
    · rw [e] at nz ⊢
      rw [((singleton_slopes hA t1 htA c1 c2 T hT).2.1 nz).2]
      exact neg_ne_zero.mpr one_ne_zero
  · obtain ⟨J, hJ⟩ : ∃ J : ℕ+, (J : ℕ) = a + l := ⟨⟨a + l, by omega⟩, rfl⟩
    have hIc := hI.connected
    have hIs := hI.span_eq
    refine ⟨J, by omega, ?_⟩
    have e1 : a + (t - a) = t := by omega
    rcases which with e | e
    · have s1 := slope_vA_item hA hI J hJ (r := t - a) (by omega)
      rw [e1] at s1
      rw [e, s1]
      refine neg_ne_zero.mpr (div_ne_zero (fun z => ?_) (chi_ne_zero _))
      have h1 := (vA_eq_zero_iff hIc (show t - a < span I by omega)).1 z
      have h2 := (hI.mem_boundaryX (k := t - a) (by omega)).mp h1
      rw [e1] at h2
      exact nz (e.trans (vA_test hA h2 htA.ne))
    · have s2 := slope_uA_item hA hI J hJ (r := t - a) (by omega)
      rw [e1] at s2
      rw [e, s2]
      refine neg_ne_zero.mpr (div_ne_zero ((uA_ne_zero_iff hIc).mpr ?_) (chi_ne_zero _))
      refine (hI.mem_boundaryY (k := t - a) (by omega)).mpr ?_
      rw [e1]
      exact (uA_ne_zero_iff hA).mp (e ▸ nz)

/-- At a first bad date with equal slopes in the letters from `h_t` on, both words open items at
`t` with one width and one monic. -/
private theorem opening_of_slopes {C D : Diagram} (hC : IsConnectedSkew C)
    (hD : IsConnectedSkew D) {t : ℕ} (odd : Odd t) (tC : t < span C) (tD : t < span D)
    (before : ∀ s < t, Odd s → vA hC s = 0 ∧ uA hD s = 0)
    (vC : vA hC t ≠ 0) (uD : uA hD t ≠ 0)
    (sl : ∀ k : ℕ+, t ≤ (k : ℕ) → dh k (vA hC t) = dh k (uA hD t))
    (ih : ∀ m < t, ∀ {C D : Diagram} (hC : IsConnectedSkew C) (hD : IsConnectedSkew D),
      Odd m → m < span C → m < span D → (∀ s < m, Odd s → vA hC s = 0 ∧ uA hD s = 0) →
      (vA hC m ≠ 0 ∨ uA hD m ≠ 0) → vA hC m ≠ uA hD m)
    : ∃ (l : ℕ) (I I' : Diagram) (hI : ItemOf C t l I) (hI' : ItemOf D t l I'), 0 < l ∧
      chi hI'.connected = chi hI.connected := by
  classical
  have t1 : 1 ≤ t := odd.pos
  have T : ∃ T : ℕ+, (T : ℕ) = t := ⟨⟨t, t1⟩, rfl⟩
  obtain ⟨T, hT⟩ := T
  rcases value_owner hC t1 tC _ vC (Or.inl rfl) with ⟨c1, c2⟩ | ⟨a, l, I, hI, l0, at1, at2⟩ <;>
    rcases value_owner hD t1 tD _ uD (Or.inr rfl) with ⟨d1, d2⟩ | ⟨a', l', I', hI', l0', at1', at2'⟩
  · exfalso
    -- two singletons: the slopes are `1` and `-1`
    have s1 := ((singleton_slopes hC t1 tC c1 c2 T hT).1 vC).2
    have s2 := ((singleton_slopes hD t1 tD d1 d2 T hT).2.1 uD).2
    rw [sl T hT.ge, s2] at s1
    have : (2 : HField) = 0 := by linear_combination -s1
    exact two_ne_zero this
  · exfalso
    obtain ⟨J, hJ⟩ : ∃ J : ℕ+, (J : ℕ) = a' + l' := ⟨⟨a' + l', by omega⟩, rfl⟩
    have s2 := slope_uA_item hD hI' J hJ (r := t - a') (by omega)
    rw [show a' + (t - a') = t by omega] at s2
    have z := ((singleton_slopes hC t1 tC c1 c2 T hT).2.2 J (by omega)).2
    rw [sl J (by omega), s2, neg_eq_zero, div_eq_zero_iff] at z
    rcases z with z | z
    · exact (uA_ne_zero_iff hI'.connected).mpr
        ((hI'.mem_boundaryY (k := t - a') (by omega)).mpr
          (by rw [show a' + (t - a') = t by omega]; exact (uA_ne_zero_iff hD).mp uD)) z
    · exact chi_ne_zero _ z
  · exfalso
    obtain ⟨J, hJ⟩ : ∃ J : ℕ+, (J : ℕ) = a + l := ⟨⟨a + l, by omega⟩, rfl⟩
    have s1 := slope_vA_item hC hI J hJ (r := t - a) (by omega)
    rw [show a + (t - a) = t by omega] at s1
    have z := ((singleton_slopes hD t1 tD d1 d2 T hT).2.2 J (by omega)).1
    rw [← sl J (by omega), s1, neg_eq_zero, div_eq_zero_iff] at z
    rcases z with z | z
    · have := (vA_eq_zero_iff hI.connected (show t - a < span I by
        have := hI.span_eq; omega)).1 z
      have h2 := (hI.mem_boundaryX (k := t - a) (by omega)).mp this
      rw [show a + (t - a) = t by omega] at h2
      exact vC (vA_test hC h2 tC.ne)
    · exact chi_ne_zero _ z
  -- two positive items
  have hIc := hI.connected
  have hIc' := hI'.connected
  have hIs := hI.span_eq
  have hIs' := hI'.span_eq
  have vI : vA hIc (t - a) ≠ 0 := fun z => by
    have := (vA_eq_zero_iff hIc (show t - a < span I by omega)).1 z
    have h2 := (hI.mem_boundaryX (k := t - a) (by omega)).mp this
    rw [show a + (t - a) = t by omega] at h2
    exact vC (vA_test hC h2 tC.ne)
  have uI : uA hIc' (t - a') ≠ 0 :=
    (uA_ne_zero_iff hIc').mpr
      ((hI'.mem_boundaryY (k := t - a') (by omega)).mpr
        (by rw [show a' + (t - a') = t by omega]; exact (uA_ne_zero_iff hD).mp uD))
  have sv : ∀ J : ℕ+, (J : ℕ) = a + l → dh J (vA hC t) = -(vA hIc (t - a) / chi hIc) := by
    intro J hJ
    have s := slope_vA_item hC hI J hJ (r := t - a) (by omega)
    rwa [show a + (t - a) = t by omega] at s
  have su : ∀ J : ℕ+, (J : ℕ) = a' + l' → dh J (uA hD t) = -(uA hIc' (t - a') / chi hIc') := by
    intro J hJ
    have s := slope_uA_item hD hI' J hJ (r := t - a') (by omega)
    rwa [show a' + (t - a') = t by omega] at s
  have nv : -(vA hIc (t - a) / chi hIc) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero vI (chi_ne_zero _))
  have nu : -(uA hIc' (t - a') / chi hIc') ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero uI (chi_ne_zero _))
  obtain ⟨J, hJ⟩ : ∃ J : ℕ+, (J : ℕ) = a + l := ⟨⟨a + l, by omega⟩, rfl⟩
  obtain ⟨J', hJ'⟩ : ∃ J' : ℕ+, (J' : ℕ) = a' + l' := ⟨⟨a' + l', by omega⟩, rfl⟩
  have closing : a + l = a' + l' := by
    rcases lt_trichotomy (a + l) (a' + l') with c | c | c
    · have z := high_vA_item hC hI (x := t) (by omega) (b := J') (by omega)
      rw [sl J' (by omega), su J' hJ'] at z
      exact absurd z nu
    · exact c
    · have z := high_uA_item hD hI' (y := t) (by omega) (b := J) (by omega)
      rw [← sl J (by omega), sv J hJ] at z
      exact absurd z nv
  have JJ : J' = J := PNat.coe_injective (by omega)
  have slopes : vA hIc (t - a) / chi hIc = uA hIc' (t - a') / chi hIc' := by
    have s := su J' hJ'
    rw [JJ, ← sl J (by omega), sv J hJ, neg_inj] at s
    exact s
  have cross : vA hIc (t - a) * chi hIc' = uA hIc' (t - a') * chi hIc :=
    (div_eq_div_iff (chi_ne_zero _) (chi_ne_zero _)).mp slopes
  -- equal widths
  have top : ∀ {E : Diagram} (hE : IsConnectedSkew E) (w : ℕ+), span E = w →
      dh w (chi hE) = 1 := fun hE w hw => by
    rw [dh_chi hE hw.le, ite_eq_left hw.symm]
  have off : ∀ {E : Diagram} (hE : IsConnectedSkew E) (w : ℕ+), span E < w →
      dh w (chi hE) = 0 := fun hE w hw => by
    rw [dh_chi hE hw.le, ite_eq_right hw.ne']
  have width : l = l' := by
    rcases lt_trichotomy l l' with c | c | c
    · obtain ⟨w, hw⟩ : ∃ w : ℕ+, (w : ℕ) = l' := ⟨⟨l', l0'⟩, rfl⟩
      have d := congrArg (dh w) cross
      rw [dh_mul, dh_mul, dh_vA_below hIc (by omega) (by omega),
        top hIc' w (by omega), dh_uA hIc' (by omega), off hIc w (by omega)] at d
      exact absurd (by simpa using d) vI
    · exact c
    · obtain ⟨w, hw⟩ : ∃ w : ℕ+, (w : ℕ) = l := ⟨⟨l, l0⟩, rfl⟩
      have d := congrArg (dh w) cross
      rw [dh_mul, dh_mul, dh_vA_below hIc (by omega) (by omega),
        top hIc w (by omega), dh_uA hIc' (by omega), off hIc' w (by omega)] at d
      exact absurd (by simpa using d.symm) uI
  have aa : a' = a := by omega
  subst aa width
  obtain ⟨w, hw⟩ : ∃ w : ℕ+, (w : ℕ) = l := ⟨⟨l, l0⟩, rfl⟩
  have signals : vA hIc (t - a') = uA hIc' (t - a') := by
    have d := congrArg (dh w) cross
    rw [dh_mul, dh_mul, dh_vA_below hIc (by omega) (by omega), top hIc' w (by omega),
      dh_uA hIc' (by omega), top hIc w (by omega)] at d
    simpa using d
  have monics : chi hIc' = chi hIc := by
    rw [signals] at cross
    exact mul_left_cancel₀ uI cross
  -- the opening is not an earlier odd date
  have a1 := hI.one_le
  have rise : ∀ {A E : Diagram} (hA : IsConnectedSkew A) (hE : ItemOf A a' l E),
      wordY A a' = 1 ∧ wordX A a' = 0 := by
    intro A E hA hE
    have hcw := closedWord_wordX_wordY hA
    have hlt := hE.lt_span
    have h0 : heightB A (a' - 1) = 1 := hE.cut_left.2
    have cw := closedWord_wordX_wordY hE.connected
    have hEs := hE.span_eq
    have h1 : heightB A a' = heightB A (a' - 1) + 1 := by
      have e := wordHeight_succ (wordX A) (wordY A) (a' - 1)
      rw [show a' - 1 + 1 = a' by omega] at e
      have x0 := hE.wordX_eq 0 (by omega)
      have y0 := hE.wordY_eq 0 (by omega)
      rw [Nat.add_zero] at x0 y0
      change heightB A a' = heightB A (a' - 1) + _ at e
      rw [e, ← x0, ← y0, wordX_zero, wordY_zero]
      norm_num
    have e := wordHeight_succ (wordX A) (wordY A) (a' - 1)
    rw [show a' - 1 + 1 = a' by omega] at e
    change heightB A a' = heightB A (a' - 1) + _ at e
    have b1 := (hcw.binary a' a1 (by omega)).1
    have b2 := (hcw.binary a' a1 (by omega)).2
    omega
  have opening : Odd a' → t ≤ a' := by
    intro o
    by_contra c
    have z := (before a' (by omega) o).1
    have h2 := (vA_eq_zero_iff hC (show a' < span C by have := hI.lt_span; omega)).1 z
    simp only [boundaryX, mem_filter] at h2
    rw [(rise hC hI).2] at h2
    exact zero_ne_one h2.2
  rcases lt_or_eq_of_le at1 with interior | simultaneous
  · -- descent to the item
    exfalso
    have even : ¬ Odd a' := fun o => by
      have := opening o
      omega
    have rodd : Odd (t - a') := Nat.Odd.sub_even at1 odd (Nat.not_odd_iff_even.mp even)
    refine ih (t - a') (by omega) hIc hIc' rodd (by omega) (by omega) (fun s hs os => ?_)
      (Or.inl vI) signals
    have osum : Odd (a' + s) := Even.add_odd (Nat.not_odd_iff_even.mp even) os
    obtain ⟨zv, zu⟩ := before (a' + s) (by omega) osum
    constructor
    · have d := slope_vA_item hC hI J hJ (r := s) (by omega)
      rw [zv, dh_zero, eq_comm, neg_eq_zero, div_eq_zero_iff] at d
      exact d.resolve_right (chi_ne_zero _)
    · have J2 : (J : ℕ) = a' + l := hJ
      have d := slope_uA_item hD hI' J J2 (r := s) (by omega)
      rw [zu, dh_zero, eq_comm, neg_eq_zero, div_eq_zero_iff] at d
      exact d.resolve_right (chi_ne_zero _)
  · subst simultaneous
    exact ⟨l, _, _, hI, hI', l0, monics⟩

/-- **The signal fact** of `subsec:alternating`: at the first positive odd proper date at which
one of `V_C[t]`, `U_D[t]` is nonzero, the two differ. -/
theorem signal_fact {C D : Diagram} (hC : IsConnectedSkew C) (hD : IsConnectedSkew D) {t : ℕ}
    (odd : Odd t) (tC : t < span C) (tD : t < span D)
    (before : ∀ s < t, Odd s → vA hC s = 0 ∧ uA hD s = 0)
    (bad : vA hC t ≠ 0 ∨ uA hD t ≠ 0) : vA hC t ≠ uA hD t := by
  classical
  induction t using Nat.strong_induction_on generalizing C D with
  | _ t ih =>
    intro eq
    have vC : vA hC t ≠ 0 := by
      rcases bad with h | h
      · exact h
      · rwa [eq]
    have uD : uA hD t ≠ 0 := eq ▸ vC
    have t1 : 1 ≤ t := odd.pos
    obtain ⟨l, I, I', hI, hI', l0, monics⟩ := opening_of_slopes hC hD odd tC tD before vC uD
      (fun k _ => congrArg (dh k) eq) ih
    have hIc := hI.connected
    have hIc' := hI'.connected
    have hIs := hI.span_eq
    have hIs' := hI'.span_eq
    have a1 := hI.one_le
    have itemC : IsPositiveItem (wordX C) (wordY C) t (t + l) ∧
        IsPositiveItem (wordX D) (wordY D) t (t + l) := by
      have mk : ∀ {A E : Diagram} (hA : IsConnectedSkew A) (hE : ItemOf A t l E),
          IsPositiveItem (wordX A) (wordY A) t (t + l) := by
        intro A E hA hE
        have cw := closedWord_wordX_wordY hE.connected
        have hEs := hE.span_eq
        refine ⟨a1, by omega, hE.cut_left.2, hE.cut_right.2, fun k h1 h2 => ?_⟩
        have e : wordHeight (wordX A) (wordY A) k = heightB A (t - 1)
            + wordHeight (wordX E) (wordY E) (k - t) := by
          unfold heightB wordHeight
          rw [show k + 1 = t - 1 + 1 + (k - t + 1) by omega, sum_range_add]
          congr 1
          refine sum_congr rfl fun i hi => ?_
          have := mem_range.mp hi
          rw [show t - 1 + 1 + i = t + i by omega, hE.wordX_eq i (by omega),
            hE.wordY_eq i (by omega)]
        have pos := cw.height_pos (k - t) (by omega)
        have h0 : heightB A (t - 1) = 1 := hE.cut_left.2
        omega
      exact ⟨mk hC hI, mk hD hI'⟩
    obtain ⟨M, hM, Ms, Mw, Mx, My⟩ := exists_modified hC hI l0 itemC.1 1 (Or.inr rfl)
    obtain ⟨M', hM', Ms', Mw', Mx', My'⟩ := exists_modified hD hI' l0 itemC.2 0 (Or.inl rfl)
    -- the inputs of the modified words
    have solve : ∀ {A E Mo : Diagram} (hA : IsConnectedSkew A) (hE : ItemOf A t l E)
        (hMo : IsConnectedSkew Mo), span Mo = t + l →
        (∀ k < t + l, k ≠ t → wordX Mo k = wordX A k ∧ wordY Mo k = wordY A k) →
        ∀ c : HField, (∀ x < t, x ∈ boundaryX Mo → vA hA x = 0) →
        (∀ y, y ∉ boundaryY Mo → y < t + l → uA hA y - c * itemList hE.connected t l y = 0) →
        (t ∈ boundaryX Mo → vA hA t = c) →
        chi hMo = -(c * chi hE.connected) := by
      intro A E Mo hA hE hMo hs hwords c below supp at_a
      have hEc := hE.connected
      have hEs := hE.span_eq
      have hlt := hE.lt_span
      set g : ℕ → HField := fun y => if y < t + l
        then uA hA y - c * itemList hEc t l y else 0 with hg
      have heat_g : ∀ x ≤ t + l, heat g x
          = vA hA x - c * heat (itemList hEc t l) x
            - if x = t + l then uA hA x else 0 := by
        intro x hx
        have full : heat g x = heat (fun y => uA hA y - c * itemList hEc t l y
            - if y = t + l then uA hA y else 0) x := by
          refine sum_congr rfl fun y hy => ?_
          have := mem_range.mp hy
          simp only [hg]
          split_ifs with p q
          · omega
          · rw [sub_zero]
          · have : itemList hEc t l y = 0 := by rw [itemList, ite_eq_right (by omega)]
            rw [this]; ring
          · omega
        have h0 : hK 0 = 1 := by simp [hK]
        rw [full, vA]
        unfold heat
        rw [mul_sum, ← sum_sub_distrib]
        have : (if x = t + l then uA hA x else 0)
            = ∑ y ∈ range (x + 1), hK (x - y) * (if y = t + l then uA hA y else 0) := by
          split_ifs with p
          · rw [sum_eq_single x, Nat.sub_self, h0, one_mul, ite_eq_left p]
            · intro y hy hne
              have := mem_range.mp hy
              rw [ite_eq_right (by omega), mul_zero]
            · intro q
              exact absurd (mem_range.mpr (Nat.lt_succ_self x)) q
          · refine (sum_eq_zero fun y hy => ?_).symm
            have := mem_range.mp hy
            rw [ite_eq_right (by omega), mul_zero]
        rw [this, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by ring
      have yJ : wordY A (t + l) = 0 := by
        rw [← hE.wordY_eq l le_rfl]
        exact hEs ▸ (closedWord_wordX_wordY hEc).cap_span.1
      have uJ : uA hA (t + l) = 0 := by
        refine (isInput_uA hA).support _ fun m => ?_
        simp only [boundaryY, mem_filter] at m
        rw [yJ] at m
        exact zero_ne_one m.2
      have xJ : wordX A (t + l) = 1 := by
        rw [← hE.wordX_eq l le_rfl]
        exact hEs ▸ (closedWord_wordX_wordY hEc).cap_span.2
      have vJ : vA hA (t + l) = 0 := by
        refine vA_test hA ?_ hlt.ne
        simp only [boundaryX, mem_filter, mem_range]
        exact ⟨by omega, xJ⟩
      have input : IsInput Mo g := by
        refine ⟨fun y hy => ?_, ?_, fun x hx hxs => ?_⟩
        · simp only [hg]
          split_ifs with p
          · exact supp y hy p
          · rfl
        · simp only [hg, ite_eq_left (show 0 < t + l by omega), uA_zero, itemList,
            ite_eq_right (show ¬ (t ≤ 0 ∧ 0 < t + l) by omega), mul_zero, sub_zero]
        · have hxlt : x < t + l := by
            have h1 := hx
            simp only [boundaryX, mem_filter, mem_range] at h1
            rw [hs] at h1 hxs
            omega
          rw [heat_g x hxlt.le, ite_eq_right (by omega), sub_zero]
          rcases lt_trichotomy x t with p | p | p
          · rw [below x p hx, heat_itemList_low hEc p, mul_zero, sub_zero]
          · subst p
            rw [at_a hx, heat_itemList hEc hEs le_rfl (by omega), Nat.sub_self, vA, heat,
              sum_range_one, Nat.sub_self, uA_zero]
            simp [hK]
          · have xA : x ∈ boundaryX A := by
              simp only [boundaryX, mem_filter, mem_range] at hx ⊢
              exact ⟨by omega, by rw [← (hwords x hxlt (by omega)).1]; exact hx.2⟩
            have xE : x - t ∈ boundaryX E :=
              (hE.mem_boundaryX (k := x - t) (by omega)).mpr
                (by rwa [Nat.add_sub_cancel' p.le])
            rw [vA_test hA xA (by omega), heat_itemList hEc hEs p.le hxlt.le,
              vA_test hEc xE (by omega), mul_zero, sub_zero]
      have eg : g = uA hMo := eq_uA hMo input
      have top2 := vA_span hMo
      rw [vA, ← eg, hs, heat_g (t + l) le_rfl, ite_eq_left rfl, uJ, vJ, sub_zero, zero_sub,
        heat_itemList hEc hEs (by omega) le_rfl, Nat.add_sub_cancel_left] at top2
      rw [← top2, show vA hEc l = chi hEc from hEs ▸ vA_span hEc]
    have inX : ∀ (E : Diagram) (x : ℕ), x ∈ boundaryX E ↔ x ≤ span E ∧ wordX E x = 1 :=
      fun E x => by simp only [boundaryX, mem_filter, mem_range, Nat.lt_succ_iff]
    have inY : ∀ (E : Diagram) (x : ℕ), x ∈ boundaryY E ↔ x ≤ span E ∧ wordY E x = 1 :=
      fun E x => by simp only [boundaryY, mem_filter, mem_range, Nat.lt_succ_iff]
    have c1 : chi hM = -(vA hC t * chi hIc) := by
      refine solve hC hI hM Ms Mw (vA hC t) (fun x hx m => ?_) (fun y hy hyJ => ?_)
        fun _ => rfl
      · have m' := (inX M x).1 m
        exact vA_test hC ((inX C x).2 ⟨by omega, by
          rw [← (Mw x (by omega) (by omega)).1]; exact m'.2⟩) (by omega)
      · have ya : y ≠ t := fun q => hy ((inY M y).2 ⟨by omega, q ▸ My⟩)
        have yC : y ∉ boundaryY C := fun q => hy ((inY M y).2 ⟨by omega, by
          rw [(Mw y hyJ ya).2]; exact ((inY C y).1 q).2⟩)
        have i0 : itemList hIc t l y = 0 := by
          unfold itemList
          split_ifs with p
          · refine (isInput_uA hIc).support _ fun m => yC ?_
            have := (hI.mem_boundaryY (k := y - t) (by omega)).mp m
            rwa [Nat.add_sub_cancel' p.1] at this
          · rfl
        rw [(isInput_uA hC).support y yC, i0, mul_zero, sub_zero]
    have c2 : chi hM' = -(uA hD t * chi hIc') := by
      refine solve hD hI' hM' Ms' Mw' (uA hD t) (fun x hx m => ?_) (fun y hy hyJ => ?_)
        fun m => ?_
      · have m' := (inX M' x).1 m
        have xD : x ∈ boundaryX D := (inX D x).2 ⟨by omega, by
          rw [← (Mw' x (by omega) (by omega)).1]; exact m'.2⟩
        exact vA_test hD xD (by omega)
      · by_cases ya : y = t
        · subst ya
          have : itemList hIc' y l y = 1 := by
            rw [itemList, ite_eq_left (by omega), Nat.sub_self, uA_zero]
          rw [this, mul_one, sub_self]
        · have yD : y ∉ boundaryY D := fun q => hy ((inY M' y).2 ⟨by omega, by
            rw [(Mw' y hyJ ya).2]; exact ((inY D y).1 q).2⟩)
          have i0 : itemList hIc' t l y = 0 := by
            unfold itemList
            split_ifs with p
            · refine (isInput_uA hIc').support _ fun m => yD ?_
              have := (hI'.mem_boundaryY (k := y - t) (by omega)).mp m
              rwa [Nat.add_sub_cancel' p.1] at this
            · rfl
          rw [(isInput_uA hD).support y yD, i0, mul_zero, sub_zero]
      · have m' := (inX M' t).1 m
        rw [Mx'] at m'
        exact absurd m'.2 zero_ne_one
    have same : chi hM = chi hM' := by rw [c1, c2, eq, monics]
    have sch : cellSchur M = cellSchur M' :=
      cellSchur_eq_of_chi_eq hM hM' (Ms.trans Ms'.symm) same
    have schI : cellSchur I' = cellSchur I :=
      cellSchur_eq_of_chi_eq hIc' hIc (hIs'.trans hIs.symm) monics
    -- the tests of the two modified words
    have count := (coequal_invariants hM hM' sch).2.2.1
    have countI := (coequal_invariants hIc' hIc schI).2.2.1
    have split : ∀ (E : Diagram), span E = t + l → (boundaryX E).card
        = ((range t).filter fun x => wordX E x = 1).card
          + (if wordX E t = 1 then 1 else 0)
          + ((Ioo t (t + l)).filter fun x => wordX E x = 1).card
          + (if wordX E (t + l) = 1 then 1 else 0) := by
      intro E hE
      have d : range (t + l + 1)
          = range t ∪ {t} ∪ Ioo t (t + l) ∪ {t + l} := by
        ext x
        simp only [mem_range, mem_union, mem_singleton, mem_Ioo]
        omega
      have one : ∀ k : ℕ, (({k} : Finset ℕ).filter fun x => wordX E x = 1).card
          = if wordX E k = 1 then 1 else 0 := by
        intro k
        rw [filter_singleton]
        split_ifs <;> simp
      rw [boundaryX, hE, d, filter_union, filter_union, filter_union, card_union_of_disjoint,
        card_union_of_disjoint, card_union_of_disjoint, one, one]
      · exact disjoint_filter_filter (by simp)
      · refine disjoint_union_left.mpr ⟨disjoint_filter_filter ?_, disjoint_filter_filter ?_⟩
        · rw [disjoint_left]; intro x h1 h2
          rw [mem_range] at h1; rw [mem_Ioo] at h2; omega
        · simp
      · refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr
          ⟨disjoint_filter_filter ?_, disjoint_filter_filter ?_⟩, disjoint_filter_filter ?_⟩
        · simp
        · rw [disjoint_singleton]; omega
        · rw [disjoint_singleton_right, mem_Ioo]; omega
    have eJ : ∀ {Mo : Diagram} (hMo : IsConnectedSkew Mo), span Mo = t + l →
        wordX Mo (t + l) = 1 := fun hMo hs => hs ▸ (closedWord_wordX_wordY hMo).cap_span.2
    have interior : ((Ioo t (t + l)).filter fun x => wordX M x = 1).card
        = ((Ioo t (t + l)).filter fun x => wordX M' x = 1).card := by
      have shift : ∀ {A E Mo : Diagram} (hA : IsConnectedSkew A) (hE : ItemOf A t l E),
          (∀ k < t + l, k ≠ t → wordX Mo k = wordX A k ∧ wordY Mo k = wordY A k) →
          ((Ioo t (t + l)).filter fun x => wordX Mo x = 1).card
            = ((Ioo 0 l).filter fun x => wordX E x = 1).card := by
        intro A E Mo hA hE hw
        symm
        refine card_bij (fun x _ => t + x) (fun x hx => ?_) (fun _ _ _ _ e => by omega)
          fun y hy => ?_
        · obtain ⟨h1, h2⟩ := mem_filter.mp hx
          rw [mem_Ioo] at h1
          refine mem_filter.mpr ⟨mem_Ioo.mpr (by omega), ?_⟩
          rw [(hw _ (by omega) (by omega)).1, ← hE.wordX_eq x (by omega)]
          exact h2
        · obtain ⟨h1, h2⟩ := mem_filter.mp hy
          rw [mem_Ioo] at h1
          refine ⟨y - t, mem_filter.mpr ⟨mem_Ioo.mpr (by omega), ?_⟩, by omega⟩
          rw [hE.wordX_eq _ (by omega), show t + (y - t) = y by omega,
            ← (hw y h1.2 (by omega)).1]
          exact h2
      rw [shift hC hI Mw, shift hD hI' Mw']
      -- equal monics give equal test counts inside the items
      have part : ∀ {E : Diagram} (hE : IsConnectedSkew E), span E = l →
          (boundaryX E).card = ((Ioo 0 l).filter fun x => wordX E x = 1).card + 1 := by
        intro E hE hEs
        have cw := closedWord_wordX_wordY hE
        have d : range (l + 1) = {0} ∪ Ioo 0 l ∪ {l} := by
          ext x
          simp only [mem_range, mem_union, mem_singleton, mem_Ioo]
          omega
        have x0 : wordX E 0 ≠ 1 := by rw [wordX_zero]; exact zero_ne_one
        have xl : wordX E l = 1 := hEs ▸ cw.cap_span.2
        rw [boundaryX, hEs, d, filter_union, filter_union, filter_singleton,
          filter_singleton, ite_eq_right x0, ite_eq_left xl, empty_union,
          card_union_of_disjoint, card_singleton]
        rw [disjoint_singleton_right, mem_filter, mem_Ioo]
        omega
      have p1 := part hIc hIs
      have p2 := part hIc' hIs'
      omega
    -- before the opening the odd dates are tests of `C`, the inputs of `D` are even
    have fewC : (t - 1) / 2 ≤ ((range t).filter fun x => wordX M x = 1).card := by
      have : (range ((t - 1) / 2)).card
          ≤ ((range t).filter fun x => wordX M x = 1).card := by
        refine card_le_card_of_injOn (fun k => 2 * k + 1) (fun k hk => ?_)
          fun x _ y _ e => by simp at e; omega
        have hk' : 2 * k + 1 < t := by
          have := Finset.mem_range.mp (Finset.mem_coe.mp hk)
          omega
        have o : Odd (2 * k + 1) := ⟨k, rfl⟩
        have z := (before (2 * k + 1) hk' o).1
        have h2 := (vA_eq_zero_iff hC (show 2 * k + 1 < span C from hk'.trans tC)).1 z
        refine mem_filter.mpr ⟨mem_range.mpr hk', ?_⟩
        rw [(Mw _ (hk'.trans (by omega)) hk'.ne).1]
        exact ((inX C _).1 h2).2
      rwa [card_range] at this
    have fewD : ((range t).filter fun x => wordX M' x = 1).card ≤ (t - 1) / 2 := by
      have eqX : ((range t).filter fun x => wordX M' x = 1)
          = (range t).filter fun x => wordX D x = 1 := by
        refine filter_congr fun x hx => ?_
        rw [mem_range] at hx
        rw [(Mw' x (by omega) (by omega)).1]
      have balance : ((range t).filter fun x => wordX D x = 1).card + 1
          = ((range t).filter fun x => wordY D x = 1).card := by
        have e := heightB_eq_card hD (show t - 1 ≤ span D by omega)
        have h1 : heightB D (t - 1) = 1 := hI'.cut_left.2
        have f : ∀ s : ℕ → ℤ, ((range (span D + 1)).filter fun x => s x = 1).filter
            (· ≤ t - 1) = (range t).filter fun x => s x = 1 := by
          intro s
          ext x
          simp only [mem_filter, mem_range]
          constructor
          · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h2, h3⟩; exact ⟨⟨by omega, h3⟩, by omega⟩
        rw [h1, boundaryY, boundaryX, f, f] at e
        omega
      have evens : ((range t).filter fun x => wordY D x = 1).card ≤ (t - 1) / 2 + 1 := by
        have : ((range t).filter fun x => wordY D x = 1)
            ⊆ (range ((t - 1) / 2 + 1)).image fun k => 2 * k := by
          intro x hx
          obtain ⟨h1, h2⟩ := mem_filter.mp hx
          rw [mem_range] at h1
          have even : ¬ Odd x := fun o => by
            have z := (before x h1 o).2
            have m : x ∈ boundaryY D := (inY D x).2 ⟨by omega, h2⟩
            exact (uA_ne_zero_iff hD).mpr m z
          obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp even
          exact mem_image.mpr ⟨k, mem_range.mpr (by omega), by omega⟩
        refine (card_le_card this).trans (card_image_le.trans ?_)
        rw [card_range]
      rw [eqX]
      omega
    rw [split M Ms, split M' Ms', Mx, Mx', eJ hM Ms, eJ hM' Ms', interior] at count
    simp at count
    omega

/-- **Unequal slopes outside simultaneous openings**: at a first bad date either some letter
`h_k`, `k ≥ t`, separates `U_D[t]` from `V_C[t]`, or both words open items at `t` with one width
and one monic. -/
theorem slopes_or_opening {C D : Diagram} (hC : IsConnectedSkew C) (hD : IsConnectedSkew D)
    {t : ℕ} (odd : Odd t) (tC : t < span C) (tD : t < span D)
    (before : ∀ s < t, Odd s → vA hC s = 0 ∧ uA hD s = 0)
    (bad : vA hC t ≠ 0 ∨ uA hD t ≠ 0) :
    (∃ k : ℕ+, t ≤ (k : ℕ) ∧ dh k (uA hD t - vA hC t) ≠ 0) ∨
      ∃ (l : ℕ) (I I' : Diagram) (hI : ItemOf C t l I) (hI' : ItemOf D t l I'), 0 < l ∧
        chi hI'.connected = chi hI.connected := by
  classical
  have t1 : 1 ≤ t := odd.pos
  by_cases sl : ∀ k : ℕ+, t ≤ (k : ℕ) → dh k (vA hC t) = dh k (uA hD t)
  swap
  · push Not at sl
    obtain ⟨k, hk, ne⟩ := sl
    exact Or.inl ⟨k, hk, by rw [dh_sub]; exact sub_ne_zero.mpr (Ne.symm ne)⟩
  have both : vA hC t ≠ 0 ∧ uA hD t ≠ 0 := by
    rcases bad with q | q
    · obtain ⟨k, hk, ne⟩ := exists_slope hC t1 tC q (Or.inl rfl)
      exact ⟨q, fun z => ne (by rw [sl k hk, z, dh_zero])⟩
    · obtain ⟨k, hk, ne⟩ := exists_slope hD t1 tD q (Or.inr rfl)
      exact ⟨fun z => ne (by rw [← sl k hk, z, dh_zero]), q⟩
  exact Or.inr (opening_of_slopes hC hD odd tC tD before both.1 both.2 sl
    fun m _ _ _ hC' hD' o a b c d => signal_fact hC' hD' o a b c d)

end SkewExistenceAyb.Coefficient
