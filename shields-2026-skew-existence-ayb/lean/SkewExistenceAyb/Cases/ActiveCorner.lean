/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Width
import SkewExistenceAyb.Cases.ActiveColumn

/-!
# An active corner of the physical leading reach (`subsec:active-column`)

`N = m + H`, the difference `[X]` of the two words has leading reach `H` on the multiples of `p`,
`H < p`.  A matched item wider than `H` satisfies `eq:active-interior`; hence a free active corner
`(x, x + H)` is covered by no item wider than `H`, one of the two words has the item
`[x, x + H]`, and both have the cuts immediately before `x` and after `x + H`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix MvPolynomial
open PowerSeries (coeff)

variable {N m H A l p x : ℕ}

namespace Coequal

private theorem coeff_mul_sub {K : ℕ} (hK : 0 < K) {f g f' g' : PowerSeries HField}
    (hf : ∀ k < K, coeff k f = coeff k f') (hg : ∀ k < K, coeff k g = coeff k g')
    (cf : PowerSeries.constantCoeff f = 1) (cg : PowerSeries.constantCoeff g = 1)
    (cf' : PowerSeries.constantCoeff f' = 1) (cg' : PowerSeries.constantCoeff g' = 1) :
    coeff K (f * g) - coeff K (f' * g')
      = (coeff K f - coeff K f') + (coeff K g - coeff K g') := by
  have c0 : ∀ e : PowerSeries HField, PowerSeries.constantCoeff e = 1 → coeff 0 e = 1 :=
    fun e he => by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have split : ∀ e e' : PowerSeries HField, PowerSeries.constantCoeff e = 1 →
      PowerSeries.constantCoeff e' = 1 → coeff K (e * e')
        = coeff K e' + (∑ j ∈ Finset.range (K - 1), coeff (j + 1) e * coeff (K - (j + 1)) e')
          + coeff K e := by
    intro e e' he he'
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have : K.succ = (K - 1) + 1 + 1 := by omega
    rw [this, Finset.sum_range_succ, Finset.sum_range_succ']
    have e1 : K - 1 + 1 = K := by omega
    simp only [e1, Nat.sub_zero, Nat.sub_self, c0 e he, c0 e' he', one_mul, mul_one]
    ring
  rw [split f g cf cg, split f' g' cf' cg']
  have : ∑ j ∈ Finset.range (K - 1), coeff (j + 1) f * coeff (K - (j + 1)) g
      = ∑ j ∈ Finset.range (K - 1), coeff (j + 1) f' * coeff (K - (j + 1)) g' := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [hf (j + 1) (by omega), hg (K - (j + 1)) (by omega)]
  rw [this]; ring


variable {F G : Diagram}

/-- **A widest covering matches in place and monic**: an item `[A, e]` of `F` wider than the
leading reach, contained in no wider item of `G`, is an item of `G` with the same monic. -/
theorem matched_of_widest (h : Coequal F G N) (hN : N = m + H)
    (vX : VanishesBelow (ent h.xM) N m) {e : ℕ}
    (item : IsPositiveItem (wordX F) (wordY F) A e) (eN : e < N) (wide : H < e - A)
    (widest : ∀ b e', IsPositiveItem (wordX G) (wordY G) b e' → e' < N → b ≤ A → e ≤ e' →
      e' - b ≤ e - A) :
    IsPositiveItem (wordX G) (wordY G) A e ∧
      ∃ D D', Matched (D := D) (D' := D') h A (e - A) := by
  have A1 := item.one_le
  have Ae := item.lt
  obtain ⟨D, hD⟩ := exists_itemOf h.left item (h.span_left.symm ▸ eN)
  have eq : A + (e - A) = e := by omega
  have hF := hD.extreme_ne_zero h.left h.span_left
  have h0 : ent h.xM A (N - (A + (e - A))) = 0 := vX _ _ (by omega) (by omega) (by omega)
  rw [h.ent_xM, sub_eq_zero] at h0
  have hG : ent (cM h.right h.span_right) A (N - e) ≠ 0 := by
    rw [eq] at h0 hF
    exact h0 ▸ hF
  obtain ⟨b, e', hb, he, hitem, heN⟩ :=
    exists_item_of_cM_ne_zero h.right h.span_right A1 Ae eN hG
  have heN' : e' < N := h.span_right ▸ heN
  have := widest b e' hitem heN' hb he
  obtain rfl : A = b := by omega
  obtain rfl : e = e' := by omega
  obtain ⟨D', hD'⟩ := exists_itemOf h.right hitem heN
  have h1 := hD.extreme h.left h.span_left
  have h2 := hD'.extreme h.right h.span_right
  rw [h0, h1, neg_inj, _root_.inv_inj] at h2
  exact ⟨hitem, D, D', ⟨hD, hD', h2.symm⟩⟩

/-- **`eq:active-interior`**: on a matched item `[A, A + l]` wider than the leading reach, the two
ends of the interior of length `l - H` are opposite, and the interior repeats the initial one. -/
theorem active_interior {D₀ D₀' : Diagram} {h : Coequal F G N}
    (M : Matched (D := D₀) (D' := D₀') h A l) (hN : N = m + H)
    (vX : VanishesBelow (ent h.xM) N m) (hl : H < l) :
    diagList (ent h.xM) m (A + (l - H)) = -diagList (ent h.xM) m A ∧
      ∀ i, 0 < i → i < l - H → diagList (ent h.xM) m (A + i) = diagList (ent h.xM) m i := by
  have hal : A + l < N := h.span_left ▸ M.left.lt_span
  have hA1 := M.left.one_le
  set a := diagList (ent h.xM) m with hadef
  have aval : ∀ i ≤ m, a i = ent h.xM i (m - i) := fun i hi => by
    rw [hadef, diagList, ite_eq_left hi]
  set K := l - H with hK
  have hK0 : 0 < K := by omega
  have hKm : K ≤ m := by omega
  have huK : A + K < m := by omega
  have hum : A < m := by omega
  set chiD := chi M.left.connected with hchiD
  have hchi0 : chiD ≠ 0 := chi_ne_zero _
  have intr : ∀ (M : Matched (D := D₀) (D' := D₀') h A l) (p : ℕ) (s : ℕ+),
      0 < p → (s : ℕ) ≤ N →
      Agree p (M.left.nu h.left) (M.right.nu h.right) →
      coeff p (qS M.right.connected s) - coeff p (qS M.left.connected s)
        = coeff p (qS h.right s) - coeff p (qS h.left s) := by
    intro M p s hp hs hν
    have e := congrArg (dh s) (M.zlog_diff p)
    have hz : coeff p (zl (M.right.nu h.right)) = coeff p (zl (M.left.nu h.left)) := by
      have c1 : PowerSeries.constantCoeff (M.left.nu h.left) ≠ 0 := by
        rw [(constantCoeff_nu M.left h.left).1]; exact one_ne_zero
      have c2 : PowerSeries.constantCoeff (M.right.nu h.right) ≠ 0 := by
        rw [(constantCoeff_nu M.right h.right).1]; exact one_ne_zero
      exact (hν.zl c1 c2 p le_rfl).symm
    rw [hz, sub_self, add_zero, dh_sub, dh_sub, dh_coeff_zlog, dh_coeff_zlog, dh_coeff_zlog,
      dh_coeff_zlog, ← mul_sub, ← mul_sub] at e
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne') e
  have amb0 : ∀ (p : ℕ) (s : ℕ+), p ≤ N → (s : ℕ) ≤ N → p + H < s →
      coeff p (qS h.right s) - coeff p (qS h.left s) = 0 := fun p s hp hs hlt =>
    h.reach_bound vX s hs hp (by omega)
  have amb1 : ∀ (p : ℕ) (s : ℕ+), p ≤ m → (s : ℕ) = p + H →
      coeff p (qS h.right s) - coeff p (qS h.left s) = a p := fun p s hp hs =>
    h.reach_eq (by omega) vX s hp (by omega)
  have nuagree : ∀ (M : Matched (D := D₀) (D' := D₀') h A l) (n : ℕ), n ≤ l →
      Agree n (M.left.mu h.left) (M.right.mu h.right) →
      Agree n (M.left.nu h.left) (M.right.nu h.right) := by
    intro M n hn hμ
    have c1 : PowerSeries.constantCoeff (M.left.mu h.left) ≠ 0 := by
      rw [(constantCoeff_nu M.left h.left).2]; exact one_ne_zero
    have c2 : PowerSeries.constantCoeff (M.right.mu h.right) ≠ 0 := by
      rw [(constantCoeff_nu M.right h.right).2]; exact one_ne_zero
    have hmul : Agree n (M.left.nu h.left * M.left.mu h.left)
        (M.right.nu h.right * M.right.mu h.right) := fun k hk => M.nu_mul_mu k (hk.trans hn)
    have := hmul.mul (hμ.inv c1 c2)
    rwa [mul_assoc, PowerSeries.mul_inv_cancel _ c1, mul_one, mul_assoc,
      PowerSeries.mul_inv_cancel _ c2, mul_one] at this
  -- the column multipliers
  have row : ∀ y ≤ K, ent h.xM A (N - (A + l - y))
      = (coeff y (M.left.mu h.left) - coeff y (M.right.mu h.right)) * chiD⁻¹ := by
    intro y hy
    rw [h.ent_xM, M.right.opening_row h.right h.span_right (by omega),
      M.left.opening_row h.left h.span_left (by omega), M.chi_eq]
    ring
  have hμlow : ∀ y < K, coeff y (M.left.mu h.left) = coeff y (M.right.mu h.right) := by
    intro y hy
    have h0 : ent h.xM A (N - (A + l - y)) = 0 := vX _ _ (by omega) (by omega) (by omega)
    rw [row y hy.le] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (inv_ne_zero hchi0))
  have hμK : a A * chiD
      = coeff K (M.left.mu h.left) - coeff K (M.right.mu h.right) := by
    have e := row K le_rfl
    rw [show N - (A + l - K) = m - A by omega, ← aval A hum.le] at e
    rw [e, inv_mul_cancel_right₀ hchi0]
  have hνlow : ∀ k < K, coeff k (M.left.nu h.left) = coeff k (M.right.nu h.right) := by
    intro k hk
    exact nuagree M (K - 1) (by omega) (fun j hj => hμlow j (by omega)) k (by omega)
  have c1 := constantCoeff_nu M.left h.left
  have c2 := constantCoeff_nu M.right h.right
  have hνK : coeff K (M.right.nu h.right) - coeff K (M.left.nu h.left) = a A * chiD := by
    have e := coeff_mul_sub hK0 hνlow hμlow c1.1 c1.2 c2.1 c2.2
    rw [M.nu_mul_mu K (by omega), sub_self] at e
    rw [hμK]
    linear_combination e
  have endEq : a (A + K) = -a A := by
    have e : ent h.xM (A + K) (N - (A + l))
        = -((coeff K (M.right.nu h.right) - coeff K (M.left.nu h.left)) * chiD⁻¹) := by
      rw [h.ent_xM, M.right.closing_col h.right h.span_right (by omega),
        M.left.closing_col h.left h.span_left (by omega), M.chi_eq]
      ring
    rw [show N - (A + l) = m - (A + K) by omega, ← aval (A + K) huK.le, hνK,
      mul_inv_cancel_right₀ hchi0] at e
    exact e
  have shift : ∀ i, 0 < i → i < K → a (A + i) = a i := by
    intro i hi0 hiK
    have hd := M.diff (x := i) (y := K - i) (by omega) (by omega)
      (fun k hk => hνlow k (by omega)) (fun k hk => hμlow k (by omega))
    rw [show N - (A + l - (K - i)) = m - (A + i) by omega, ← aval (A + i) (by omega)] at hd
    have zlow : ∀ p ≤ i, ∀ q ≤ K - i, ¬ (p = i ∧ q = K - i) → ent M.coequal.xM p q = 0 := by
      intro p hp q hq hne
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · rw [ent_of_lt _ (Nat.succ_pos l) (by omega)]
        exact M.coequal.xM_zero_row _
      have logs : ∀ s : ℕ+, p + H < s → (s : ℕ) ≤ l →
          coeff p (qS M.right.connected s) = coeff p (qS M.left.connected s) := by
        intro s hs hsl
        have e := intr M p s hp0 (by omega) (fun k hk => hνlow k (by omega))
        exact sub_eq_zero.mp (e.trans (amb0 p s (by omega) (by omega) hs))
      rcases hp.lt_or_eq with hpi | rfl
      · exact row_zero_of_logs M.coequal (q := K - i) (by omega) (by omega)
          (fun s hs hsl => logs s (by omega) hsl) q hq
      · have hq' : q ≤ K - p - 1 := by
          rcases hq.lt_or_eq with hlt | heq
          · omega
          · exact absurd ⟨rfl, heq⟩ hne
        exact row_zero_of_logs M.coequal (q := K - p - 1) (by omega) (by omega)
          (fun s hs hsl => logs s (by omega) hsl) q hq'
    have corner : ent M.coequal.xM i (K - i) = a i := by
      set s : ℕ+ := ⟨i + H, by omega⟩ with hs
      have hsv : (s : ℕ) = i + H := rfl
      have e := intr M i s hi0 (by omega) (fun k hk => hνlow k (by omega))
      rw [amb1 i s (by omega) hsv, M.coequal.log_row s (by omega) (by omega),
        Finset.sum_eq_single (K - i)] at e
      · have hw : coeff 0 (wS M.coequal.left) = 1 := by
          rw [coeff_wS, pairedW]; simp [uA_zero]
        rwa [show l - (s : ℕ) - (K - i) = 0 by omega, hw, mul_one] at e
      · intro b hb hne
        have := Finset.mem_range.mp hb
        rw [zlow i le_rfl b (by omega) (fun c => hne c.2), zero_mul]
      · exact fun hn => absurd (Finset.mem_range.mpr (by omega)) hn
    rw [hd, Finset.sum_eq_single i, Finset.sum_eq_single (K - i)]
    · rw [Nat.sub_self, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, c1.1, c1.2, one_mul, one_mul, corner]
    · intro q hq hne
      have := Finset.mem_range.mp hq
      rw [zlow i le_rfl q (by omega) (fun c => hne c.2), mul_zero]
    · simp
    · intro p hp hne
      have := Finset.mem_range.mp hp
      refine Finset.sum_eq_zero fun q hq => ?_
      have := Finset.mem_range.mp hq
      rw [zlow p (by omega) q (by omega) (fun c => hne c.1), mul_zero]
    · simp
  exact ⟨endEq, shift⟩

/-- The setting of `subsec:active-column` at a corner: the leading diagonal is supported on `p ℤ`
with `H < p`, the corner `(x, x + H)` is active, and no positive item of width at least `p + H`
covers it on either word. -/
structure FreeCorner (h : Coequal F G N) (m H p x : ℕ) : Prop where
  total : N = m + H
  below : VanishesBelow (ent h.xM) N m
  reach : 0 < H
  lt_period : H < p
  supp : ∀ i, diagList (ent h.xM) m i ≠ 0 → p ∣ i
  active : diagList (ent h.xM) m x ≠ 0
  free : ∀ b e, h.Covers x H b e → e - b < p + H

theorem covers_swap (h : Coequal F G N) {u H b e : ℕ} :
    h.swap.Covers u H b e ↔ h.Covers u H b e := by
  unfold Covers
  rw [or_comm]

theorem FreeCorner.swap {h : Coequal F G N} (C : FreeCorner h m H p x) :
    FreeCorner h.swap m H p x :=
  ⟨C.total, h.vanish_swap C.below, C.reach, C.lt_period,
    fun i ne => C.supp i (fun z => ne (by rw [h.diag_swap, z, neg_zero])),
    by
      rw [h.diag_swap]
      exact neg_ne_zero.2 C.active,
    fun b e c => C.free b e (h.covers_swap.1 c)⟩

/-- The active corner lies inside the diagonal. -/
theorem FreeCorner.inside {h : Coequal F G N} (C : FreeCorner h m H p x) : 1 ≤ x ∧ x < m := by
  have act := C.active
  unfold diagList at act
  split_ifs at act with xm
  swap
  · exact absurd rfl act
  refine ⟨Nat.pos_of_ne_zero fun z => act ?_, lt_of_le_of_ne xm fun e => act ?_⟩
  · rw [z, h.ent_xM, ent_cM_row_zero, ent_cM_row_zero, sub_zero]
  · rw [e, Nat.sub_self, h.ent_xM, ent_cM_col_zero, ent_cM_col_zero, sub_zero]

private theorem no_wide_of_widest {h : Coequal F G N} (C : FreeCorner h m H p x) {b e : ℕ}
    (item : IsPositiveItem (wordX F) (wordY F) b e) (eN : e < N) (bx : b ≤ x) (xe : x + H ≤ e)
    (wide : H < e - b) (widest : ∀ b' e', h.Covers x H b' e' → e' - b' ≤ e - b) : False := by
  have hb := item.one_le
  have small := C.free b e ⟨Or.inl item, eN, bx, xe⟩
  obtain ⟨-, D, D', M⟩ := h.matched_of_widest C.total C.below item eN wide
    fun b' e' it e'N b'b ee' => widest b' e' ⟨Or.inr it, e'N, by omega, by omega⟩
  obtain ⟨ends, inner⟩ := active_interior M C.total C.below wide
  obtain ⟨z0, z1, z2⟩ := Induction.active_interior_zero (A := b) (L := e - b - H) C.supp
    (by omega) (by have := C.lt_period; omega) ends inner
  refine C.active ?_
  obtain ⟨j, rfl⟩ : ∃ j, x = b + j := ⟨x - b, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · simpa using z0
  rcases eq_or_lt_of_le (show j ≤ e - b - H by omega) with rfl | jl
  · exact z1
  · exact z2 j j0 jl

/-- **A free active corner is covered by no item wider than the leading reach.** -/
theorem FreeCorner.covering_le {h : Coequal F G N} (C : FreeCorner h m H p x) {b e : ℕ}
    (c : h.Covers x H b e) : e - b ≤ H := by
  classical
  by_contra wide
  let P : ℕ → Prop := fun w => ∃ b e, h.Covers x H b e ∧ e - b = w
  have eN : e < N := c.2.1
  have Pw : P (e - b) := ⟨b, e, c, rfl⟩
  have le := Nat.le_findGreatest (P := P) (n := N) (show e - b ≤ N by omega) Pw
  obtain ⟨b', e', c', w'⟩ := Nat.findGreatest_spec (P := P) (n := N) (show e - b ≤ N by omega) Pw
  have widest : ∀ b'' e'', h.Covers x H b'' e'' → e'' - b'' ≤ e' - b' := fun b'' e'' c'' => by
    have : e'' < N := c''.2.1
    rw [w']
    exact Nat.le_findGreatest (by omega) ⟨b'', e'', c'', rfl⟩
  obtain ⟨item | item, e'N, b'x, xe'⟩ := c'
  · exact no_wide_of_widest C item e'N b'x xe' (by omega) widest
  · exact no_wide_of_widest C.swap item e'N b'x xe' (by omega)
      fun b'' e'' c'' => widest b'' e'' (h.covers_swap.1 c'')

/-- **The owner**: one of the two words has the positive item `[x, x + H]`. -/
theorem FreeCorner.owner {h : Coequal F G N} (C : FreeCorner h m H p x) :
    IsPositiveItem (wordX F) (wordY F) x (x + H) ∨
      IsPositiveItem (wordX G) (wordY G) x (x + H) := by
  obtain ⟨x1, xm⟩ := C.inside
  have hN := C.total
  have H0 := C.reach
  have entry : ent h.xM x (N - (x + H)) ≠ 0 := by
    have act := C.active
    rwa [diagList, ite_eq_left xm.le, show m - x = N - (x + H) by omega] at act
  have found : ∃ b e, h.Covers x H b e := by
    rw [h.ent_xM] at entry
    by_cases z : ent (cM h.right h.span_right) x (N - (x + H)) = 0
    · rw [z, zero_sub, neg_ne_zero] at entry
      obtain ⟨b, e, hb, he, item, eN⟩ := exists_item_of_cM_ne_zero h.left h.span_left x1
        (show x < x + H by omega) (by omega) entry
      exact ⟨b, e, Or.inl item, h.span_left ▸ eN, hb, he⟩
    · obtain ⟨b, e, hb, he, item, eN⟩ := exists_item_of_cM_ne_zero h.right h.span_right x1
        (show x < x + H by omega) (by omega) z
      exact ⟨b, e, Or.inr item, h.span_right ▸ eN, hb, he⟩
  obtain ⟨b, e, c⟩ := found
  have := C.covering_le c
  obtain ⟨item, -, bx, xe⟩ := c
  obtain rfl : b = x := by omega
  obtain rfl : e = b + H := by omega
  exact item

/-- No difference entry crosses either separation of a free active corner, once the strict entries
of reach below `H` vanish there: at reach `H` by the support on `p ℤ`, above `H` by the leading
reach. -/
private theorem crossing {h : Coequal F G N} (C : FreeCorner h m H p x)
    (blank : ∀ u T, 0 < T → T < H → u + T ≤ N →
      (x ≤ u + T ∧ u < x) ∨ (x + H < u + T ∧ u ≤ x + H) → ent h.xM u (N - (u + T)) = 0)
    {s u v : ℕ} (hs : s = x - 1 ∨ s = x + H) (us : u ≤ s) (sv : s < v) (vN : v ≤ N) :
    ent h.xM u (N - v) = 0 := by
  obtain ⟨x1, xm⟩ := C.inside
  have hN := C.total
  rcases lt_trichotomy (v - u) H with lt | eq | gt
  · have := blank u (v - u) (by omega) lt (by omega) (by omega)
    rwa [show u + (v - u) = v by omega] at this
  · by_contra ne
    have au : diagList (ent h.xM) m u ≠ 0 := by
      rwa [diagList, ite_eq_left (by omega : u ≤ m), show m - u = N - v by omega]
    have pu := C.supp u au
    have px := C.supp x C.active
    have lp := C.lt_period
    rcases hs with rfl | rfl
    · have := Nat.le_of_dvd (by omega : 0 < x - u) (Nat.dvd_sub px pu)
      omega
    · have := Nat.le_of_dvd (by omega : 0 < u - x) (Nat.dvd_sub pu px)
      omega
  · exact C.below _ _ (by omega) (by omega) (by omega)

private theorem cuts_of_owner {h : Coequal F G N} (C : FreeCorner h m H p x)
    (blank : ∀ u T, 0 < T → T < H → u + T ≤ N →
      (x ≤ u + T ∧ u < x) ∨ (x + H < u + T ∧ u ≤ x + H) → ent h.xM u (N - (u + T)) = 0)
    (own : IsPositiveItem (wordX F) (wordY F) x (x + H)) {s : ℕ} (hs : s = x - 1 ∨ s = x + H) :
    IsCut F s ∧ IsCut G s := by
  obtain ⟨x1, xm⟩ := C.inside
  have hN := C.total
  have xN : x + H < N := by omega
  obtain ⟨D, hD⟩ := exists_itemOf h.left own (h.span_left.symm ▸ xN)
  have cutF : IsCut F s := by
    rcases hs with rfl | rfl
    · exact hD.cut_left
    · have := hD.cut_right
      rwa [show x + (x + H - x) = x + H by omega] at this
  refine ⟨cutF, ?_⟩
  have sN : s < N := by omega
  have cw := closedWord_wordX_wordY h.right
  have spanG := h.span_right
  rcases Nat.eq_zero_or_pos s with s0 | s0
  · exact ⟨by omega, s0 ▸ cw.height_first⟩
  rcases eq_or_lt_of_le (show s + 1 ≤ N by omega) with last | sN'
  · refine ⟨by omega, ?_⟩
    rw [show s = span G - 1 by omega]
    exact cw.height_pred
  by_contra cutG
  obtain ⟨a, b, as, sb, item, bN⟩ := exists_covering_item h.right s0 (show s < s + 1 by omega)
    (by omega) fun c c1 c2 cc => cutG (by rwa [show c = s by omega] at cc)
  obtain ⟨E, hE⟩ := exists_itemOf h.right item bN
  have hG := hE.extreme_ne_zero h.right h.span_right
  have ab : a + (b - a) = b := by have := item.lt; omega
  rw [ab] at hG
  have zF := cM_eq_zero_of_cut h.left h.span_left cutF as (show s < b by omega) (by omega)
  have z := crossing C blank hs as (show s < b by omega) (by omega)
  rw [h.ent_xM, zF, sub_zero] at z
  exact hG z

/-- **The two cuts** (`subsec:active-column`): both words have cuts immediately before `x` and
after `x + H`.  `blank` is the vanishing of the strict entries of reach below `H` across the two
separations: the blanks of the proper lists and the missing reaches. -/
theorem FreeCorner.cuts {h : Coequal F G N} (C : FreeCorner h m H p x)
    (blank : ∀ u T, 0 < T → T < H → u + T ≤ N →
      (x ≤ u + T ∧ u < x) ∨ (x + H < u + T ∧ u ≤ x + H) → ent h.xM u (N - (u + T)) = 0) :
    IsCut F (x - 1) ∧ IsCut F (x + H) ∧ IsCut G (x - 1) ∧ IsCut G (x + H) := by
  have blank' : ∀ u T, 0 < T → T < H → u + T ≤ N →
      (x ≤ u + T ∧ u < x) ∨ (x + H < u + T ∧ u ≤ x + H) →
      ent h.swap.xM u (N - (u + T)) = 0 := fun u T a b c d => by
    rw [h.ent_swap, blank u T a b c d, neg_zero]
  rcases C.owner with own | own
  · exact ⟨(cuts_of_owner C blank own (Or.inl rfl)).1, (cuts_of_owner C blank own (Or.inr rfl)).1,
      (cuts_of_owner C blank own (Or.inl rfl)).2, (cuts_of_owner C blank own (Or.inr rfl)).2⟩
  · exact ⟨(cuts_of_owner C.swap blank' own (Or.inl rfl)).2,
      (cuts_of_owner C.swap blank' own (Or.inr rfl)).2,
      (cuts_of_owner C.swap blank' own (Or.inl rfl)).1,
      (cuts_of_owner C.swap blank' own (Or.inr rfl)).1⟩

end Coequal

end SkewExistenceAyb
