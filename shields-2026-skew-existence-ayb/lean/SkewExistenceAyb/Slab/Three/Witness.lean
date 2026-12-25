/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Three.Final

/-!
# A witness for `lem:short-slab` with `c < e` and three slabs

The hypotheses of `Three.short_slab_of_assumptions` hold with `b = d = 6`, `c = 1`, `e = 2`, on a
word of span `19` whose items are the intervals `[6 j + 2, 6 j + 4]`, compared with its half
turn.  The leading list is nonzero, of least period `6`.
-/

namespace SkewExistenceAyb.Slab.Three

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

/-! ## The word -/

private def XX (k : ℕ) : ℤ := if k = 19 ∨ (k % 6 = 4 ∧ k < 19) then 1 else 0

private def YY (k : ℕ) : ℤ := if k = 0 ∨ (k % 6 = 2 ∧ k < 19) then 1 else 0

private lemma heights (k : ℕ) (hk : k < 19) :
    wordHeight XX YY k = if k % 6 = 2 ∨ k % 6 = 3 then 2 else 1 := by
  induction k with
  | zero =>
    rw [wordHeight_zero]
    decide
  | succ k ih =>
    rw [wordHeight_succ, ih (by omega)]
    have h31 : k + 1 ≠ 19 := by omega
    have r : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
    have n : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
    unfold XX YY
    rcases r with r | r | r | r | r | r <;> simp [r, n, h31, hk]

private lemma closed : ClosedWord 19 XX YY := by
  have last : wordHeight XX YY 19 = 0 := by
    rw [show (19 : ℕ) = 18 + 1 from rfl, wordHeight_succ, heights 18 (by omega)]
    decide
  refine ⟨by omega, by decide, by decide, fun k _ _ => ?_, fun k hk => ?_, last⟩
  · unfold XX YY
    constructor <;> split_ifs <;> simp
  · rw [heights k hk]
    split_ifs <;> omega

private theorem word : ∃ B : Diagram, IsConnectedSkew B ∧ span B = 19 ∧
    ∀ k, k ≤ 19 → wordX B k = XX k ∧ wordY B k = YY k := by
  obtain ⟨B, h1, h2, h3, -⟩ := exists_connectedSkew_of_closedWord closed
  exact ⟨B, h1, h2, h3⟩

private noncomputable def F : Diagram := word.choose

private lemma F_conn : IsConnectedSkew F := word.choose_spec.1

private lemma F_span : span F = 19 := word.choose_spec.2.1

private lemma F_word (k : ℕ) (hk : k ≤ 19) : wordX F k = XX k ∧ wordY F k = YY k :=
  word.choose_spec.2.2 k hk

private lemma F_Y (k : ℕ) : k ∈ boundaryY F ↔ k = 0 ∨ (k % 6 = 2 ∧ k < 19) := by
  unfold boundaryY
  rw [mem_filter, mem_range, F_span]
  by_cases hk : k ≤ 19
  · rw [(F_word k hk).2]
    unfold YY
    split_ifs with c
    · exact ⟨fun _ => c, fun _ => ⟨by omega, rfl⟩⟩
    · exact ⟨fun h => absurd h.2 zero_ne_one, fun h => absurd h c⟩
  · exact ⟨fun h => by omega, fun h => by omega⟩

private lemma F_X (k : ℕ) : k ∈ boundaryX F ↔ k = 19 ∨ (k % 6 = 4 ∧ k < 19) := by
  unfold boundaryX
  rw [mem_filter, mem_range, F_span]
  by_cases hk : k ≤ 19
  · rw [(F_word k hk).1]
    unfold XX
    split_ifs with c
    · exact ⟨fun _ => c, fun _ => ⟨by omega, rfl⟩⟩
    · exact ⟨fun h => absurd h.2 zero_ne_one, fun h => absurd h c⟩
  · exact ⟨fun h => by omega, fun h => by omega⟩

private lemma F_cut {k : ℕ} (hk : k < 19) (r : k % 6 ≠ 2 ∧ k % 6 ≠ 3) : IsCut F k := by
  refine ⟨by rw [F_span]; exact hk, ?_⟩
  have e : heightB F k = wordHeight XX YY k := by
    unfold heightB wordHeight
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [(F_word i (by omega)).1, (F_word i (by omega)).2]
  rw [e, heights k hk, ite_eq_right (by omega)]

/-! ## The entries -/

private noncomputable def Λ (a b : ℕ) : HField := SkewExistenceAyb.ent (lM F_conn F_span) a b

private noncomputable def dd (k : ℕ) : HField := coeff k (uS F_conn)⁻¹

private noncomputable def ee (k : ℕ) : HField := coeff k (uS (isConnectedSkew_rotate F_conn))⁻¹

private noncomputable def entry (x y : ℕ) : HField :=
  SkewExistenceAyb.ent (cM F_conn F_span) x (19 - y)

private lemma Λ_eq {a b : ℕ} (ha : a < 20) (hb : b < 20) :
    Λ a b = lM F_conn F_span ⟨a, ha⟩ ⟨b, hb⟩ := ent_of_lt _ ha hb

private lemma Λ_cut {a b k : ℕ} (hk : k < 19) (r : k % 6 ≠ 2 ∧ k % 6 ≠ 3) (ha : a ≤ k)
    (hb : k < b) : Λ a b = 0 := by
  by_cases h : a < 20 ∧ b < 20
  · rw [Λ_eq h.1 h.2]
    exact lM_eq_zero_of_cut _ _ (F_cut hk r) ha hb
  · exact dite_eq_right h

private lemma Λ_row {a b : ℕ} (h : ¬(a % 6 = 2 ∧ a < 19)) : Λ a b = 0 := by
  by_cases hab : a < 20 ∧ b < 20
  swap
  · exact dite_eq_right hab
  rw [Λ_eq hab.1 hab.2]
  refine (isProperInv_lM F_conn F_span).row_eq_zero (fun c => ?_) _
  rcases (F_Y a).1 c.1 with h0 | h0
  · exact c.2 h0
  · exact h h0

private lemma Λ_col {a b : ℕ} (h : ¬(b % 6 = 4 ∧ b < 19)) : Λ a b = 0 := by
  by_cases hab : a < 20 ∧ b < 20
  swap
  · exact dite_eq_right hab
  rw [Λ_eq hab.1 hab.2]
  refine (isProperInv_lM F_conn F_span).col_eq_zero (fun c => ?_) _
  have c2 : b ≠ 19 := c.2
  rcases (F_X b).1 c.1 with h0 | h0
  · exact c2 h0
  · exact h h0

/-- The proper inverse commutes with the translation by the period. -/
private lemma Λ_period {a b : ℕ} (ha : a ≤ 13) (hb : b ≤ 13) : Λ (a + 6) (b + 6) = Λ a b := by
  rcases Nat.eq_zero_or_pos a with rfl | a0
  · rw [Λ_row (a := 0) (by omega), Λ_row (a := 0 + 6) (by omega)]
  rcases Nat.eq_zero_or_pos b with rfl | b0
  · rw [Λ_col (b := 0) (by omega), Λ_col (b := 0 + 6) (by omega)]
  have w : Window F_conn F_span 0 13 :=
    ⟨by omega, sep_zero _ _, sep_of_isCut _ _ (F_cut (by omega) (by omega))⟩
  have w' : Window F_conn F_span 6 13 :=
    ⟨by omega, sep_of_isCut _ _ (F_cut (by omega) (by omega)), by
      rw [show 6 + 13 = 19 from rfl]
      exact sep_end _ _⟩
  have hS' : wS w' = wS w := by
    unfold wS
    refine filter_congr fun k _ => ?_
    have := k.isLt
    rw [pos_val, pos_val, F_Y, F_Y]
    omega
  have hP' : wP w' = wP w := by
    unfold wP
    refine filter_congr fun k _ => ?_
    have := k.isLt
    rw [pos_val, pos_val, F_X, F_X]
    omega
  have h1 := isPaddedInverse_window w
  have h2 := isPaddedInverse_window w'
  rw [hS', hP'] at h2
  have e := congrFun (congrFun (paddedInverse_unique h2 h1) ⟨a - 1, by omega⟩) ⟨b - 1, by omega⟩
  change lM F_conn F_span (pos w' _) (pos w' _) = lM F_conn F_span (pos w _) (pos w _) at e
  rw [Λ_eq (by omega) (by omega), Λ_eq (by omega) (by omega)]
  convert e using 2 <;> exact Fin.ext (by simp only [pos_val]; omega)

private lemma entry_eq (x y : ℕ) (hx : x ≤ 19) (hy : y ≤ 19) :
    entry x y = -∑ a ∈ range 20, ∑ b ∈ range 20,
      (if a ≤ x then dd (x - a) else 0) * Λ a b * (if y ≤ b then ee (b - y) else 0) := by
  set f : ℕ → ℕ → HField := fun a b =>
    (if a ≤ x then dd (x - a) else 0) * Λ a b * (if y ≤ b then ee (b - y) else 0) with hf
  unfold entry
  rw [ent_of_lt _ (by omega) (by omega), cM_eq F_conn F_span, Matrix.neg_apply,
    submatrix_apply, id_eq,
    show (⟨19 - y, by omega⟩ : Fin (19 + 1)).rev = ⟨y, by omega⟩ from
      Fin.ext (by simp only [Fin.val_rev]; omega)]
  congr 1
  rw [mul_apply, ← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range 20, f a b) 20]
  simp only [mul_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun b => f a.val b) 20]
  refine sum_congr rfl fun b _ => ?_
  have a32 := a.isLt
  have b32 := b.isLt
  simp only [hf, toep, of_apply, dd, ee]
  rw [Λ_eq a32 b32]
  exact congr_arg₂ (· * ·) (congr_arg₂ (· * ·)
    (if_congr (by rw [Fin.le_def]) rfl rfl) rfl) (if_congr (by rw [Fin.le_def]) rfl rfl)

/-- The individual entries are translation invariant by the period. -/
private lemma entry_shift {x y : ℕ} (hx : x ≤ 13) (hy : y ≤ 13) :
    entry (x + 6) (y + 6) = entry x y := by
  rw [entry_eq _ _ (by omega) (by omega), entry_eq _ _ (by omega) (by omega)]
  congr 1
  set f : ℕ → ℕ → HField := fun a b =>
    (if a ≤ x then dd (x - a) else 0) * Λ a b * (if y ≤ b then ee (b - y) else 0) with hf
  set g : ℕ → ℕ → HField := fun a b =>
    (if a ≤ x + 6 then dd (x + 6 - a) else 0) * Λ a b
      * (if y + 6 ≤ b then ee (b - (y + 6)) else 0) with hg
  change ∑ a ∈ range 20, ∑ b ∈ range 20, g a b = ∑ a ∈ range 20, ∑ b ∈ range 20, f a b
  have zf : ∀ a b, 14 ≤ a ∨ 14 ≤ b → f a b = 0 := by
    intro a b h
    simp only [hf]
    by_cases ha : a ≤ x
    swap
    · rw [ite_eq_right ha, zero_mul, zero_mul]
    have hb : 14 ≤ b := by omega
    rw [Λ_cut (k := 13) (by omega) (by omega) (by omega) (by omega), mul_zero, zero_mul]
  have zg : ∀ a b, a < 6 ∨ b < 6 → g a b = 0 := by
    intro a b h
    simp only [hg]
    by_cases hb : y + 6 ≤ b
    swap
    · rw [ite_eq_right hb, mul_zero]
    have ha : a < 6 := by omega
    rw [Λ_cut (k := 5) (by omega) (by omega) (by omega) (by omega), mul_zero, zero_mul]
  have fg : ∀ a b, a ≤ 13 → b ≤ 13 → g (a + 6) (b + 6) = f a b := by
    intro a b ha hb
    simp only [hf, hg]
    rw [Λ_period ha hb]
    exact congr_arg₂ (· * ·) (congr_arg₂ (· * ·)
      (if_congr (by omega) (by congr 1; omega) rfl) rfl)
      (if_congr (by omega) (by congr 1; omega) rfl)
  have low : ∀ u : ℕ → HField, (∀ a, 14 ≤ a → u a = 0) →
      ∑ a ∈ range 20, u a = ∑ a ∈ range 14, u a := fun u hu =>
    (sum_subset (range_mono (by omega)) fun a _ ha =>
      hu a (not_lt.1 fun c => ha (mem_range.2 c))).symm
  have high : ∀ u : ℕ → HField, (∀ a < 6, u a = 0) →
      ∑ a ∈ range 20, u a = ∑ a ∈ range 14, u (a + 6) := fun u hu => by
    rw [show (20 : ℕ) = 6 + 14 from rfl, sum_range_add,
      sum_eq_zero fun a ha => hu a (mem_range.1 ha), zero_add]
    exact sum_congr rfl fun a _ => by rw [Nat.add_comm]
  rw [high _ fun a ha => sum_eq_zero fun b _ => zg a b (Or.inl ha),
    low _ fun a ha => sum_eq_zero fun b _ => zf a b (Or.inl ha)]
  refine sum_congr rfl fun a ha => ?_
  rw [high _ fun b hb => zg _ b (Or.inr hb), low _ fun b hb => zf _ b (Or.inr hb)]
  refine sum_congr rfl fun b hb => ?_
  have := mem_range.1 ha
  have := mem_range.1 hb
  exact fg a b (by omega) (by omega)

private lemma entry_shifts (q : ℕ) : ∀ x y : ℕ, x + 6 * q ≤ 19 → y + 6 * q ≤ 19 →
    entry (x + 6 * q) (y + 6 * q) = entry x y := by
  induction q with
  | zero => intro x y _ _; rfl
  | succ q ih =>
    intro x y hx hy
    rw [show x + 6 * (q + 1) = x + 6 * q + 6 by ring, show y + 6 * (q + 1) = y + 6 * q + 6 by ring,
      entry_shift (by omega) (by omega)]
    exact ih x y (by omega) (by omega)

/-- Entries at congruent starts and equal reach agree. -/
private lemma entry_congr {x y x' y' : ℕ} (hx : x ≤ 19) (hy : y ≤ 19) (hx' : x' ≤ 19)
    (hy' : y' ≤ 19) (m : x % 6 = x' % 6) (r : (y : ℤ) - x = y' - x') :
    entry x y = entry x' y' := by
  rcases le_total x x' with c | c
  · obtain ⟨q, hq⟩ : ∃ q, x' = x + 6 * q := ⟨(x' - x) / 6, by omega⟩
    have hq' : y' = y + 6 * q := by omega
    subst hq hq'
    exact (entry_shifts q x y hx' hy').symm
  · obtain ⟨q, hq⟩ : ∃ q, x = x' + 6 * q := ⟨(x - x') / 6, by omega⟩
    have hq' : y = y' + 6 * q := by omega
    subst hq hq'
    exact entry_shifts q x' y' hx hy

private lemma entry_cut {x y : ℕ} (hy : y ≤ 19) (h : ∃ k, x ≤ k ∧ k < y ∧ k % 6 ≠ 2 ∧ k % 6 ≠ 3) :
    entry x y = 0 := by
  obtain ⟨k, h1, h2, h3⟩ := h
  exact cM_eq_zero_of_cut F_conn F_span (F_cut (by omega) h3) h1 h2 hy

/-! ## The lists -/

/-- The entry of reach `2 - u` starting at the residue `t`. -/
private noncomputable def K (u : ℕ) (t : ZMod 6) : HField :=
  entry (t.val + 6) (t.val + 8 - u)

private noncomputable def Q (u : ℕ) (s : ZMod 6) : HField := K u (-1 - s) - K u (s + u)

private lemma K_entry {u x y : ℕ} (hu : u < 6) (hx : x ≤ 19) (hy : y ≤ 19)
    (r : (y : ℤ) - x = 2 - u) {t : ZMod 6} (m : (x : ZMod 6) = t) : entry x y = K u t := by
  have tv := t.val_lt
  refine entry_congr hx hy (by omega) (by omega) ?_ (by omega)
  have : t.val = x % 6 := by rw [← m, ZMod.val_natCast]
  omega

private noncomputable def κ : HField := entry 2 4

private lemma κ_ne : κ ≠ 0 := by
  have h2 : heightB F 2 = 2 ∧ heightB F 3 = 2 := by
    have e : ∀ k < 19, heightB F k = wordHeight XX YY k := by
      intro k hk
      unfold heightB wordHeight
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [(F_word i (by omega)).1, (F_word i (by omega)).2]
    rw [e 2 (by omega), e 3 (by omega), heights 2 (by omega), heights 3 (by omega)]
    decide
  have pos : IsPositiveItem (wordX F) (wordY F) 2 4 := by
    refine ⟨by omega, by omega, (F_cut (k := 1) (by omega) (by omega)).2,
      (F_cut (k := 4) (by omega) (by omega)).2, fun k h1 h3 => ?_⟩
    change 1 < heightB F k
    interval_cases k
    · rw [h2.1]
      omega
    · rw [h2.2]
      omega
  obtain ⟨D, hD⟩ := exists_itemOf F_conn pos (by rw [F_span]; omega)
  exact hD.extreme_ne_zero F_conn F_span

private lemma K_zero (t : ZMod 6) : K 0 t = if t = 2 then κ else 0 := by
  have tv := t.val_lt
  have two : (2 : ZMod 6).val = 2 := rfl
  split_ifs with h
  · subst h
    unfold K κ
    rw [two]
    exact entry_congr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine entry_cut (by omega) ?_
  have : t.val ≠ 2 := fun c => h (ZMod.val_injective 6 (c.trans two.symm))
  by_cases c3 : t.val = 3
  · exact ⟨t.val + 7, by omega, by omega, by omega⟩
  by_cases c4 : t.val % 6 = 2 ∨ t.val % 6 = 3
  · omega
  exact ⟨t.val + 6, by omega, by omega, by omega⟩

private lemma Q_zero (s : ZMod 6) :
    Q 0 s = (if s = 3 then κ else 0) - if s = 2 then κ else 0 := by
  have k : (-1 - s = 2) ↔ s = 3 := by
    revert s
    decide
  unfold Q
  rw [K_zero, K_zero, Nat.cast_zero, add_zero]
  simp only [k]

private lemma lists : SlabLists 6 6 1 2 Q where
  b_pos := by omega
  d_dvd := dvd_rfl
  e_lt := by omega
  lead_skew s := by
    have h : ∀ s : ZMod 6, -1 - ((((1 : ℕ) : ℤ) - (2 : ℕ) : ℤ) - s : ZMod 6) = s
        ∧ (((((1 : ℕ) : ℤ) - (2 : ℕ) : ℤ) : ZMod 6) - s) = -1 - s := by decide
    unfold Q
    rw [(h s).1, (h s).2, Nat.cast_zero, add_zero, add_zero, neg_sub]
  skew u s _ _ _ := by
    have c : (((((1 : ℕ) : ℤ) - (2 : ℕ) : ℤ)) : ZMod 6) = -1 := by decide
    unfold Q
    rw [c, show (-1 : ZMod 6) - (-1 - u - s) = s + u by ring,
      show (-1 : ZMod 6) - u - s + u = -1 - s by ring, neg_sub]
  lead_period s := by
    rw [show ((6 : ℕ) : ZMod 6) = 0 from ZMod.natCast_self 6, add_zero]
  lead_least l h := by
    have := h 2
    rw [Q_zero, Q_zero] at this
    have n3 : (2 : ZMod 6) ≠ 3 := by decide
    rw [ite_eq_right n3, ite_eq_left rfl, zero_sub] at this
    have z : (l : ZMod 6) = 0 := by
      by_contra c
      have a2 : (2 : ZMod 6) + l ≠ 2 := fun x => c (by linear_combination x)
      rw [ite_eq_right a2, sub_zero] at this
      split_ifs at this
      · have two : (2 : HField) * κ = 0 := by linear_combination this
        exact κ_ne ((mul_eq_zero.1 two).resolve_left two_ne_zero)
      · exact κ_ne (neg_eq_zero.1 this.symm)
    exact (ZMod.natCast_eq_zero_iff _ _).1 z
  blank_low i h1 h2 := by
    rw [Q_zero]
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    all_goals rw [ite_eq_right (by decide), ite_eq_right (by decide), sub_self]
  blank_high i h1 h2 := by
    rw [Q_zero]
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    all_goals rw [ite_eq_right (by decide), ite_eq_right (by decide), sub_self]

/-! ## The comparison with the half turn -/

private theorem pair : Coequal F (rotate F) 19 :=
  ⟨F_conn, isConnectedSkew_rotate F_conn, (cellSchur_rotate F).symm, F_span⟩

private lemma rot_span : span (rotate F) = 19 := by rw [span_rotate, F_span]

private lemma ent_X (i j : ℕ) : SkewExistenceAyb.ent pair.xM i j
    = SkewExistenceAyb.ent (cM F_conn F_span) j i
      - SkewExistenceAyb.ent (cM F_conn F_span) i j := by
  have e : pair.xM = (cM F_conn F_span)ᵀ - cM F_conn F_span := by
    simp only [Coequal.xM]
    rw [cM_rotate F_conn F_span rot_span]
  rw [e]
  unfold SkewExistenceAyb.ent
  by_cases h : i < 19 + 1 ∧ j < 19 + 1
  · rw [dite_eq_left h, dite_eq_left h.symm, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, dite_eq_right fun c => h c.symm, dite_eq_right h, sub_zero]

private lemma X_eq {i j : ℕ} (hi : i ≤ 19) (hj : j ≤ 19) :
    SkewExistenceAyb.ent pair.xM i j = entry j (19 - i) - entry i (19 - j) := by
  rw [ent_X]
  unfold entry
  rw [show 19 - (19 - i) = i by omega, show 19 - (19 - j) = j by omega]

private lemma reach31 (i j : ℕ) (h : i + j + 2 < 19) : SkewExistenceAyb.ent pair.xM i j = 0 := by
  have cut : ∀ x y : ℕ, x + 2 < y → ∃ k, x ≤ k ∧ k < y ∧ k % 6 ≠ 2 ∧ k % 6 ≠ 3 := by
    intro x y c
    by_cases c0 : x % 6 = 2
    · exact ⟨x + 2, by omega, by omega, by omega⟩
    by_cases c1 : x % 6 = 3
    · exact ⟨x + 1, by omega, by omega, by omega⟩
    exact ⟨x, le_rfl, by omega, c0, c1⟩
  rw [X_eq (by omega) (by omega), entry_cut (by omega) (cut j (19 - i) (by omega)),
    entry_cut (by omega) (cut i (19 - j) (by omega)), sub_zero]

private lemma reads : ReadsOff (pair.board 2 reach31) 6
    ((((1 : ℕ) : ℤ) - (2 : ℕ) : ℤ) : ZMod 6) Q := by
  intro u hu i il f1 f2 _
  replace il : i ≤ 19 := il
  replace f1 : u ≤ i + 2 := f1
  replace f2 : i + 2 ≤ 19 + u := f2
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j + 2 + i = 19 + u := ⟨19 + u - 2 - i, by omega⟩
  have e1 : (pair.board 2 reach31).arm u i = SkewExistenceAyb.ent pair.xM i j := by
    change armF (SkewExistenceAyb.ent pair.xM) 19 2 u i = _
    rw [armF, ite_eq_left (by omega), show 19 + u - 2 - i = j by omega]
  rw [e1, X_eq il (by omega)]
  unfold Q
  have cj := congrArg (Nat.cast : ℕ → ZMod 6) hj
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, show ((19 : ℕ) : ZMod 6) = 1 from rfl] at cj
  congr 1
  · refine K_entry hu (by omega) (by omega) (by omega) ?_
    rw [Nat.cast_ofNat] at cj
    linear_combination cj
  · exact K_entry hu il (by omega) (by omega) (by ring)

/-! ## The witness -/

private lemma head_cuts : HeadCuts F 19 6 1 :=
  ⟨⟨3, rfl⟩, fun i h1 h2 => F_cut (by omega) (by omega),
    fun i h => F_cut (by omega) (by omega)⟩

private lemma slab_eq {j j' : ℕ} (hj : j < 3) (hj' : j' < 3)
    (w : Window pair.left pair.span_left (j * 6 + 1) (6 - 1 - 1))
    (w' : Window pair.left pair.span_left (j' * 6 + 1) (6 - 1 - 1)) : wK w = wK w' := by
  refine wK_eq_of_masks w w' ?_ ?_
  · unfold wS
    refine filter_congr fun i _ => ?_
    have := i.isLt
    rw [pos_val, pos_val, F_Y, F_Y]
    omega
  · unfold wP
    refine filter_congr fun i _ => ?_
    have := i.isLt
    rw [pos_val, pos_val, F_X, F_X]
    omega

private lemma bounds : HeadBounds F F 19 6 1 := by
  intro g g1 _ t tc
  constructor
  · intro c
    rcases (F_Y _).1 c with c | c <;> omega
  · intro c _
    rcases (F_X _).1 c with c | c <;> omega

private lemma rot_bounds : HeadBounds (rotate F) (rotate F) 19 6 1 := by
  intro g g1 gl t tc
  constructor
  · intro c
    have c' := (mem_boundaryY_rotate F_conn).1 c
    rw [F_span] at c'
    rcases (F_X _).1 c'.2 with h | h <;> omega
  · intro c _
    have c' := (mem_boundaryX_rotate F_conn).1 c
    rw [F_span] at c'
    rcases (F_Y _).1 c'.2 with h | h <;> omega

/-- **The hypotheses of `Three.short_slab_of_assumptions` are jointly satisfiable with `c < e`**:
`b = d = 6`, `c = 1`, `e = 2`, with a nonzero leading list.  The theorem is applied to the pair
of the word and its half turn, compared with itself, so no corner varies. -/
theorem short_slab_witness_low :
    ∃ (G H : Diagram) (h : Coequal G H 19)
      (w : Window h.left h.span_left (0 * 6 + 1) (6 - 1 - 1))
      (w' : Window h.left h.span_left (2 * 6 + 1) (6 - 1 - 1)) (Q : ℕ → ZMod 6 → HField),
      SlabLists 6 6 1 2 Q ∧ Q 0 2 ≠ 0 ∧ wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w' := by
  have w : Window pair.left pair.span_left (0 * 6 + 1) (6 - 1 - 1) :=
    slabWindow head_cuts pair.left pair.span_left (by omega) 0 (by omega)
  have w' : Window pair.left pair.span_left (2 * 6 + 1) (6 - 1 - 1) :=
    slabWindow head_cuts pair.left pair.span_left (by omega) 2 (by omega)
  have ne : Q 0 2 ≠ 0 := by
    have n3 : (2 : ZMod 6) ≠ 3 := by decide
    rw [Q_zero, ite_eq_right n3, ite_eq_left rfl, zero_sub]
    exact neg_ne_zero.2 κ_ne
  refine ⟨F, rotate F, pair, w, w', Q, lists, ne, ?_⟩
  refine short_slab_of_assumptions (e := 2) (b := 6) (c := 1) (d := 6) (m := 3) (m' := 3)
    (h := pair) (h' := pair) (hreach := reach31) (hreach' := reach31) lists (by omega) (by omega)
    (by omega) rfl rfl le_rfl le_rfl head_cuts head_cuts ⟨fun _ _ => rfl, fun _ _ => rfl⟩ reads
    reads (fun j j' hj hj' v v' i k _ c => ?_) SlabStep.base (fun u hu v uv vc => ?_)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) bounds bounds rot_bounds rot_bounds
    (fun j hj v => ⟨1, le_rfl, le_rfl, fun v₁ => slab_eq hj (by omega) v v₁⟩)
    (fun j hj v => ⟨1, le_rfl, le_rfl, fun v₁ => slab_eq hj (by omega) v v₁⟩)
    (by omega) (by omega) w w'
  · rw [Matrix.sub_apply, slab_eq hj hj' v v', sub_self] at c
    exact absurd rfl c
  · obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 1 := by omega
    rw [Q_zero, ite_eq_right (by decide), ite_eq_right (by decide), sub_self]

end SkewExistenceAyb.Slab.Three
