/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Three.Paper

/-!
# A witness for `lem:short-slab` with `e - c = 2`, comparing two different words

The word of span `8 m + 1` whose items are the intervals `[8 j + 2, 8 j + 5]`, compared with its
half turn: `b = d = 8`, `c = 1`, `e = 3`.  The hypotheses of `Three.short_slab` hold for the words
of three and of five slabs, which have different spans.  The leading list is nonzero, of least
period `8`, and the zeros at missing positions are used at the grade `1`.
-/

namespace SkewExistenceAyb.Slab.Three.TwoWords

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Offsets SkewExistenceAyb.Slab
  SkewGluing SkewRestorationClock SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

/-! ## The words -/

private def XX (m k : ℕ) : ℤ := if k = 8 * m + 1 ∨ (k % 8 = 5 ∧ k < 8 * m + 1) then 1 else 0

private def YY (m k : ℕ) : ℤ := if k = 0 ∨ (k % 8 = 2 ∧ k < 8 * m + 1) then 1 else 0

private lemma heights (m k : ℕ) (hk : k < 8 * m + 1) :
    wordHeight (XX m) (YY m) k
      = if k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 4 then 2 else 1 := by
  induction k with
  | zero =>
    rw [wordHeight_zero]
    have h1 : ¬(0 = 8 * m + 1 ∨ (0 % 8 = 5 ∧ 0 < 8 * m + 1)) := by omega
    unfold XX YY
    rw [ite_eq_right h1, ite_eq_left (Or.inl rfl), ite_eq_right (by omega)]
    rfl
  | succ k ih =>
    rw [wordHeight_succ, ih (by omega)]
    have r : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 4 ∨ k % 8 = 5
        ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
    have n : (k + 1) % 8 = (k % 8 + 1) % 8 := by omega
    have h32 : k ≠ 8 * m := by omega
    unfold XX YY
    rcases r with r | r | r | r | r | r | r | r <;> simp [r, n, h32, hk]

private lemma closed (m : ℕ) (m0 : 0 < m) : ClosedWord (8 * m + 1) (XX m) (YY m) := by
  have last : wordHeight (XX m) (YY m) (8 * m + 1) = 0 := by
    rw [wordHeight_succ, heights m (8 * m) (by omega), ite_eq_right (by omega)]
    unfold XX YY
    rw [ite_eq_left (Or.inl rfl), ite_eq_right (by omega)]
    rfl
  refine ⟨by omega, ?_, ?_, fun k _ _ => ?_, fun k hk => ?_, last⟩
  · unfold XX YY
    rw [ite_eq_left (Or.inl rfl), ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩
  · unfold XX YY
    rw [ite_eq_left (Or.inl rfl), ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩
  · unfold XX YY
    constructor <;> split_ifs <;> simp
  · rw [heights m k hk]
    split_ifs <;> omega

section Word

variable (m : ℕ) [hm : Fact (3 ≤ m)]

private theorem word : ∃ B : Diagram, IsConnectedSkew B ∧ span B = 8 * m + 1 ∧
    ∀ k, k ≤ 8 * m + 1 → wordX B k = XX m k ∧ wordY B k = YY m k := by
  have := hm.out
  obtain ⟨B, h1, h2, h3, -⟩ := exists_connectedSkew_of_closedWord (closed m (by omega))
  exact ⟨B, h1, h2, h3⟩

private noncomputable def F : Diagram := (word m).choose

private lemma F_conn : IsConnectedSkew (F m) := (word m).choose_spec.1

private lemma F_span : span (F m) = 8 * m + 1 := (word m).choose_spec.2.1

private lemma F_word (k : ℕ) (hk : k ≤ 8 * m + 1) :
    wordX (F m) k = XX m k ∧ wordY (F m) k = YY m k :=
  (word m).choose_spec.2.2 k hk

private lemma F_Y (k : ℕ) : k ∈ boundaryY (F m) ↔ k = 0 ∨ (k % 8 = 2 ∧ k < 8 * m + 1) := by
  unfold boundaryY
  rw [mem_filter, mem_range, F_span]
  by_cases hk : k ≤ 8 * m + 1
  · rw [(F_word m k hk).2]
    unfold YY
    split_ifs with c
    · exact ⟨fun _ => c, fun _ => ⟨by omega, rfl⟩⟩
    · exact ⟨fun h => absurd h.2 zero_ne_one, fun h => absurd h c⟩
  · exact ⟨fun h => by omega, fun h => by omega⟩

private lemma F_X (k : ℕ) :
    k ∈ boundaryX (F m) ↔ k = 8 * m + 1 ∨ (k % 8 = 5 ∧ k < 8 * m + 1) := by
  unfold boundaryX
  rw [mem_filter, mem_range, F_span]
  by_cases hk : k ≤ 8 * m + 1
  · rw [(F_word m k hk).1]
    unfold XX
    split_ifs with c
    · exact ⟨fun _ => c, fun _ => ⟨by omega, rfl⟩⟩
    · exact ⟨fun h => absurd h.2 zero_ne_one, fun h => absurd h c⟩
  · exact ⟨fun h => by omega, fun h => by omega⟩

private lemma F_height (k : ℕ) (hk : k < 8 * m + 1) :
    heightB (F m) k = if k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 4 then 2 else 1 := by
  rw [← heights m k hk]
  unfold heightB wordHeight
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [(F_word m i (by omega)).1, (F_word m i (by omega)).2]

private lemma F_cut {k : ℕ} (hk : k < 8 * m + 1) (r : k % 8 ≠ 2 ∧ k % 8 ≠ 3 ∧ k % 8 ≠ 4) :
    IsCut (F m) k := by
  refine ⟨by rw [F_span]; exact hk, ?_⟩
  rw [F_height m k hk, ite_eq_right (by omega)]

/-! ## The entries -/

private noncomputable def Λ (a b : ℕ) : HField :=
  SkewExistenceAyb.ent (lM (F_conn m) (F_span m)) a b

private noncomputable def dd (k : ℕ) : HField := coeff k (uS (F_conn m))⁻¹

private noncomputable def ee (k : ℕ) : HField :=
  coeff k (uS (isConnectedSkew_rotate (F_conn m)))⁻¹

private noncomputable def entry (x y : ℕ) : HField :=
  SkewExistenceAyb.ent (cM (F_conn m) (F_span m)) x (8 * m + 1 - y)

private lemma Λ_eq {a b : ℕ} (ha : a < 8 * m + 2) (hb : b < 8 * m + 2) :
    Λ m a b = lM (F_conn m) (F_span m) ⟨a, ha⟩ ⟨b, hb⟩ := ent_of_lt _ ha hb

private lemma Λ_cut {a b k : ℕ} (hk : k < 8 * m + 1)
    (r : k % 8 ≠ 2 ∧ k % 8 ≠ 3 ∧ k % 8 ≠ 4) (ha : a ≤ k) (hb : k < b) : Λ m a b = 0 := by
  by_cases h : a < 8 * m + 2 ∧ b < 8 * m + 2
  · rw [Λ_eq m h.1 h.2]
    exact lM_eq_zero_of_cut _ _ (F_cut m hk r) ha hb
  · exact dite_eq_right h

private lemma Λ_row {a b : ℕ} (h : ¬(a % 8 = 2 ∧ a < 8 * m + 1)) : Λ m a b = 0 := by
  by_cases hab : a < 8 * m + 2 ∧ b < 8 * m + 2
  swap
  · exact dite_eq_right hab
  rw [Λ_eq m hab.1 hab.2]
  refine (isProperInv_lM (F_conn m) (F_span m)).row_eq_zero (fun c => ?_) _
  rcases (F_Y m a).1 c.1 with h0 | h0
  · exact c.2 h0
  · exact h h0

private lemma Λ_col {a b : ℕ} (h : ¬(b % 8 = 5 ∧ b < 8 * m + 1)) : Λ m a b = 0 := by
  by_cases hab : a < 8 * m + 2 ∧ b < 8 * m + 2
  swap
  · exact dite_eq_right hab
  rw [Λ_eq m hab.1 hab.2]
  refine (isProperInv_lM (F_conn m) (F_span m)).col_eq_zero (fun c => ?_) _
  have c2 : b ≠ 8 * m + 1 := c.2
  rcases (F_X m b).1 c.1 with h0 | h0
  · exact c2 h0
  · exact h h0

/-- The proper inverse commutes with the translation by the period. -/
private lemma Λ_period {a b : ℕ} (ha : a ≤ 8 * m - 7) (hb : b ≤ 8 * m - 7) :
    Λ m (a + 8) (b + 8) = Λ m a b := by
  have := hm.out
  rcases Nat.eq_zero_or_pos a with rfl | a0
  · rw [Λ_row m (a := 0) (by omega), Λ_row m (a := 0 + 8) (by omega)]
  rcases Nat.eq_zero_or_pos b with rfl | b0
  · rw [Λ_col m (b := 0) (by omega), Λ_col m (b := 0 + 8) (by omega)]
  have w : Window (F_conn m) (F_span m) 0 (8 * m - 7) :=
    ⟨by omega, sep_zero _ _, sep_of_isCut _ _ (F_cut m (by omega) (by omega))⟩
  have w' : Window (F_conn m) (F_span m) 8 (8 * m - 7) :=
    ⟨by omega, sep_of_isCut _ _ (F_cut m (by omega) (by omega)), by
      rw [show 8 + (8 * m - 7) = 8 * m + 1 by omega]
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
  change lM (F_conn m) (F_span m) (pos w' _) (pos w' _)
    = lM (F_conn m) (F_span m) (pos w _) (pos w _) at e
  rw [Λ_eq m (by omega) (by omega), Λ_eq m (by omega) (by omega)]
  convert e using 2 <;> exact Fin.ext (by simp only [pos_val]; omega)

private lemma entry_eq (x y : ℕ) (hx : x ≤ 8 * m + 1) (hy : y ≤ 8 * m + 1) :
    entry m x y = -∑ a ∈ range (8 * m + 2), ∑ b ∈ range (8 * m + 2),
      (if a ≤ x then dd m (x - a) else 0) * Λ m a b
        * (if y ≤ b then ee m (b - y) else 0) := by
  set f : ℕ → ℕ → HField := fun a b =>
    (if a ≤ x then dd m (x - a) else 0) * Λ m a b * (if y ≤ b then ee m (b - y) else 0) with hf
  unfold entry
  rw [ent_of_lt _ (by omega) (by omega), cM_eq (F_conn m) (F_span m), Matrix.neg_apply,
    submatrix_apply, id_eq,
    show (⟨8 * m + 1 - y, by omega⟩ : Fin (8 * m + 1 + 1)).rev = ⟨y, by omega⟩ from
      Fin.ext (by simp only [Fin.val_rev]; omega)]
  congr 1
  rw [mul_apply, ← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range (8 * m + 2), f a b)
    (8 * m + 2)]
  simp only [mul_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun b => f a.val b) (8 * m + 2)]
  refine sum_congr rfl fun b _ => ?_
  have a32 := a.isLt
  have b32 := b.isLt
  simp only [hf, toep, of_apply, dd, ee]
  rw [Λ_eq m a32 b32]
  exact congr_arg₂ (· * ·) (congr_arg₂ (· * ·)
    (if_congr (by rw [Fin.le_def]) rfl rfl) rfl) (if_congr (by rw [Fin.le_def]) rfl rfl)

/-- The individual entries are translation invariant by the period. -/
private lemma entry_shift {x y : ℕ} (hx : x + 8 ≤ 8 * m + 1) (hy : y + 8 ≤ 8 * m + 1) :
    entry m (x + 8) (y + 8) = entry m x y := by
  have := hm.out
  rw [entry_eq m _ _ (by omega) (by omega), entry_eq m _ _ (by omega) (by omega)]
  congr 1
  set f : ℕ → ℕ → HField := fun a b =>
    (if a ≤ x then dd m (x - a) else 0) * Λ m a b * (if y ≤ b then ee m (b - y) else 0) with hf
  set g : ℕ → ℕ → HField := fun a b =>
    (if a ≤ x + 8 then dd m (x + 8 - a) else 0) * Λ m a b
      * (if y + 8 ≤ b then ee m (b - (y + 8)) else 0) with hg
  change ∑ a ∈ range (8 * m + 2), ∑ b ∈ range (8 * m + 2), g a b
    = ∑ a ∈ range (8 * m + 2), ∑ b ∈ range (8 * m + 2), f a b
  have zf : ∀ a b, 8 * m - 6 ≤ a ∨ 8 * m - 6 ≤ b → f a b = 0 := by
    intro a b h
    simp only [hf]
    by_cases ha : a ≤ x
    swap
    · rw [ite_eq_right ha, zero_mul, zero_mul]
    have hb : 8 * m - 6 ≤ b := by omega
    rw [Λ_cut m (k := 8 * m - 7) (by omega) (by omega) (by omega) (by omega), mul_zero,
      zero_mul]
  have zg : ∀ a b, a < 8 ∨ b < 8 → g a b = 0 := by
    intro a b h
    simp only [hg]
    by_cases hb : y + 8 ≤ b
    swap
    · rw [ite_eq_right hb, mul_zero]
    have ha : a < 8 := by omega
    rw [Λ_cut m (k := 7) (by omega) (by omega) (by omega) (by omega), mul_zero, zero_mul]
  have fg : ∀ a b, a ≤ 8 * m - 7 → b ≤ 8 * m - 7 → g (a + 8) (b + 8) = f a b := by
    intro a b ha hb
    simp only [hf, hg]
    rw [Λ_period m ha hb]
    exact congr_arg₂ (· * ·) (congr_arg₂ (· * ·)
      (if_congr (by omega) (by congr 1; omega) rfl) rfl)
      (if_congr (by omega) (by congr 1; omega) rfl)
  have low : ∀ u : ℕ → HField, (∀ a, 8 * m - 6 ≤ a → u a = 0) →
      ∑ a ∈ range (8 * m + 2), u a = ∑ a ∈ range (8 * m - 6), u a := fun u hu =>
    (sum_subset (range_mono (by omega)) fun a _ ha =>
      hu a (not_lt.1 fun c => ha (mem_range.2 c))).symm
  have high : ∀ u : ℕ → HField, (∀ a < 8, u a = 0) →
      ∑ a ∈ range (8 * m + 2), u a = ∑ a ∈ range (8 * m - 6), u (a + 8) := fun u hu => by
    rw [show 8 * m + 2 = 8 + (8 * m - 6) by omega, sum_range_add,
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

private lemma entry_shifts (q : ℕ) : ∀ x y : ℕ, x + 8 * q ≤ 8 * m + 1 → y + 8 * q ≤ 8 * m + 1 →
    entry m (x + 8 * q) (y + 8 * q) = entry m x y := by
  induction q with
  | zero => intro x y _ _; rfl
  | succ q ih =>
    intro x y hx hy
    rw [show x + 8 * (q + 1) = x + 8 * q + 8 by ring, show y + 8 * (q + 1) = y + 8 * q + 8 by ring,
      entry_shift m (by omega) (by omega)]
    exact ih x y (by omega) (by omega)

/-- Entries at congruent starts and equal reach agree. -/
private lemma entry_congr {x y x' y' : ℕ} (hx : x ≤ 8 * m + 1) (hy : y ≤ 8 * m + 1)
    (hx' : x' ≤ 8 * m + 1) (hy' : y' ≤ 8 * m + 1) (md : x % 8 = x' % 8)
    (r : (y : ℤ) - x = y' - x') : entry m x y = entry m x' y' := by
  rcases le_total x x' with c | c
  · obtain ⟨q, hq⟩ : ∃ q, x' = x + 8 * q := ⟨(x' - x) / 8, by omega⟩
    have hq' : y' = y + 8 * q := by omega
    subst hq hq'
    exact (entry_shifts m q x y hx' hy').symm
  · obtain ⟨q, hq⟩ : ∃ q, x = x' + 8 * q := ⟨(x - x') / 8, by omega⟩
    have hq' : y = y' + 8 * q := by omega
    subst hq hq'
    exact entry_shifts m q x' y' hx hy

private lemma entry_cut {x y : ℕ} (hy : y ≤ 8 * m + 1)
    (h : ∃ k, x ≤ k ∧ k < y ∧ k % 8 ≠ 2 ∧ k % 8 ≠ 3 ∧ k % 8 ≠ 4) : entry m x y = 0 := by
  obtain ⟨k, h1, h2, h3⟩ := h
  exact cM_eq_zero_of_cut (F_conn m) (F_span m) (F_cut m (by omega) h3) h1 h2 hy

/-! ## The lists -/

/-- The entry of reach `3 - u` starting at the residue `t`. -/
private noncomputable def K (u : ℕ) (t : ZMod 8) : HField :=
  entry m (t.val + 8) (t.val + 11 - u)

private noncomputable def Q (u : ℕ) (s : ZMod 8) : HField := K m u (-2 - s) - K m u (s + u)

private lemma K_entry {u x y : ℕ} (hu : u < 8) (hx : x ≤ 8 * m + 1) (hy : y ≤ 8 * m + 1)
    (r : (y : ℤ) - x = 3 - u) {t : ZMod 8} (md : (x : ZMod 8) = t) : entry m x y = K m u t := by
  have := hm.out
  have tv := t.val_lt
  refine entry_congr m hx hy (by omega) (by omega) ?_ (by omega)
  have : t.val = x % 8 := by rw [← md, ZMod.val_natCast]
  omega

private noncomputable def κ : HField := entry m 2 5

private lemma κ_ne : κ m ≠ 0 := by
  have := hm.out
  have pos : IsPositiveItem (wordX (F m)) (wordY (F m)) 2 5 := by
    refine ⟨by omega, by omega, (F_cut m (k := 1) (by omega) (by omega)).2,
      (F_cut m (k := 5) (by omega) (by omega)).2, fun k h1 h3 => ?_⟩
    change 1 < heightB (F m) k
    rw [F_height m k (by omega), ite_eq_left (by omega)]
    omega
  obtain ⟨D, hD⟩ := exists_itemOf (F_conn m) pos (by rw [F_span]; omega)
  exact hD.extreme_ne_zero (F_conn m) (F_span m)

private lemma K_zero (t : ZMod 8) : K m 0 t = if t = 2 then κ m else 0 := by
  have := hm.out
  have tv := t.val_lt
  have two : (2 : ZMod 8).val = 2 := rfl
  split_ifs with h
  · subst h
    unfold K κ
    rw [two]
    exact entry_congr m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine entry_cut m (by omega) ?_
  have : t.val ≠ 2 := fun c => h (ZMod.val_injective 8 (c.trans two.symm))
  by_cases c3 : t.val = 3 ∨ t.val = 4
  · exact ⟨13, by omega, by omega, by omega⟩
  exact ⟨t.val + 8, by omega, by omega, by omega⟩

private lemma Q_zero (s : ZMod 8) :
    Q m 0 s = (if s = 4 then κ m else 0) - if s = 2 then κ m else 0 := by
  have k : (-2 - s = 2) ↔ s = 4 := by
    revert s
    decide
  unfold Q
  rw [K_zero, K_zero, Nat.cast_zero, add_zero]
  simp only [k]

private lemma lists : SlabLists 8 8 1 3 (Q m) where
  b_pos := by omega
  d_dvd := dvd_rfl
  e_lt := by omega
  lead_skew s := by
    have h : ∀ s : ZMod 8, -2 - ((((1 : ℕ) : ℤ) - (3 : ℕ) : ℤ) - s : ZMod 8) = s
        ∧ (((((1 : ℕ) : ℤ) - (3 : ℕ) : ℤ) : ZMod 8) - s) = -2 - s := by decide
    unfold Q
    rw [(h s).1, (h s).2, Nat.cast_zero, add_zero, add_zero, neg_sub]
  skew u s _ _ _ := by
    have c : (((((1 : ℕ) : ℤ) - (3 : ℕ) : ℤ)) : ZMod 8) = -2 := by decide
    unfold Q
    rw [c, show (-2 : ZMod 8) - (-2 - u - s) = s + u by ring,
      show (-2 : ZMod 8) - u - s + u = -2 - s by ring, neg_sub]
  lead_period s := by
    rw [show ((8 : ℕ) : ZMod 8) = 0 from ZMod.natCast_self 8, add_zero]
  lead_least l h := by
    have := h 2
    rw [Q_zero, Q_zero] at this
    have n3 : (2 : ZMod 8) ≠ 4 := by decide
    rw [ite_eq_right n3, ite_eq_left rfl, zero_sub] at this
    have z : (l : ZMod 8) = 0 := by
      by_contra c
      have a2 : (2 : ZMod 8) + l ≠ 2 := fun x => c (by linear_combination x)
      rw [ite_eq_right a2, sub_zero] at this
      split_ifs at this
      · have two : (2 : HField) * κ m = 0 := by linear_combination this
        exact κ_ne m ((mul_eq_zero.1 two).resolve_left two_ne_zero)
      · exact κ_ne m (neg_eq_zero.1 this.symm)
    exact (ZMod.natCast_eq_zero_iff _ _).1 z
  blank_low i h1 h2 := by
    rw [Q_zero]
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals rw [ite_eq_right (by decide), ite_eq_right (by decide), sub_self]
  blank_high i h1 h2 := by
    rw [Q_zero]
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals rw [ite_eq_right (by decide), ite_eq_right (by decide), sub_self]

/-! ## The comparison with the half turn -/

private theorem pair : Coequal (F m) (rotate (F m)) (8 * m + 1) :=
  ⟨F_conn m, isConnectedSkew_rotate (F_conn m), (cellSchur_rotate (F m)).symm, F_span m⟩

private lemma rot_span : span (rotate (F m)) = 8 * m + 1 := by rw [span_rotate, F_span]

private lemma ent_X (i j : ℕ) : SkewExistenceAyb.ent (pair m).xM i j
    = SkewExistenceAyb.ent (cM (F_conn m) (F_span m)) j i
      - SkewExistenceAyb.ent (cM (F_conn m) (F_span m)) i j := by
  have e : (pair m).xM
      = (cM (F_conn m) (F_span m))ᵀ - cM (F_conn m) (F_span m) := by
    simp only [Coequal.xM]
    rw [cM_rotate (F_conn m) (F_span m) (rot_span m)]
  rw [e]
  unfold SkewExistenceAyb.ent
  by_cases h : i < 8 * m + 1 + 1 ∧ j < 8 * m + 1 + 1
  · rw [dite_eq_left h, dite_eq_left h.symm, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, dite_eq_right fun c => h c.symm, dite_eq_right h, sub_zero]

private lemma X_eq {i j : ℕ} (hi : i ≤ 8 * m + 1) (hj : j ≤ 8 * m + 1) :
    SkewExistenceAyb.ent (pair m).xM i j
      = entry m j (8 * m + 1 - i) - entry m i (8 * m + 1 - j) := by
  rw [ent_X]
  unfold entry
  rw [show 8 * m + 1 - (8 * m + 1 - i) = i by omega,
    show 8 * m + 1 - (8 * m + 1 - j) = j by omega]

private lemma reach (i j : ℕ) (h : i + j + 3 < 8 * m + 1) :
    SkewExistenceAyb.ent (pair m).xM i j = 0 := by
  have cut : ∀ x y : ℕ, x + 3 < y →
      ∃ k, x ≤ k ∧ k < y ∧ k % 8 ≠ 2 ∧ k % 8 ≠ 3 ∧ k % 8 ≠ 4 := by
    intro x y c
    by_cases c0 : x % 8 = 2
    · exact ⟨x + 3, by omega, by omega, by omega⟩
    by_cases c1 : x % 8 = 3
    · exact ⟨x + 2, by omega, by omega, by omega⟩
    by_cases c2 : x % 8 = 4
    · exact ⟨x + 1, by omega, by omega, by omega⟩
    exact ⟨x, le_rfl, by omega, c0, c1, c2⟩
  rw [X_eq m (by omega) (by omega), entry_cut m (by omega) (cut j (8 * m + 1 - i) (by omega)),
    entry_cut m (by omega) (cut i (8 * m + 1 - j) (by omega)), sub_zero]

private lemma reads : ReadsOff ((pair m).board 3 (reach m)) 8
    ((((1 : ℕ) : ℤ) - (3 : ℕ) : ℤ) : ZMod 8) (Q m) := by
  intro u hu i il f1 f2 _
  replace il : i ≤ 8 * m + 1 := il
  replace f1 : u ≤ i + 3 := f1
  replace f2 : i + 3 ≤ 8 * m + 1 + u := f2
  have := hm.out
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j + 3 + i = 8 * m + 1 + u := ⟨8 * m + 1 + u - 3 - i, by omega⟩
  have e1 : ((pair m).board 3 (reach m)).arm u i = SkewExistenceAyb.ent (pair m).xM i j := by
    change armF (SkewExistenceAyb.ent (pair m).xM) (8 * m + 1) 3 u i = _
    rw [armF, ite_eq_left (by omega), show 8 * m + 1 + u - 3 - i = j by omega]
  rw [e1, X_eq m il (by omega)]
  unfold Q
  have cj := congrArg (Nat.cast : ℕ → ZMod 8) hj
  have period : (((8 * m + 1 : ℕ)) : ZMod 8) = 1 := by
    rw [Nat.cast_add, Nat.cast_mul, show ((8 : ℕ) : ZMod 8) = 0 from ZMod.natCast_self 8,
      zero_mul, zero_add, Nat.cast_one]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, period] at cj
  congr 1
  · refine K_entry m hu (by omega) (by omega) (by omega) ?_
    rw [Nat.cast_ofNat] at cj
    linear_combination cj
  · exact K_entry m hu il (by omega) (by omega) (by ring)

/-! ## The heads and slabs -/

private lemma head_cuts : HeadCuts (F m) (8 * m + 1) 8 1 :=
  ⟨⟨m, by ring⟩, fun i h1 h2 => F_cut m (by omega) (by omega),
    fun i h => F_cut m (by omega) (by omega)⟩

private lemma rot_height (k : ℕ) (hk : k < 8 * m + 1) (r : k % 8 = 7) :
    IsCut (rotate (F m)) k := by
  have := hm.out
  exact isCut_rotate (F_conn m) (F_span m) (p := 8 * m - k) (by omega)
    (F_cut m (by omega) (by omega))

private lemma bounds (m' : ℕ) [Fact (3 ≤ m')] :
    HeadBounds (F m) (F m') (8 * m' + 1) 8 1 := by
  have := hm.out
  intro g g1 gl t tc
  constructor
  · intro c
    rcases (F_Y m' _).1 c with c | c <;> omega
  · intro c _
    rcases (F_X m _).1 c with c | c <;> omega

private lemma rot_bounds (m' : ℕ) [Fact (3 ≤ m')] :
    HeadBounds (rotate (F m)) (rotate (F m')) (8 * m' + 1) 8 1 := by
  have := hm.out
  intro g g1 gl t tc
  constructor
  · intro c
    have c' := (mem_boundaryY_rotate (F_conn m')).1 c
    rw [F_span] at c'
    rcases (F_X m' _).1 c'.2 with h | h <;> omega
  · intro c _
    have c' := (mem_boundaryX_rotate (F_conn m)).1 c
    rw [F_span] at c'
    rcases (F_Y m _).1 c'.2 with h | h <;> omega

end Word

/-! ## Two words -/

section Two

variable (m m' : ℕ) [hm : Fact (3 ≤ m)] [hm' : Fact (3 ≤ m')]

private lemma units23 : ∀ k ≤ 23, uA (F_conn m) k = uA (F_conn m') k
    ∧ uA (isConnectedSkew_rotate (F_conn m)) k
      = uA (isConnectedSkew_rotate (F_conn m')) k := by
  have := hm.out
  have := hm'.out
  intro k hk
  constructor
  · have H := Induction.uA_eq_of_cut (F_conn m) (F_conn m') (c := 23) (by rw [F_span]; omega)
      (by rw [F_span]; omega) (F_cut m (by omega) (by omega)).2 (fun i hi => by
        rw [(F_word m i (by omega)).1, (F_word m i (by omega)).2,
          (F_word m' i (by omega)).1, (F_word m' i (by omega)).2]
        unfold XX YY
        constructor <;> exact if_congr (by omega) rfl rfl) k hk
    exact H.symm
  · have e : ∀ (n : ℕ) [Fact (3 ≤ n)] (i : ℕ), i ≤ 23 →
        wordX (rotate (F n)) i = (if i % 8 = 7 then 1 else 0)
          ∧ wordY (rotate (F n)) i = if i = 0 ∨ i % 8 = 4 then 1 else 0 := by
      intro n hn i hi
      have := hn.out
      rw [wordX_rotate (F_conn n) (by rw [F_span]; omega),
        wordY_rotate (F_conn n) (by rw [F_span]; omega), F_span,
        (F_word n _ (by omega)).1, (F_word n _ (by omega)).2]
      unfold XX YY
      constructor <;> exact if_congr (by omega) rfl rfl
    have H := Induction.uA_eq_of_cut (isConnectedSkew_rotate (F_conn m))
      (isConnectedSkew_rotate (F_conn m')) (c := 23) (by rw [rot_span]; omega)
      (by rw [rot_span]; omega) (rot_height m 23 (by omega) rfl).2 (fun i hi => by
        rw [(e m i hi).1, (e m i hi).2, (e m' i hi).1, (e m' i hi).2]
        exact ⟨rfl, rfl⟩) k hk
    exact H.symm

private lemma low_units : CommonUnits (pair m).left (pair m').left 8 :=
  ⟨fun k hk => (units23 m m' k (by omega)).1, fun k hk => (units23 m m' k (by omega)).2⟩

private lemma slab_eq {j j' : ℕ} (hj : j < m) (hj' : j' < m')
    (w : Window (pair m).left (pair m).span_left (j * 8 + 1) (8 - 1 - 1))
    (w' : Window (pair m').left (pair m').span_left (j' * 8 + 1) (8 - 1 - 1)) :
    wK w = wK w' := by
  have U : CommonUnits (pair m).left (pair m').left (8 - 1 - 1) :=
    ⟨fun k hk => (low_units m m').left k (by omega),
      fun k hk => (low_units m m').right k (by omega)⟩
  have mS : wS w = wS w' := by
    unfold wS
    refine filter_congr fun i _ => ?_
    have := i.isLt
    rw [pos_val, pos_val, F_Y, F_Y]
    omega
  have mP : wP w = wP w' := by
    unfold wP
    refine filter_congr fun i _ => ?_
    have := i.isLt
    rw [pos_val, pos_val, F_X, F_X]
    omega
  ext x y
  exact ent_eq_of_windows w w' mS mP U x.isLt y.isLt

private lemma head_masks (v : Window (pair m).left (pair m).span_left 0 (8 - 1))
    (v' : Window (pair m').left (pair m').span_left 0 (8 - 1)) :
    wS v = wS v' ∧ wP v = wP v' := by
  have := hm.out
  have := hm'.out
  constructor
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

private lemma turned_masks (v : Window (pair m).rot.left (pair m).rot.span_left 0 (8 - 1))
    (v' : Window (pair m').rot.left (pair m').rot.span_left 0 (8 - 1)) :
    wS v = wS v' ∧ wP v = wP v' := by
  have := hm.out
  have := hm'.out
  have Y : ∀ (n : ℕ) [Fact (3 ≤ n)] (i : ℕ), 0 < i → i ≤ 7 →
      (i ∈ boundaryY (rotate (F n)) ↔ i = 4) := by
    intro n hn i i0 hi
    have := hn.out
    rw [mem_boundaryY_rotate (F_conn n), F_span, F_X]
    omega
  have X : ∀ (n : ℕ) [Fact (3 ≤ n)] (i : ℕ), 0 < i → i ≤ 7 →
      (i ∈ boundaryX (rotate (F n)) ∧ i ≠ 8 * n + 1 ↔ i = 7) := by
    intro n hn i i0 hi
    have := hn.out
    rw [mem_boundaryX_rotate (F_conn n), F_span, F_Y]
    omega
  constructor
  · unfold wS
    refine filter_congr fun i _ => ?_
    have := i.isLt
    rw [pos_val, pos_val, Y m _ (by omega) (by omega), Y m' _ (by omega) (by omega)]
  · unfold wP
    refine filter_congr fun i _ => ?_
    have := i.isLt
    rw [pos_val, pos_val, X m _ (by omega) (by omega), X m' _ (by omega) (by omega)]

/-- The proper inverses of the two words agree near the opening. -/
private lemma Λ_cross {a b : ℕ} (ha : a ≤ 23) (hb : b ≤ 23) : Λ m a b = Λ m' a b := by
  have := hm.out
  have := hm'.out
  rcases Nat.eq_zero_or_pos a with rfl | a0
  · rw [Λ_row m (a := 0) (by omega), Λ_row m' (a := 0) (by omega)]
  rcases Nat.eq_zero_or_pos b with rfl | b0
  · rw [Λ_col m (b := 0) (by omega), Λ_col m' (b := 0) (by omega)]
  have w : Window (F_conn m) (F_span m) 0 23 :=
    ⟨by omega, sep_zero _ _, sep_of_isCut _ _ (F_cut m (by omega) (by omega))⟩
  have w' : Window (F_conn m') (F_span m') 0 23 :=
    ⟨by omega, sep_zero _ _, sep_of_isCut _ _ (F_cut m' (by omega) (by omega))⟩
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
  have e := congrFun (congrFun (paddedInverse_unique h1 h2) ⟨a - 1, by omega⟩) ⟨b - 1, by omega⟩
  change lM (F_conn m) (F_span m) (pos w _) (pos w _)
    = lM (F_conn m') (F_span m') (pos w' _) (pos w' _) at e
  rw [Λ_eq m (by omega) (by omega), Λ_eq m' (by omega) (by omega)]
  convert e using 2 <;> exact Fin.ext (by simp only [pos_val]; omega)

private lemma entry_cross {x y : ℕ} (hx : x ≤ 18) (hy : y ≤ 18) : entry m x y = entry m' x y := by
  have := hm.out
  have := hm'.out
  have inv : ∀ (f g : PowerSeries HField), PowerSeries.constantCoeff f ≠ 0 →
      PowerSeries.constantCoeff g ≠ 0 →
      (∀ k ≤ 23, PowerSeries.coeff k f = PowerSeries.coeff k g) →
      ∀ k ≤ 23, PowerSeries.coeff k f⁻¹ = PowerSeries.coeff k g⁻¹ := by
    intro f g f0 g0 same k hk
    have d : (PowerSeries.X : PowerSeries HField) ^ 24 ∣ g - f :=
      PowerSeries.X_pow_dvd_iff.2 fun j hj => by rw [map_sub, same j (by omega), sub_self]
    have d' : (PowerSeries.X : PowerSeries HField) ^ 24 ∣ f⁻¹ - g⁻¹ := by
      have e : f⁻¹ - g⁻¹ = f⁻¹ * g⁻¹ * (g - f) := by
        have h1 := PowerSeries.inv_mul_cancel _ f0
        have h2 := PowerSeries.inv_mul_cancel _ g0
        linear_combination (-f⁻¹) * h2 + g⁻¹ * h1
      rw [e]
      exact dvd_mul_of_dvd_right d _
    have := PowerSeries.X_pow_dvd_iff.1 d' k (by omega)
    rwa [map_sub, sub_eq_zero] at this
  have units : ∀ k ≤ 23, dd m k = dd m' k ∧ ee m k = ee m' k := by
    intro k hk
    have c : ∀ {A : Diagram} (hA : IsConnectedSkew A) j, PowerSeries.coeff j (uS hA) = uA hA j :=
      fun hA j => by rw [uS, PowerSeries.coeff_mk]
    exact ⟨inv _ _ (constantCoeff_uS _) (constantCoeff_uS _)
        (fun j hj => by rw [c, c]; exact (units23 m m' j hj).1) k hk,
      inv _ _ (constantCoeff_uS _) (constantCoeff_uS _)
        (fun j hj => by rw [c, c]; exact (units23 m m' j hj).2) k hk⟩
  have short : ∀ (n : ℕ) [Fact (3 ≤ n)], entry n x y = -∑ a ∈ range 24, ∑ b ∈ range 24,
      (if a ≤ x then dd n (x - a) else 0) * Λ n a b * (if y ≤ b then ee n (b - y) else 0) := by
    intro n hn
    have := hn.out
    rw [entry_eq n x y (by omega) (by omega)]
    congr 1
    rw [← sum_subset (range_mono (show 24 ≤ 8 * n + 2 by omega)) fun a _ ha => sum_eq_zero
      fun b _ => by
        rw [ite_eq_right (by rw [mem_range] at ha; omega), zero_mul, zero_mul]]
    refine sum_congr rfl fun a ha => (sum_subset (range_mono (show 24 ≤ 8 * n + 2 by omega))
      fun b _ hb => ?_).symm
    rw [mem_range] at hb
    by_cases ax : a ≤ x
    · rw [Λ_cut n (k := 23) (by omega) (by omega) (by omega) (by omega), mul_zero, zero_mul]
    · rw [ite_eq_right ax, zero_mul, zero_mul]
  rw [short m, short m']
  congr 1
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [mem_range] at ha hb
  rw [Λ_cross m m' (by omega) (by omega)]
  exact congr_arg₂ (· * ·) (congr_arg₂ (· * ·)
    (if_ctx_congr Iff.rfl (fun _ => (units _ (by omega)).1) fun _ => rfl) rfl)
    (if_ctx_congr Iff.rfl (fun _ => (units _ (by omega)).2) fun _ => rfl)

private lemma lists_eq : Q m = Q m' := by
  funext u s
  have tv : ∀ t : ZMod 8, K m u t = K m' u t := fun t => by
    have := t.val_lt
    exact entry_cross m m' (by omega) (by omega)
  unfold Q
  rw [tv, tv]

/-- The word has the end placements of the lemma: all its slabs have one square. -/
private lemma places : EndPlacements (pair m).left (pair m).span_left 8 1 m := by
  have := hm.out
  have same : ∀ i j, i < m → j < m → SameSquare (pair m).left (pair m).span_left 8 1 i j :=
    fun i j hi hj v w => slab_eq m m hi hj v w
  exact ⟨⟨1, le_rfl, by omega, same _ _ (by omega) (by omega)⟩,
    ⟨0, by omega, same _ _ (by omega) (by omega)⟩,
    fun _ => ⟨1, le_rfl, by omega, Or.inl (same _ _ (by omega) (by omega))⟩⟩

/-! ## The witness -/

/-- **The hypotheses of `Three.short_slab_chart` hold on the same two words**: both have a proper
chart at `8`. -/
theorem short_slab_chart_witness :
    ∃ G G' : Diagram, span G = 25 ∧ span G' = 41 ∧ HasChart G 8 ∧ HasChart G' 8 := by
  have : Fact (3 ≤ 3) := ⟨le_rfl⟩
  have : Fact (3 ≤ 5) := ⟨by omega⟩
  have cutG : IsCut (rotate (F 3)) (8 - 1) := rot_height 3 7 (by omega) rfl
  refine ⟨F 3, F 5, F_span 3, F_span 5, (short_slab_chart (e := 3) (b := 8) (c := 1) (d := 8)
    (m := 3) (m' := 5) (h := pair 3) (h' := pair 5) (hreach := reach 3) (hreach' := reach 5)
    (lists 3) (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)
    (head_cuts 3) (head_cuts 5) cutG (low_units 3 5) (reads 3)
    (by rw [lists_eq 3 5]; exact reads 5) (fun j j' hj hj' v v' i k _ c => ?_) SlabStep.base
    (head_masks 3 5) (turned_masks 3 5) (bounds 3 3) (bounds 3 5) (rot_bounds 3 3)
    (rot_bounds 3 5) (fun j hj v => ⟨1, le_rfl, by omega, fun v₁ => slab_eq 3 3 hj (by omega) v v₁⟩)
    (fun j hj v => ⟨1, le_rfl, by omega, fun v₁ => slab_eq 5 5 hj (by omega) v v₁⟩)).2⟩
  rw [Matrix.sub_apply, slab_eq 3 5 hj hj' v v', sub_self] at c
  exact absurd rfl c

/-- **The hypotheses of `Three.short_slab` hold for two different words**, of three and of five
slabs, with `e - c = 2` and a nonzero leading list; hence the slabs of the two words have equal
kernels and masks. -/
theorem short_slab_witness_two :
    ∃ (G H G' H' : Diagram) (h : Coequal G H 25) (h' : Coequal G' H' 41)
      (w : Window h.left h.span_left (0 * 8 + 1) (8 - 1 - 1))
      (w' : Window h'.left h'.span_left (4 * 8 + 1) (8 - 1 - 1)) (Q : ℕ → ZMod 8 → HField),
      SlabLists 8 8 1 3 Q ∧ Q 0 2 ≠ 0 ∧ wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w' := by
  have : Fact (3 ≤ 3) := ⟨le_rfl⟩
  have : Fact (3 ≤ 5) := ⟨by omega⟩
  have w : Window (pair 3).left (pair 3).span_left (0 * 8 + 1) (8 - 1 - 1) :=
    slabWindow (head_cuts 3) (pair 3).left (pair 3).span_left (by omega) 0 (by omega)
  have w' : Window (pair 5).left (pair 5).span_left (4 * 8 + 1) (8 - 1 - 1) :=
    slabWindow (head_cuts 5) (pair 5).left (pair 5).span_left (by omega) 4 (by omega)
  have ne : Q 3 0 2 ≠ 0 := by
    have n3 : (2 : ZMod 8) ≠ 4 := by decide
    rw [Q_zero, ite_eq_right n3, ite_eq_left rfl, zero_sub]
    exact neg_ne_zero.2 (κ_ne 3)
  refine ⟨_, _, _, _, pair 3, pair 5, w, w', Q 3, lists 3, ne, ?_⟩
  have cutG : IsCut (rotate (F 3)) (8 - 1) := rot_height 3 7 (by omega) rfl
  refine short_slab (e := 3) (b := 8) (c := 1) (d := 8) (m := 3) (m' := 5)
    (h := pair 3) (h' := pair 5) (hreach := reach 3) (hreach' := reach 5) (lists 3) (by omega)
    (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) (head_cuts 3) (head_cuts 5)
    cutG (low_units 3 5) (reads 3) (by rw [lists_eq 3 5]; exact reads 5)
    (fun j j' hj hj' v v' i k _ c => ?_) SlabStep.base (head_masks 3 5) (turned_masks 3 5)
    (bounds 3 3) (bounds 3 5) (rot_bounds 3 3) (rot_bounds 3 5)
    (fun j hj v => ⟨1, le_rfl, by omega, fun v₁ => slab_eq 3 3 hj (by omega) v v₁⟩)
    (fun j hj v => ⟨1, le_rfl, by omega, fun v₁ => slab_eq 5 5 hj (by omega) v v₁⟩)
    (by omega) (by omega) w w'
  rw [Matrix.sub_apply, slab_eq 3 5 hj hj' v v', sub_self] at c
  exact absurd rfl c

/-- **The hypotheses of `short_slab_of_end_placements` hold on the same two words.** -/
theorem end_placements_witness :
    ∃ G G' : Diagram, span G = 25 ∧ span G' = 41 ∧ HasChart G 8 ∧ HasChart G' 8 := by
  have : Fact (3 ≤ 3) := ⟨le_rfl⟩
  have : Fact (3 ≤ 5) := ⟨by omega⟩
  have cutG : IsCut (rotate (F 3)) (8 - 1) := rot_height 3 7 (by omega) rfl
  have cutG' : IsCut (rotate (F 5)) (8 - 1) := rot_height 5 7 (by omega) rfl
  refine ⟨F 3, F 5, F_span 3, F_span 5, (short_slab_of_end_placements (e := 3) (b := 8) (c := 1)
    (d := 8) (m := 3) (m' := 5) (lists 3) (h := pair 3) (h' := pair 5) (hreach := reach 3)
    (hreach' := reach 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (head_cuts 3) (head_cuts 5) cutG cutG' (low_units 3 5) (reads 3)
    (by rw [lists_eq 3 5]; exact reads 5) (fun j j' hj hj' v v' i k _ c => ?_) SlabStep.base
    (head_masks 3 5) (turned_masks 3 5) (bounds 3 3) (bounds 3 5) (rot_bounds 3 3)
    (rot_bounds 3 5) (places 3) (places 5)).2⟩
  rw [Matrix.sub_apply, slab_eq 3 5 hj hj' v v', sub_self] at c
  exact absurd rfl c

end Two

end SkewExistenceAyb.Slab.Three.TwoWords
