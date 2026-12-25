/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.InputSeparation
import SkewExistenceAyb.Coefficient.HeadAssertions
import SkewExistenceAyb.Coefficient.Spans

/-!
# The cut before the first difference of two inputs

A mask of excess one with a head-one input is a connected word after one fall is appended, and
the input of the word is that input.  So `lem:first-coefficient` applies to two such masks: at the
last common position of excess one the two next items differ only if the inputs differ
immediately.  Hence two inputs which first differ at `s` have a common cut before `s`.

* `word_of_mask`: the connected word of a mask of excess one.
* `inputs_eq_of_words`: inputs of two words agree below a common cut.
* `cut_before_first_difference`: excess one at `s - 1`, on both masks.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

private noncomputable def bit (s : Finset (Fin (n + 1))) (k : ℕ) : ℤ :=
  if ∃ x ∈ s, x.val = k then 1 else 0

private theorem bit_val (s : Finset (Fin (n + 1))) (x : Fin (n + 1)) :
    bit s x.val = if x ∈ s then 1 else 0 := by
  unfold bit
  refine if_congr ⟨fun ⟨y, hy, e⟩ => ?_, fun h => ⟨x, h, rfl⟩⟩ rfl rfl
  exact Fin.ext e ▸ hy

private theorem sum_bit (s : Finset (Fin (n + 1))) (k : Fin (n + 1)) :
    ∑ i ∈ range (k.val + 1), bit s i = ((s.filter (· ≤ k)).card : ℤ) := by
  unfold bit
  rw [sum_boole]
  congr 1
  refine (card_bij (fun x _ => x.val) (fun x hx => ?_) (fun a _ b _ e => Fin.ext e)
    fun i hi => ?_).symm
  · obtain ⟨xs, xk⟩ := mem_filter.1 hx
    have : x.val ≤ k.val := xk
    exact mem_filter.2 ⟨mem_range.2 (by omega), x, xs, rfl⟩
  · obtain ⟨ik, x, xs, e⟩ := mem_filter.1 hi
    have := mem_range.1 ik
    refine ⟨x, mem_filter.2 ⟨xs, ?_⟩, e⟩
    rw [Fin.le_def]
    omega

/-- **The word of a mask.**  A mask of excess one with a head-one input, with one fall appended,
is a connected word of span `n + 1` whose input is that input. -/
theorem word_of_mask {S P : Finset (Fin (n + 1))} {v : Fin (n + 1) → HField}
    (total : S.card = P.card + 1) (hv : v ∈ homog S P) (head : v 0 = 1) :
    ∃ (D : Diagram) (hD : IsConnectedSkew D), span D = n + 1 ∧
      (∀ x : Fin (n + 1), (wordY D x.val = if x ∈ S then 1 else 0) ∧
        (wordX D x.val = if x ∈ P then 1 else 0) ∧ uA hD x.val = v x) ∧
      (∀ x : Fin (n + 1), heightB D x.val
        = ((S.filter (· ≤ x)).card : ℤ) - (P.filter (· ≤ x)).card) := by
  have v0 : v 0 ≠ 0 := by rw [head]; exact one_ne_zero
  have pos := head_forces_excess hv v0
  have h0S : (0 : Fin (n + 1)) ∈ S := (input_support total hv head 0).1 v0
  have h0P : (0 : Fin (n + 1)) ∉ P := by
    intro c
    have p := pos 0
    have f : ∀ s : Finset (Fin (n + 1)), s.filter (· ≤ 0) = s.filter (· = 0) := fun s =>
      filter_congr fun x _ => Fin.le_zero_iff
    rw [f, f, filter_eq', filter_eq', ite_eq_left c, ite_eq_left h0S] at p
    exact lt_irrefl _ p
  set X : ℕ → ℤ := fun k => if k = n + 1 then 1 else bit P k with hX
  set Y : ℕ → ℤ := bit S with hY
  have Xin : ∀ k < n + 1, X k = bit P k := fun k hk => by
    rw [hX]
    exact ite_eq_right (Nat.ne_of_lt hk)
  have height : ∀ x : Fin (n + 1), wordHeight X Y x.val
      = ((S.filter (· ≤ x)).card : ℤ) - (P.filter (· ≤ x)).card := by
    intro x
    have := x.isLt
    unfold wordHeight
    rw [sum_sub_distrib, sum_congr rfl fun i hi => Xin i (by have := mem_range.1 hi; omega),
      hY, sum_bit, sum_bit]
  have bits : ∀ (s : Finset (Fin (n + 1))) (k : ℕ), bit s k = 0 ∨ bit s k = 1 := by
    intro s k
    unfold bit
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  have Yend : Y (n + 1) = 0 := by
    rw [hY]
    refine ite_eq_right fun ⟨x, _, e⟩ => ?_
    have := x.isLt
    omega
  have closed : ClosedWord (n + 1) X Y := by
    refine
      { pos := Nat.succ_pos n
        cap_zero := ⟨?_, ?_⟩
        cap_span := ⟨Yend, by rw [hX]; exact ite_eq_left rfl⟩
        binary := fun k _ hk => ?_
        height_pos := fun k hk => ?_
        height_span := ?_ }
    · rw [hY]
      exact (bit_val S 0).trans (ite_eq_left h0S)
    · rw [Xin 0 (Nat.succ_pos n)]
      exact (bit_val P 0).trans (ite_eq_right h0P)
    · rw [Xin k hk]
      exact ⟨bits P k, bits S k⟩
    · have := height ⟨k, hk⟩
      change wordHeight X Y k = _ at this
      rw [this]
      have := pos ⟨k, hk⟩
      omega
    · have last := height (Fin.last n)
      rw [Fin.val_last, filter_true_of_mem (s := S) fun x _ => Fin.le_last x,
        filter_true_of_mem (s := P) fun x _ => Fin.le_last x] at last
      have step : wordHeight X Y (n + 1) = wordHeight X Y n + (Y (n + 1) - X (n + 1)) := by
        unfold wordHeight
        rw [sum_range_succ]
      have Xend : X (n + 1) = 1 := by rw [hX]; exact ite_eq_left rfl
      rw [step, last, Yend, Xend]
      omega
  obtain ⟨D, hD, sp, words, _⟩ := exists_connectedSkew_of_closedWord closed
  have wX : ∀ x : Fin (n + 1), wordX D x.val = if x ∈ P then 1 else 0 := fun x => by
    rw [(words x.val (by have := x.isLt; omega)).1, Xin x.val x.isLt, bit_val]
  have wY : ∀ x : Fin (n + 1), wordY D x.val = if x ∈ S then 1 else 0 := fun x => by
    rw [(words x.val (by have := x.isLt; omega)).2, hY, bit_val]
  set u : ℕ → HField := fun k => if h : k < n + 1 then v ⟨k, h⟩ else 0 with hu
  have uv : ∀ x : Fin (n + 1), u x.val = v x := fun x => by
    rw [hu]
    exact dite_eq_left x.isLt
  have input : IsInput D u := by
    refine ⟨fun k hk => ?_, ?_, fun k hk hkN => ?_⟩
    · by_cases h : k < n + 1
      swap
      · rw [hu]
        exact dite_eq_right h
      have nS : (⟨k, h⟩ : Fin (n + 1)) ∉ S := by
        intro c
        refine hk (mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩)
        exact (wY ⟨k, h⟩).trans (ite_eq_left c)
      rw [show k = (⟨k, h⟩ : Fin (n + 1)).val from rfl, uv]
      exact (mem_homog.1 hv).1 _ nS
    · rw [show (0 : ℕ) = (0 : Fin (n + 1)).val from rfl, uv, head]
    · obtain ⟨kr, kx⟩ := mem_filter.1 hk
      have klt : k < n + 1 := by
        have := mem_range.1 kr
        omega
      have kP : (⟨k, klt⟩ : Fin (n + 1)) ∈ P := by
        by_contra c
        have := (wX ⟨k, klt⟩).trans (ite_eq_right c)
        change wordX D k = 0 at this
        rw [this] at kx
        exact zero_ne_one kx
      have z := (mem_homog.1 hv).2 _ kP
      have vv : vec n (PowerSeries.mk u) = v := funext fun x => by
        rw [vec, PowerSeries.coeff_mk, uv]
      rw [heatSquare_eq_toep, ← vv, toep_mulVec_vec] at z
      change coeff k (hS * PowerSeries.mk u) = 0 at z
      rw [mul_comm, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at z
      rw [heat, ← z]
      refine sum_congr rfl fun i _ => ?_
      rw [PowerSeries.coeff_mk, hS, PowerSeries.coeff_mk, mul_comm]
  have eu := eq_uA hD input
  refine ⟨D, hD, sp, fun x => ⟨wY x, wX x, ?_⟩, fun x => ?_⟩
  · rw [← eu, uv]
  · have h : heightB D x.val = wordHeight X Y x.val := by
      unfold heightB wordHeight
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      have := x.isLt
      rw [(words i (by omega)).1, (words i (by omega)).2]
    rw [h, height]

/-- **The inputs of two words agree through a common cut** below which the words agree. -/
theorem inputs_eq_of_words {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {c : ℕ} (cutA : IsCut A c) (cutB : IsCut B c)
    (words : ∀ k ≤ c, wordX B k = wordX A k ∧ wordY B k = wordY A k) (i : ℕ) (hi : i ≤ c) :
    uA hA i = uA hB i := by
  obtain ⟨P, hP, sP, wP, uP⟩ := exists_prefix hA cutA
  obtain ⟨Q, hQ, sQ, wQ, uQ⟩ := exists_prefix hB cutB
  have same : ∀ k ≤ c + 1, wordX Q k = wordX P k ∧ wordY Q k = wordY P k := by
    intro k hk
    rcases Nat.lt_or_ge c k with h | h
    · have e : k = c + 1 := by omega
      have e1 := (closedWord_wordX_wordY hP).cap_span
      have e2 := (closedWord_wordX_wordY hQ).cap_span
      rw [sP] at e1
      rw [sQ] at e2
      rw [e, e1.1, e1.2, e2.1, e2.2]
      exact ⟨rfl, rfl⟩
    · rw [(wQ k h).1, (wQ k h).2, (wP k h).1, (wP k h).2]
      exact words k h
  have bY : boundaryY Q = boundaryY P := by
    unfold boundaryY
    rw [sP, sQ]
    refine filter_congr fun k hk => ?_
    have := mem_range.1 hk
    rw [(same k (by omega)).2]
  have bX : boundaryX Q = boundaryX P := by
    unfold boundaryX
    rw [sP, sQ]
    refine filter_congr fun k hk => ?_
    have := mem_range.1 hk
    rw [(same k (by omega)).1]
  have input : IsInput P (uA hQ) := by
    have q := isInput_uA hQ
    exact ⟨fun k hk => q.support k (by rwa [bY]), q.head,
      fun k hk ne => q.test k (by rwa [bX]) (by rwa [sQ, ← sP])⟩
  rw [← uP i hi, ← uQ i hi, eq_uA hP input]

/-- **The cut before the first difference.**  Two masks of excess one with head-one inputs which
agree below `s` and differ at `s` both have excess one through `s - 1`. -/
theorem cut_before_first_difference {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))}
    {v₁ v₂ : Fin (n + 1) → HField} (t₁ : S₁.card = P₁.card + 1) (t₂ : S₂.card = P₂.card + 1)
    (h₁ : v₁ ∈ homog S₁ P₁) (h₂ : v₂ ∈ homog S₂ P₂) (e₁ : v₁ 0 = 1) (e₂ : v₂ 0 = 1)
    (s : Fin (n + 1)) (s0 : 0 < s.val)
    (agree : ∀ x : Fin (n + 1), x.val < s.val → v₁ x = v₂ x) (differ : v₁ s ≠ v₂ s) :
    ∃ t : Fin (n + 1), t.val + 1 = s.val ∧
      (S₁.filter (· ≤ t)).card = (P₁.filter (· ≤ t)).card + 1 ∧
      (S₂.filter (· ≤ t)).card = (P₂.filter (· ≤ t)).card + 1 := by
  have sn := s.isLt
  obtain ⟨A, hA, sA, lA, gA⟩ := word_of_mask t₁ h₁ e₁
  obtain ⟨B, hB, sB, lB, gB⟩ := word_of_mask t₂ h₂ e₂
  have below := masks_agree_below t₁ t₂ h₁ h₂ e₁ e₂ s.val agree
  have wordsBelow : ∀ k < s.val, wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    intro k hk
    have kn : k < n + 1 := by omega
    obtain ⟨y1, x1, _⟩ := lA ⟨k, kn⟩
    obtain ⟨y2, x2, _⟩ := lB ⟨k, kn⟩
    obtain ⟨bs, bp⟩ := below ⟨k, kn⟩ hk
    exact ⟨x2.trans ((if_congr bp.symm rfl rfl).trans x1.symm),
      y2.trans ((if_congr bs.symm rfl rfl).trans y1.symm)⟩
  -- the last common position of height one below `s`
  set T := univ.filter (fun t : Fin (n + 1) => t.val < s.val ∧ heightB A t.val = 1) with hT
  have zero : heightB A 0 = 1 := (closedWord_wordX_wordY hA).height_first
  have ne : T.Nonempty := ⟨0, mem_filter.2 ⟨mem_univ _, s0, zero⟩⟩
  obtain ⟨t, ht, top⟩ := T.exists_max_image id ne
  obtain ⟨_, ts, ex⟩ := mem_filter.1 ht
  have exB : heightB B t.val = 1 := by
    rw [← ex]
    unfold heightB wordHeight
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [(wordsBelow i (by omega)).1, (wordsBelow i (by omega)).2]
  have counts : (S₁.filter (· ≤ t)).card = (P₁.filter (· ≤ t)).card + 1 ∧
      (S₂.filter (· ≤ t)).card = (P₂.filter (· ≤ t)).card + 1 := by
    have a := gA t
    have b := gB t
    rw [ex] at a
    rw [exB] at b
    omega
  refine ⟨t, ?_, counts⟩
  by_contra last
  set l := t.val + 1 with hl
  have ls : l < s.val := by omega
  have l1 : 1 ≤ l := by omega
  have cutA : IsCut A (l - 1) := ⟨by omega, by rw [hl, Nat.add_sub_cancel]; exact ex⟩
  have cutB : IsCut B (l - 1) := ⟨by omega, by rw [hl, Nat.add_sub_cancel]; exact exB⟩
  have itemEnd : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = n + 1 → IsCut D (l - 1) →
      ∃ e, e < n + 1 ∧ ItemEnd D l e := by
    intro D hD sD cut
    have h := exists_item_of_cut (closedWord_wordX_wordY hD) l1 (by omega) cut.2
    rcases h with neutral | ⟨b, bN, item⟩
    · exact ⟨l, by omega, ⟨by omega, neutral.2.2⟩, Or.inl rfl⟩
    · exact ⟨b, by omega, ⟨bN, item.ret⟩, Or.inr item⟩
  obtain ⟨eA, eAn, endA⟩ := itemEnd hA sA cutA
  obtain ⟨eB, _, endB⟩ := itemEnd hB sB cutB
  have at_l : uA hA l = uA hB l := by
    have ln : l < n + 1 := by omega
    have a := (lA ⟨l, ln⟩).2.2
    have b := (lB ⟨l, ln⟩).2.2
    change uA hA l = _ at a
    change uA hB l = _ at b
    rw [a, b]
    exact agree _ ls
  -- the two items are the same
  have same : eA = eB ∧ ∀ k, l ≤ k → k ≤ eA → wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    by_contra c
    have differs : eA ≠ eB ∨ ∃ k, l ≤ k ∧ k ≤ eA ∧
        ¬(wordX B k = wordX A k ∧ wordY B k = wordY A k) := by
      by_cases e : eA = eB
      · refine Or.inr ?_
        by_contra c'
        exact c ⟨e, fun k k1 k2 => by_contra fun d => c' ⟨k, k1, k2, d⟩⟩
      · exact Or.inl e
    obtain ⟨_, ⟨a, _, _, simple⟩, _⟩ := first_coefficient_spans hA hB l1 cutA
      (fun k hk => wordsBelow k (by omega)) endA endB differs
    rw [at_l, sub_self] at simple
    rcases simple with z | z
    · exact dh_ne_zero_of_simple (Or.inl z) (dh_zero _)
    · exact dh_ne_zero_of_simple (Or.inr z) (dh_zero _)
  have le := endA.le
  have words : ∀ k ≤ eA, wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    intro k hk
    rcases Nat.lt_or_ge k l with h | h
    · exact wordsBelow k (by omega)
    · exact same.2 k h hk
  have cutB' : IsCut B eA := same.1 ▸ endB.1
  rcases Nat.lt_or_ge eA s.val with short | long
  · -- a later cut below `s`
    have en : eA < n + 1 := eAn
    have mem : (⟨eA, en⟩ : Fin (n + 1)) ∈ T :=
      mem_filter.2 ⟨mem_univ _, short, endA.1.2⟩
    have : eA ≤ t.val := top _ mem
    omega
  · have e := inputs_eq_of_words hA hB endA.1 cutB' words s.val long
    have a := (lA s).2.2
    have b := (lB s).2.2
    rw [a, b] at e
    exact differ e

/-- The hypotheses of `cut_before_first_difference` are consistent: on `[0, 1]`, the mask with
inputs `0, 1` and test `1` against the mask with input `0` and no test, `s = 1`. -/
example : ∃ (S₁ P₁ S₂ P₂ : Finset (Fin 2)) (v₁ v₂ : Fin 2 → HField),
    S₁.card = P₁.card + 1 ∧ S₂.card = P₂.card + 1 ∧ v₁ ∈ homog S₁ P₁ ∧ v₂ ∈ homog S₂ P₂ ∧
    v₁ 0 = 1 ∧ v₂ 0 = 1 ∧ v₁ 1 ≠ v₂ 1 := by
  have h1 : hK 1 ≠ 0 := by
    intro h
    have := dh_hK 1 1
    rw [h, dh_zero, ite_eq_left (by rfl)] at this
    exact zero_ne_one this
  have h0 : hK 0 = 1 := by rw [hK, hPos_zero, map_one]
  have entry : ∀ p s : Fin 2, heatSquare 1 p s
      = if s.val ≤ p.val then hK (p.val - s.val) else 0 := by
    intro p s
    rw [heatSquare_eq_toep, toep, of_apply, hS, PowerSeries.coeff_mk]
    exact if_congr Fin.le_def rfl rfl
  refine ⟨{0, 1}, {1}, {0}, ∅, ![1, -hK 1], ![1, 0], by decide, by decide, ?_, ?_, rfl, rfl,
    by simpa using h1⟩
  · refine mem_homog.2 ⟨fun x hx => absurd hx (not_not.2 (by revert x; decide)), fun p hp => ?_⟩
    obtain rfl := mem_singleton.1 hp
    change ∑ s, heatSquare 1 1 s * ![1, -hK 1] s = 0
    rw [Fin.sum_univ_two, entry, entry]
    simp [h0]
  · refine mem_homog.2 ⟨fun x hx => ?_, fun p hp => absurd hp (notMem_empty p)⟩
    obtain rfl : x = 1 := by
      revert x
      decide
    rfl

end SkewExistenceAyb.Forces
