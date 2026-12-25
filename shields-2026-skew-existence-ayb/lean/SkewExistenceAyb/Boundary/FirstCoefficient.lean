/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Exact
import SkewExistenceAyb.Boundary.Letters
import SkewExistenceAyb.Boundary.Oriented

/-!
# The first coefficient

Formalizes `lem:first-coefficient` of `shields-2026-skew-existence-ayb.tex`, the statement on the
index of the letters: for two different connected words of one span, the first input difference
sits at the opening `l` of the first different items and involves a proper letter of index at
least `l`.

The coequal cut window (`eq:half` and the cuts after `D - 1` and `N - D`), cited from the coframe
paper, enters as the hypothesis `CutWindow`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

/-- **The coequal cut window**, the cited hypothesis: for coequal connected diagrams whose
inputs first differ at `D > 0`, the words agree on `[0, D - 1]` and `[N - D + 1, N]`, with cuts
after `D - 1` and `N - D`. -/
def CutWindow : Prop :=
  ∀ (A B : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
    cellSchur A = cellSchur B → ∀ D, 0 < D → (∀ i < D, uA hA i = uA hB i) → uA hA D ≠ uA hB D →
      (∀ k ≤ span A, (k < D ∨ span A < k + D) → wordX B k = wordX A k ∧ wordY B k = wordY A k) ∧
      IsCut A (D - 1) ∧ IsCut A (span A - D) ∧ IsCut B (D - 1) ∧ IsCut B (span A - D)

/-- Diagrams of one span with equal words are translates. -/
theorem isTranslate_of_words {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : span A = span B)
    (hw : ∀ k ≤ span A, wordX B k = wordX A k ∧ wordY B k = wordY A k) : IsTranslate A B := by
  obtain ⟨C, -, -, -, huniq⟩ :=
    exists_connectedSkew_of_closedWord (closedWord_wordX_wordY hA)
  obtain ⟨v1, h1⟩ := huniq A hA rfl fun k _ => ⟨rfl, rfl⟩
  obtain ⟨v2, h2⟩ := huniq B hB hspan.symm hw
  refine ⟨v2 - v1, ?_⟩
  rw [h2, h1]
  simp only [SkewGluing.translate, Finset.image_image]
  exact Finset.image_congr fun x _ => by simp only [Function.comp]; abel

theorem words_of_isTranslate {A B : Diagram} (hA : IsConnectedSkew A) (h : IsTranslate A B)
    {k : ℕ} (hk : k ≤ span A) : wordX B k = wordX A k ∧ wordY B k = wordY A k := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨wordX_translate hA v hk, wordY_translate hA v hk⟩

/-- The input depends only on the two supports and the span. -/
theorem uA_congr {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : span A = span B) (hw : ∀ k ≤ span A, wordX B k = wordX A k ∧ wordY B k = wordY A k) :
    uA hA = uA hB := by
  have hX : boundaryX B = boundaryX A := by
    rw [boundaryX, boundaryX, ← hspan]
    exact Finset.filter_congr fun k hk => by
      rw [(hw k (by have := Finset.mem_range.mp hk; omega)).1]
  have hY : boundaryY B = boundaryY A := by
    rw [boundaryY, boundaryY, ← hspan]
    exact Finset.filter_congr fun k hk => by
      rw [(hw k (by have := Finset.mem_range.mp hk; omega)).2]
  have h := isInput_uA hA
  refine eq_uA hB ⟨fun k hk => h.support k (hY ▸ hk), h.head, fun k hk hkN => ?_⟩
  exact h.test k (hX ▸ hk) (hspan ▸ hkN)

/-! ## The letters of a difference inside one class -/

/-- Inside one class, with agreement and a cut above `s - k`, the difference of the inputs uses
letters through `h_{s-k}` only. -/
theorem dh_class_diff {E E' : Diagram} (hE : IsConnectedSkew E) (hE' : IsConnectedSkew E')
    {s k : ℕ} (hs : span E = s) (hs' : span E' = s)
    (hw : ∀ i ≤ s, s < i + k → wordX E' i = wordX E i ∧ wordY E' i = wordY E i)
    (hcut : IsCut E (s - k)) (hcut' : IsCut E' (s - k)) (hu : ∀ i < k, uA hE i = uA hE' i)
    (a : ℕ+) (ha : s - k < a) (i : ℕ) : dh a (uA hE i - uA hE' i) = 0 := by
  set Δ : ℕ → HField := fun i => uA hE i - uA hE' i with hΔ
  set v : ℕ → HField := fun i => dh a (Δ i) with hv
  have low : ∀ i ≤ s - k, v i = 0 := by
    intro i hi
    obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hE hcut
    obtain ⟨P', hP', hPs', -, hPu'⟩ := exists_prefix hE' hcut'
    simp only [hv, hΔ, dh_sub, ← hPu i hi, ← hPu' i hi]
    rw [dh_uA hP (by omega), dh_uA hP' (by omega), sub_self]
  have hin : IsInput E (fun i => uA hE i + v i) := by
    refine ⟨fun j hj => ?_, ?_, fun x hx hxs => ?_⟩
    · rw [(isInput_uA hE).support j hj, zero_add]
      by_cases hjk : j ≤ s - k
      · exact low j hjk
      have hj' : uA hE' j = 0 := by
        refine (isInput_uA hE').support j fun hm => hj ?_
        simp only [boundaryY, Finset.mem_filter, Finset.mem_range, hs, hs'] at hm ⊢
        exact ⟨hm.1, by rw [← (hw j (by omega) (by omega)).2]; exact hm.2⟩
      simp only [hv, hΔ, hj', (isInput_uA hE).support j hj, sub_self, dh_zero]
    · simp only [hv, hΔ, uA_zero, sub_self, dh_zero, add_zero]
    · have hx' := hx
      simp only [boundaryX, Finset.mem_filter, Finset.mem_range, hs] at hx'
      have hxlt : x < s := by omega
      have e : heat (fun i => uA hE i + v i) x = heat (uA hE) x + heat v x := by
        simp only [heat, mul_add, Finset.sum_add_distrib]
      rw [e, (isInput_uA hE).test x hx hxs, zero_add]
      by_cases hxk : x ≤ s - k
      · refine Finset.sum_eq_zero fun y hy => ?_
        have := Finset.mem_range.mp hy
        rw [low y (by omega), mul_zero]
      have hxE' : x ∈ boundaryX E' := by
        simp only [boundaryX, Finset.mem_filter, Finset.mem_range, hs']
        exact ⟨hx'.1, by rw [(hw x (by omega) (by omega)).1]; exact hx'.2⟩
      have hzero : heat Δ x = 0 := by
        have h1 := (isInput_uA hE).test x hx hxs
        have h2 := (isInput_uA hE').test x hxE' (by omega)
        have : heat Δ x = heat (uA hE) x - heat (uA hE') x := by
          simp only [heat, hΔ, mul_sub, Finset.sum_sub_distrib]
        rw [this, h1, h2, sub_self]
      have hd := congrArg (dh a) hzero
      rw [heat, dh_sum, dh_zero] at hd
      rw [heat, ← hd]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyx := Finset.mem_range.mp hy
      rw [dh_mul, dh_hK]
      have h0 : (if x - y = a then (1 : HField) else 0) * Δ y = 0 := by
        split_ifs with hc
        · have : Δ y = 0 := by simp only [hΔ, hu y (by omega), sub_self]
          rw [this, mul_zero]
        · rw [zero_mul]
      rw [h0, zero_add]
  have := congrFun (eq_uA hE hin) i
  exact add_left_cancel (this.trans (add_zero _).symm)

/-! ## The value at an opening -/

/-- The three possible inputs just after a cut. -/
private inductive AtCut {A : Diagram} (hA : IsConnectedSkew A) (P : Diagram)
    (hP : IsConnectedSkew P) (l : ℕ) : Prop where
  | vacancy (hX : wordX A l = 0) (hY : wordY A l = 0) (hu : uA hA l = 0)
  | unit (hX : wordX A l = 1) (hY : wordY A l = 1) (hu : uA hA l = -chi hP)
  | item (hX : wordX A l = 0) (hY : wordY A l = 1) (s : ℕ) (C : Diagram) (hs : 0 < s)
      (hC : ItemOf A l s C)
      (hu : uA hA l = -(coeff (l + s) (hS * uS hP * uS (isConnectedSkew_rotate hC.connected))
        / chi hC.connected))

private theorem atCut {A P : Diagram} (hA : IsConnectedSkew A) (hP : IsConnectedSkew P) {l : ℕ}
    (hl : 1 ≤ l) (hlN : l < span A) (hcut : IsCut A (l - 1)) (hPs : span P = l)
    (hPu : ∀ i < l, uA hP i = uA hA i) : AtCut hA P hP l := by
  have hcw := closedWord_wordX_wordY hA
  have hbin := hcw.binary l hl hlN
  have hpos := hcw.height_pos l hlN
  have hstep : wordHeight (wordX A) (wordY A) l = 1 + (wordY A l - wordX A l) := by
    have h := wordHeight_succ (wordX A) (wordY A) (l - 1)
    rw [show l - 1 + 1 = l by omega] at h
    have h1 : wordHeight (wordX A) (wordY A) (l - 1) = 1 := hcut.2
    rw [h, h1]
  have vac : wordY A l = 0 → uA hA l = 0 := fun hY =>
    (isInput_uA hA).support l fun hm => by
      simp only [boundaryY, Finset.mem_filter] at hm
      rw [hY] at hm
      exact zero_ne_one hm.2
  rcases hbin.1 with hX | hX <;> rcases hbin.2 with hY | hY
  · exact .vacancy hX hY (vac hY)
  · have hH : wordHeight (wordX A) (wordY A) l = 2 := by rw [hstep, hX, hY]; norm_num
    have hcut1 : wordHeight (wordX A) (wordY A) (l - 1) = 1 := hcut.2
    rcases exists_item_of_cut hcw hl hlN hcut1 with h | ⟨b, hb, hitem⟩
    · have := h.2.2
      omega
    obtain ⟨C, hC⟩ := exists_itemOf hA hitem hb
    have hlt := hitem.lt
    refine .item hX hY (b - l) C (by omega) hC ?_
    exact uA_opening hA hP hC hPs hPu
  · exfalso
    rw [hstep, hX, hY] at hpos
    omega
  · refine .unit hX hY ?_
    have htest : heat (uA hA) l = 0 := by
      refine (isInput_uA hA).test l ?_ (by omega)
      simp only [boundaryX, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hX⟩
    have hchi : heat (uA hP) l = chi hP := by rw [← hPs]; exact vA_span hP
    have h0 : hK 0 = 1 := by simp [hK]
    have e : heat (uA hA) l = heat (uA hP) l + uA hA l := by
      unfold heat
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, h0, one_mul, one_mul,
        uA_of_le hP hPs.le, add_zero]
      exact congrArg (· + _) (Finset.sum_congr rfl fun j hj => by
        rw [hPu j (Finset.mem_range.mp hj)])
    rw [e, hchi] at htest
    exact eq_neg_of_add_eq_zero_right htest

/-- The slopes of an item input in the letters from `h_{l+s}` on. -/
private theorem dh_item {P C : Diagram} (hP : IsConnectedSkew P) (hC : IsConnectedSkew C)
    {l s : ℕ} (hl : 1 ≤ l) (hPs : span P = l) (hCs : span C = s) (a : ℕ+) (ha : l + s ≤ a) :
    dh a (-(coeff (l + s) (hS * uS hP * uS (isConnectedSkew_rotate hC)) / chi hC))
      = if (a : ℕ) = l + s then -(chi hC)⁻¹ else 0 := by
  have hC' := isConnectedSkew_rotate hC
  have hchi : dh a (chi hC) = 0 := by
    rw [dh_chi hC (by omega), ite_eq_right (by omega)]
  have hcoeff : dh a (coeff (l + s) (hS * uS hP * uS hC'))
      = if (a : ℕ) = l + s then 1 else 0 := by
    rw [dh_coeff_hS_mul a (dS_uS_eq_zero hP (by omega))
      (dS_uS_eq_zero hC' (by rw [span_rotate]; omega))]
    split_ifs with h1 h2 h2
    · rw [h2, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, uS, uS,
        PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one]
    · omega
    · omega
    · rfl
  have hne := chi_ne_zero hC
  rw [dh_neg, dh_quot a hne, hchi, hcoeff, mul_zero, sub_zero]
  split_ifs
  · field_simp
  · rw [zero_mul, zero_div, neg_zero]

/-! ## The first difference -/

/-- **`lem:first-coefficient`, the index of the first difference.**  Two connected words of span
`N` that are not translates have a last common cut `l - 1` before their first different items;
the inputs agree below `l`, and the difference at `l` involves a letter `h_a` with `a ≥ l`. -/
theorem first_difference (hW : CutWindow) {N : ℕ} {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hAN : span A = N) (hBN : span B = N) (hne : ¬ IsTranslate A B) :
    ∃ l, 1 ≤ l ∧ l < N ∧ IsCut A (l - 1) ∧
      (∀ k < l, wordX B k = wordX A k ∧ wordY B k = wordY A k) ∧
      (∀ i < l, uA hA i = uA hB i) ∧ ∃ a : ℕ+, l ≤ a ∧ dh a (uA hB l - uA hA l) ≠ 0 ∧
        (heightB A l ≠ 1 ∨ heightB B l ≠ 1 → l < a) := by
  induction N using Nat.strong_induction_on generalizing A B with
  | _ N ih =>
  have hcwA := closedWord_wordX_wordY hA
  have hcwB := closedWord_wordX_wordY hB
  have hex : ∃ d, d ≤ N ∧ ¬ (wordX B d = wordX A d ∧ wordY B d = wordY A d) := by
    by_contra hc
    push Not at hc
    exact hne (isTranslate_of_words hA hB (hAN.trans hBN.symm)
      fun k hk => hc k (hAN ▸ hk))
  classical
  set d := Nat.find hex with hd
  obtain ⟨hdN, hdne⟩ : d ≤ N ∧ ¬ (wordX B d = wordX A d ∧ wordY B d = wordY A d) :=
    Nat.find_spec hex
  have hbelow : ∀ k < d, wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    intro k hk
    have := Nat.find_min hex hk
    push Not at this
    exact this (by omega)
  have hd0 : 0 < d := by
    refine Nat.pos_of_ne_zero fun h => hdne ?_
    rw [h, wordX_zero, wordX_zero, wordY_zero, wordY_zero]
    exact ⟨rfl, rfl⟩
  have hdlt : d < N := by
    refine lt_of_le_of_ne hdN fun h => hdne ?_
    have e1 := hcwA.cap_span
    have e2 := hcwB.cap_span
    rw [hAN] at e1
    rw [hBN] at e2
    rw [h, e1.1, e1.2, e2.1, e2.2]
    exact ⟨rfl, rfl⟩
  -- the last common cut below `d`
  have hcut0 : IsCut A 0 := ⟨by omega, hcwA.height_first⟩
  set c := Nat.findGreatest (IsCut A) (d - 1) with hcdef
  have hc : IsCut A c := Nat.findGreatest_spec (Nat.zero_le _) hcut0
  have hcd : c ≤ d - 1 := Nat.findGreatest_le _
  set l := c + 1 with hldef
  have hld : l ≤ d := by omega
  have hlN : l < N := by omega
  have hl1 : 1 ≤ l := by omega
  have hcutB : IsCut B c := by
    refine ⟨by omega, ?_⟩
    have e : heightB B c = heightB A c := by
      unfold heightB wordHeight
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [(hbelow i (by omega)).1, (hbelow i (by omega)).2]
    rw [e]; exact hc.2
  have hcl : l - 1 = c := by omega
  -- the common prefix
  obtain ⟨P, hP, hPs, hPw, hPu⟩ := exists_prefix hA hc
  have hPwA : ∀ k < l, wordX P k = wordX A k ∧ wordY P k = wordY A k := fun k hk =>
    hPw k (by omega)
  have hPwB : ∀ k < l, wordX P k = wordX B k ∧ wordY P k = wordY B k := fun k hk => by
    rw [(hbelow k (by omega)).1, (hbelow k (by omega)).2]; exact hPwA k hk
  have hPuA : ∀ i < l, uA hP i = uA hA i := fun i hi => hPu i (by omega)
  have hPuB : ∀ i < l, uA hP i = uA hB i := by
    intro i hi
    obtain ⟨P', hP', hPs', hPw', hPu'⟩ := exists_prefix hB hcutB
    have : uA hP = uA hP' := by
      refine uA_congr hP hP' (hPs.trans hPs'.symm) fun k hk => ?_
      rcases Nat.lt_or_ge k l with h | h
      · rw [(hPw' k (by omega)).1, (hPw' k (by omega)).2, (hPwB k h).1, (hPwB k h).2]
        exact ⟨rfl, rfl⟩
      · have hkl : k = l := by omega
        have e1 := (closedWord_wordX_wordY hP).cap_span
        have e2 := (closedWord_wordX_wordY hP').cap_span
        rw [hPs, ← hldef] at e1
        rw [hPs', ← hldef] at e2
        rw [hkl, e1.1, e1.2, e2.1, e2.2]
        exact ⟨rfl, rfl⟩
    rw [this]
    exact hPu' i (by omega)
  refine ⟨l, hl1, hlN, hcl ▸ hc, fun k hk => hbelow k (by omega),
    fun i hi => (hPuA i hi).symm.trans (hPuB i hi), ?_⟩
  have atA := atCut hA hP hl1 (hAN ▸ hlN) (hcl ▸ hc) hPs hPuA
  have atB := atCut hB hP hl1 (hBN ▸ hlN) (hcl ▸ hcutB) hPs hPuB
  -- equal neutral sites would give a later common cut
  have neutral : wordX B l = wordX A l → wordY B l = wordY A l → wordX A l = wordY A l →
      False := by
    intro hXe hYe hXY
    have hld' : l ≠ d := fun h => hdne (h ▸ ⟨hXe, hYe⟩)
    have hcutl : IsCut A l := by
      refine ⟨by omega, ?_⟩
      have h := wordHeight_succ (wordX A) (wordY A) c
      have h1 : wordHeight (wordX A) (wordY A) c = 1 := hc.2
      rw [← hldef, h1, hXY, sub_self, add_zero] at h
      exact h
    have := Nat.le_findGreatest (P := IsCut A) (n := d - 1) (m := l) (by omega) hcutl
    omega
  have unit_dh : ∀ a : ℕ+, l ≤ a → dh a (-chi hP) = if (a : ℕ) = l then -1 else 0 := by
    intro a ha
    rw [dh_neg, dh_chi hP (by omega), hPs]
    split_ifs <;> simp
  -- an item against a neutral site
  have mixed : ∀ {E : Diagram} (hE : IsConnectedSkew E) (s : ℕ), 0 < s → span E = s →
      ∀ x : HField, (∀ a : ℕ+, l < a → dh a x = 0) →
      ∃ a : ℕ+, l < a ∧ dh a (-(coeff (l + s) (hS * uS hP * uS (isConnectedSkew_rotate hE))
        / chi hE) - x) ≠ 0 := by
    intro E hE s hs hEs x hx
    refine ⟨⟨l + s, by omega⟩, by change l < l + s; omega, ?_⟩
    refine ne_of_eq_of_ne (dh_sub _ _ _) ?_
    rw [dh_item hP hE hl1 hPs hEs ⟨l + s, by omega⟩ le_rfl,
      hx ⟨l + s, by omega⟩ (by change l < l + s; omega), sub_zero]
    simp only [PNat.mk_coe, ite_true]
    exact neg_ne_zero.mpr (inv_ne_zero (chi_ne_zero hE))
  have neg' : ∀ (x y : HField), (∃ a : ℕ+, l < a ∧ dh a (x - y) ≠ 0) →
      ∃ a : ℕ+, l < a ∧ dh a (y - x) ≠ 0 := by
    rintro x y ⟨a, ha, h⟩
    refine ⟨a, ha, fun h' => h ?_⟩
    rw [← neg_sub, dh_neg, h', neg_zero]
  have zero_neutral : ∀ a : ℕ+, l < a → dh a (0 : HField) = 0 := fun a _ => dh_zero a
  have unit_neutral : ∀ a : ℕ+, l < a → dh a (-chi hP) = 0 := fun a ha => by
    rw [unit_dh a ha.le, ite_eq_right (by omega)]
  have hH : ∀ (E : Diagram), IsCut E (l - 1) → wordX E l = wordY E l → heightB E l = 1 := by
    intro E hE hxy
    have h := wordHeight_succ (wordX E) (wordY E) (l - 1)
    rw [show l - 1 + 1 = l by omega, hxy, sub_self, add_zero] at h
    exact h.trans hE.2
  suffices h : (∃ a : ℕ+, l < a ∧ dh a (uA hB l - uA hA l) ≠ 0) ∨
      (heightB A l = 1 ∧ heightB B l = 1 ∧ ∃ a : ℕ+, l ≤ a ∧ dh a (uA hB l - uA hA l) ≠ 0) by
    rcases h with ⟨a, ha, hd⟩ | ⟨h1, h2, a, ha, hd⟩
    · exact ⟨a, ha.le, hd, fun _ => ha⟩
    · exact ⟨a, ha, hd, fun c => (c.elim (fun c => c h1) (fun c => c h2)).elim⟩
  have hcA : IsCut A (l - 1) := hcl ▸ hc
  have hcB : IsCut B (l - 1) := hcl ▸ hcutB
  rcases atA with ⟨xA, yA, uAl⟩ | ⟨xA, yA, uAl⟩ | ⟨xA, yA, s, C, hs, hC, uAl⟩ <;>
    rcases atB with ⟨xB, yB, uBl⟩ | ⟨xB, yB, uBl⟩ | ⟨xB, yB, s', C', hs', hC', uBl⟩ <;>
    rw [uAl, uBl]
  · exact (neutral (xB.trans xA.symm) (yB.trans yA.symm) (xA.trans yA.symm)).elim
  · refine Or.inr ⟨hH A hcA (xA.trans yA.symm), hH B hcB (xB.trans yB.symm), ⟨l, hl1⟩, le_rfl, ?_⟩
    rw [sub_zero, unit_dh ⟨l, hl1⟩ le_rfl]
    simp
  · exact Or.inl (mixed hC'.connected s' hs' hC'.span_eq 0 zero_neutral)
  · refine Or.inr ⟨hH A hcA (xA.trans yA.symm), hH B hcB (xB.trans yB.symm), ⟨l, hl1⟩, le_rfl, ?_⟩
    refine ne_of_eq_of_ne (congrArg (dh _) (show (0 : HField) - -chi hP = chi hP by ring)) ?_
    refine ne_of_eq_of_ne (dh_chi hP (a := ⟨l, hl1⟩) (by change span P ≤ l; omega)) ?_
    split_ifs with h
    · exact one_ne_zero
    · exact absurd hPs.symm h
  · exact (neutral (xB.trans xA.symm) (yB.trans yA.symm) (xA.trans yA.symm)).elim
  · exact Or.inl (mixed hC'.connected s' hs' hC'.span_eq _ unit_neutral)
  · exact Or.inl (neg' _ _ (mixed hC.connected s hs hC.span_eq 0 zero_neutral))
  · exact Or.inl (neg' _ _ (mixed hC.connected s hs hC.span_eq _ unit_neutral))
  -- two positive items
  have hCc := hC.connected
  have hCc' := hC'.connected
  have hCs := hC.span_eq
  have hCs' := hC'.span_eq
  have hsN : l + s < N := hAN ▸ hC.lt_span
  have hsN' : l + s' < N := hBN ▸ hC'.lt_span
  refine Or.inl ?_
  rcases lt_trichotomy s s' with hss | rfl | hss
  · refine ⟨⟨l + s', by omega⟩, by change l < l + s'; omega, ?_⟩
    refine ne_of_eq_of_ne (dh_sub _ _ _) ?_
    rw [dh_item hP hCc' hl1 hPs hCs' ⟨l + s', by omega⟩ le_rfl,
      dh_item hP hCc hl1 hPs hCs ⟨l + s', by omega⟩ (by change l + s ≤ l + s'; omega)]
    simp only [PNat.mk_coe, ite_true]
    have hs1 : ¬ s' = s := by omega
    simp [hs1, chi_ne_zero]
  swap
  · refine ⟨⟨l + s, by omega⟩, by change l < l + s; omega, ?_⟩
    refine ne_of_eq_of_ne (dh_sub _ _ _) ?_
    rw [dh_item hP hCc hl1 hPs hCs ⟨l + s, by omega⟩ le_rfl,
      dh_item hP hCc' hl1 hPs hCs' ⟨l + s, by omega⟩ (by change l + s' ≤ l + s; omega)]
    simp only [PNat.mk_coe, ite_true]
    have hs1 : ¬ s = s' := by omega
    simp [hs1, chi_ne_zero]
  by_cases hsch : cellSchur C = cellSchur C'
  swap
  · refine ⟨⟨l + s, by omega⟩, by change l < l + s; omega, ?_⟩
    refine ne_of_eq_of_ne (dh_sub _ _ _) ?_
    rw [dh_item hP hCc' hl1 hPs hCs' ⟨l + s, by omega⟩ le_rfl,
      dh_item hP hCc hl1 hPs hCs ⟨l + s, by omega⟩ le_rfl]
    simp only [PNat.mk_coe, ite_true]
    intro h
    rw [sub_eq_zero, neg_inj, _root_.inv_inj] at h
    exact hsch (cellSchur_eq_of_chi_eq hCc hCc' (hCs.trans hCs'.symm) h.symm)
  -- one class
  have hchi : chi hCc' = chi hCc := by
    have hL : lastLetter hCc' = lastLetter hCc := Subtype.ext (hCs'.trans hCs.symm)
    simp only [chi, hL, hsch]
  have hdiffer : ¬ ∀ k ≤ s, wordX C' k = wordX C k ∧ wordY C' k = wordY C k := by
    intro hall
    have hbl : l + s < d := by
      by_contra hbd
      have hdk : d - l ≤ s := by omega
      refine hdne ?_
      have h1 := hC.wordX_eq _ hdk
      have h2 := hC.wordY_eq _ hdk
      have h3 := hC'.wordX_eq _ hdk
      have h4 := hC'.wordY_eq _ hdk
      rw [show l + (d - l) = d by omega] at h1 h2 h3 h4
      exact ⟨by rw [← h3, ← h1, (hall _ hdk).1], by rw [← h4, ← h2, (hall _ hdk).2]⟩
    have := Nat.le_findGreatest (P := IsCut A) (n := d - 1) (m := l + s) (by omega) hC.cut_right
    omega
  set E := rotate C with hE
  set E' := rotate C' with hE'
  have hEc : IsConnectedSkew E := isConnectedSkew_rotate hCc
  have hEc' : IsConnectedSkew E' := isConnectedSkew_rotate hCc'
  have hEs : span E = s := span_rotate.trans hCs
  have hEs' : span E' = s := span_rotate.trans hCs'
  have hEne : ¬ IsTranslate E E' := by
    intro ht
    refine hdiffer fun k hk => ?_
    have hsame : ∀ j ≤ s, wordX E' j = wordX E j ∧ wordY E' j = wordY E j := fun j hj =>
      words_of_isTranslate hEc ht (hEs ▸ hj)
    have h := hsame (s - k) (by omega)
    rw [hE, hE', wordX_rotate hCc' (by omega), wordX_rotate hCc (by omega),
      wordY_rotate hCc' (by omega), wordY_rotate hCc (by omega), hCs, hCs',
      show s - (s - k) = k by omega] at h
    exact ⟨h.2, h.1⟩
  obtain ⟨k, hk1, hks, -, -, hku, a0, ha0, hd0', -⟩ :=
    ih s (by omega) hEc hEc' hEs hEs' hEne
  have hkne : uA hEc k ≠ uA hEc' k := fun h => hd0' (by rw [h, sub_self, dh_zero])
  have hschE : cellSchur E = cellSchur E' := by
    rw [hE, hE', cellSchur_rotate, cellSchur_rotate, hsch]
  obtain ⟨hwin, -, hcut1, -, hcut2⟩ := hW E E' hEc hEc' hschE k (by omega) hku hkne
  rw [hEs] at hwin hcut1 hcut2
  set Δ : PowerSeries HField := uS hEc - uS hEc' with hΔ
  have hΔc : ∀ i, coeff i Δ = uA hEc i - uA hEc' i := fun i => by
    simp only [hΔ, uS, map_sub, PowerSeries.coeff_mk]
  have hΔS : ∀ a : ℕ+, s - k < a → dS a Δ = 0 := by
    intro a ha
    ext i
    simp only [dS, PowerSeries.coeff_mk, map_zero, hΔc]
    exact dh_class_diff hEc hEc' hEs hEs' (fun i hi h => hwin i hi (Or.inr h)) hcut1 hcut2 hku
      a ha i
  have hΔlow : ∀ i < k, coeff i Δ = 0 := fun i hi => by rw [hΔc, hku i hi, sub_self]
  set B' := coeff (l + s) (hS * uS hP * Δ) with hB'
  have hdiff : -(coeff (l + s) (hS * uS hP * uS (isConnectedSkew_rotate hC'.connected))
        / chi hC'.connected)
      - -(coeff (l + s) (hS * uS hP * uS (isConnectedSkew_rotate hC.connected))
        / chi hC.connected) = B' / chi hCc := by
    rw [show chi hC'.connected = chi hCc from hchi, hB', hΔ, mul_sub, map_sub, sub_div]
    change -(coeff (l + s) (hS * uS hP * uS hEc') / chi hCc)
      - -(coeff (l + s) (hS * uS hP * uS hEc) / chi hCc) = _
    ring
  rw [hdiff]
  have hBd : ∀ a : ℕ+, s - k < a → l ≤ a → (a : ℕ) ≤ l + s →
      dh a B' = coeff (l + s - a) (uS hP * Δ) := by
    intro a h1 h2 h3
    rw [hB', dh_coeff_hS_mul a (dS_uS_eq_zero hP (by omega)) (hΔS a h1), ite_eq_left h3]
  have hPΔ : ∀ n ≤ k, coeff n (uS hP * Δ) = coeff n Δ := by
    intro n hn
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.constantCoeff_mk,
        uA_zero, one_mul]
    · intro p hp hpne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have : p.2 < k := by
        have : p.1 ≠ 0 := fun h => hpne (Prod.ext h (show p.2 = n by omega))
        omega
      rw [hΔlow _ this, mul_zero]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)) h
  have hΔk : coeff k Δ ≠ 0 := by rw [hΔc]; exact sub_ne_zero.mpr hkne
  set a1 : ℕ+ := ⟨l + s - k, by omega⟩ with ha1
  have hB1 : dh a1 B' = coeff k Δ := by
    rw [hBd a1 (by change s - k < l + s - k; omega) (by change l ≤ l + s - k; omega)
      (by change l + s - k ≤ l + s; omega)]
    change coeff (l + s - (l + s - k)) (uS hP * Δ) = _
    rw [show l + s - (l + s - k) = k by omega, hPΔ k le_rfl]
  have hne' := chi_ne_zero hCc
  rcases lt_trichotomy k l with hkl | hkl | hkl
  · -- the numerator has the higher letter
    refine ⟨a1, by change l < l + s - k; omega, ?_⟩
    have h0 : dh a1 (chi hCc) = 0 := by
      rw [dh_chi hCc (by change span C ≤ l + s - k; omega),
        ite_eq_right (show ¬ (a1 : ℕ) = span C by change ¬ l + s - k = span C; omega)]
    rw [dh_quot a1 hne', hB1, h0, mul_zero, sub_zero, pow_two, mul_div_mul_right _ _ hne']
    exact div_ne_zero hΔk hne'
  · -- the intrinsic lag meets the opening
    set as : ℕ+ := ⟨s, hs⟩ with has
    have h1 : dh as (chi hCc) = 1 := by
      rw [dh_chi hCc (by change span C ≤ s; omega),
        ite_eq_left (show (as : ℕ) = span C from hCs.symm)]
    have e : as = a1 := PNat.coe_injective (by change s = l + s - k; omega)
    have h2 : dh as B' = coeff k Δ := by rw [e]; exact hB1
    by_cases hcancel : coeff k Δ * chi hCc - B' = 0
    swap
    · refine ⟨as, by change l < s; omega, ?_⟩
      rw [dh_quot as hne', h1, h2, mul_one]
      exact div_ne_zero hcancel (pow_ne_zero 2 hne')
    · exfalso
      subst hkl
      refine no_cancellation hP hCc hCc' hl1 hPs hCs hCs' hsch a0 ha0 ?_ ?_
      · intro h0
        refine hd0' ?_
        rw [← neg_sub, dh_neg, h0, neg_zero]
      · have e : B' = coeff (l + s) (hS * uS hP * uS hEc)
            - coeff (l + s) (hS * uS hP * uS hEc') := by
          rw [hB', hΔ, mul_sub, map_sub]
        have h0 := sub_eq_zero.mp hcancel
        rw [hΔc] at h0
        rw [h0.symm] at e
        exact e.symm
  · -- a pole in `h_s`
    set as : ℕ+ := ⟨s, hs⟩ with has
    refine ⟨as, by change l < s; omega, ?_⟩
    have h1 : dh as (chi hCc) = 1 := by
      rw [dh_chi hCc (by change span C ≤ s; omega),
        ite_eq_left (show (as : ℕ) = span C from hCs.symm)]
    have h2 : dh as B' = 0 := by
      rw [hBd as (by change s - k < s; omega) (by change l ≤ s; omega)
        (by change s ≤ l + s; omega)]
      change coeff (l + s - s) (uS hP * Δ) = 0
      rw [Nat.add_sub_cancel, hPΔ l hkl.le, hΔlow l hkl]
    have hB0 : B' ≠ 0 := fun h => hΔk (by rw [← hB1, h, dh_zero])
    rw [dh_quot as hne', h1, h2, zero_mul, zero_sub, mul_one]
    exact div_ne_zero (neg_ne_zero.mpr hB0) (pow_ne_zero 2 hne')

end SkewExistenceAyb
