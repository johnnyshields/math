/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.WordData
import SkewExistenceAyb.Reach.Alignment

/-!
# The individual entry in the smallest domain

`shields-2026-skew-existence-ayb.tex`, `subsec:full-domains`: the domains are the word and the
intrinsic words of the positive items of width larger than `g`, recursively, and `c(x,j)` is the
entry of the smallest domain containing the interval.

* `domEntry`: that entry.
* `domEntry_large`: it vanishes at reaches larger than `g`, with items of any width.
* `domEntry_opening`, `domEntry_closing`, `domEntry_item`, `domEntry_short`.
* `domEntry_rotate`: the turned word has the reflected entries.
* `reading_of_domains`: `P(g)` for these entries, from the two transfer equations for them.

The transfer equations for these entries are hypotheses here: two placements of a test may be
read in different domains.
-/

namespace SkewExistenceAyb.FullDiagonal

open Finset SkewExistenceAyb SkewGluing SkewRestorationClock SkewRestorationClock.Words Matrix

/-! ## Words determine the kernel -/

/-- The individual kernel depends only on the closed words. -/
theorem cM_congr {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') {l : ℕ}
    (hl : span D = l) (hl' : span D' = l)
    (hw : ∀ k ≤ l, wordX D k = wordX D' k ∧ wordY D k = wordY D' k) :
    cM hD hl = cM hD' hl' := by
  have u : uA hD = uA hD' := uA_congr hD hD' (hl.trans hl'.symm) fun k hk =>
    ⟨(hw k (hl ▸ hk)).1.symm, (hw k (hl ▸ hk)).2.symm⟩
  have urot : uA (isConnectedSkew_rotate hD) = uA (isConnectedSkew_rotate hD') := by
    refine uA_congr _ _ (span_rotate.trans (hl.trans (hl'.symm.trans span_rotate.symm)))
      fun k hk => ?_
    have hk' : k ≤ l := by rw [span_rotate, hl] at hk; exact hk
    rw [wordX_rotate hD (hl.symm ▸ hk'), wordX_rotate hD' (hl'.symm ▸ hk'),
      wordY_rotate hD (hl.symm ▸ hk'), wordY_rotate hD' (hl'.symm ▸ hk'), hl, hl']
    exact ⟨by rw [(hw _ (Nat.sub_le _ _)).2], by rw [(hw _ (Nat.sub_le _ _)).1]⟩
  have bX : boundaryX D = boundaryX D' := by
    unfold boundaryX
    rw [hl, hl']
    refine filter_congr fun k hk => ?_
    rw [mem_range] at hk
    rw [(hw k (by omega)).1]
  have bY : boundaryY D = boundaryY D' := by
    unfold boundaryY
    rw [hl, hl']
    refine filter_congr fun k hk => ?_
    rw [mem_range] at hk
    rw [(hw k (by omega)).2]
  have L : lM hD hl = lM hD' hl' := by
    refine IsProperInv.unique (isProperInv_lM hD hl) ?_
    have P := isProperInv_lM hD' hl'
    exact ⟨by rw [bX, bY]; exact P.support, by rw [bY]; exact P.left, by rw [bX]; exact P.right⟩
  rw [cM_eq hD hl, cM_eq hD' hl']
  unfold uS
  rw [u, urot, L]

/-! ## The wide items -/

/-- `[a, a+l]` is a proper positive item of width larger than `g` containing `[x, j]`. -/
def Wide (A : Diagram) (g x j a l : ℕ) : Prop :=
  IsPositiveItem (wordX A) (wordY A) a (a + l) ∧ a + l < span A ∧ g < l ∧ a ≤ x ∧ j ≤ a + l

/-- A nonempty interval lies in at most one positive item. -/
theorem item_unique {A : Diagram} {a l a' l' x j : ℕ}
    (h : IsPositiveItem (wordX A) (wordY A) a (a + l))
    (h' : IsPositiveItem (wordX A) (wordY A) a' (a' + l')) (hxj : x < j) (ha : a ≤ x)
    (hj : j ≤ a + l) (ha' : a' ≤ x) (hj' : j ≤ a' + l') : a = a' ∧ l = l' := by
  have key : ∀ {a l a' l' : ℕ}, IsPositiveItem (wordX A) (wordY A) a (a + l) →
      IsPositiveItem (wordX A) (wordY A) a' (a' + l') → a ≤ x → j ≤ a + l → a' ≤ x →
      j ≤ a' + l' → a' ≤ a ∧ a' + l' ≤ a + l := by
    intro a l a' l' h h' ha hj ha' hj'
    have h1 := h.one_le
    have h1' := h'.one_le
    constructor
    · by_contra c
      have := h.above (a' - 1) (by omega) (by omega)
      have := h'.cut
      omega
    · by_contra c
      have := h'.above (a + l) (by omega) (by omega)
      have := h.ret
      omega
  have u := key h h' ha hj ha' hj'
  have w := key h' h ha' hj' ha hj
  omega

theorem exists_itemWord {A : Diagram} (hA : IsConnectedSkew A) {a l : ℕ}
    (h : IsPositiveItem (wordX A) (wordY A) a (a + l)) (hb : a + l < span A) :
    ∃ D, ItemOf A a l D := by
  obtain ⟨D, hD⟩ := exists_itemOf hA h hb
  have e : a + l - a = l := by omega
  rw [e] at hD
  exact ⟨D, hD⟩

/-- The intrinsic word of an item. -/
noncomputable def itemWord {A : Diagram} (hA : IsConnectedSkew A) {a l : ℕ}
    (h : IsPositiveItem (wordX A) (wordY A) a (a + l)) (hb : a + l < span A) : Diagram :=
  Classical.choose (exists_itemWord hA h hb)

theorem itemWord_spec {A : Diagram} (hA : IsConnectedSkew A) {a l : ℕ}
    (h : IsPositiveItem (wordX A) (wordY A) a (a + l)) (hb : a + l < span A) :
    ItemOf A a l (itemWord hA h hb) :=
  Classical.choose_spec (exists_itemWord hA h hb)

/-- **The individual entry `c(x,j)` in the smallest domain**: the entry of the intrinsic word of
the item of width larger than `g` containing the interval, recursively, and of the word itself
when there is none. -/
noncomputable def domEntry (g : ℕ) (A : Diagram) (hA : IsConnectedSkew A) (x j : ℕ) : HField := by
  classical
  exact if h : ∃ al : ℕ × ℕ, Wide A g x j al.1 al.2 then
    let w := Classical.choose_spec h
    domEntry g (itemWord hA w.1 w.2.1) (itemWord_spec hA w.1 w.2.1).connected
      (x - (Classical.choose h).1) (j - (Classical.choose h).1)
  else SkewExistenceAyb.ent (cM hA rfl) x (span A - j)
termination_by span A
decreasing_by
  have w := Classical.choose_spec h
  rw [(itemWord_spec hA w.1 w.2.1).span_eq]
  have := w.1.one_le
  have := w.2.1
  omega

variable {g : ℕ} {A : Diagram}

/-- **The entry is that of the item**, for a wide item containing the interval. -/
theorem domEntry_item (hA : IsConnectedSkew A) {x j a l : ℕ} (hxj : x < j)
    (w : Wide A g x j a l) :
    domEntry g A hA x j
      = domEntry g (itemWord hA w.1 w.2.1) (itemWord_spec hA w.1 w.2.1).connected (x - a)
        (j - a) := by
  classical
  have h : ∃ al : ℕ × ℕ, Wide A g x j al.1 al.2 := ⟨(a, l), w⟩
  rw [domEntry, dite_eq_left h]
  have w' := Classical.choose_spec h
  have e := item_unique w'.1 w.1 hxj w'.2.2.2.1 w'.2.2.2.2 w.2.2.2.1 w.2.2.2.2
  have pair : Classical.choose h = (a, l) := Prod.ext e.1 e.2
  have key : ∀ (al : ℕ × ℕ) (w1 : IsPositiveItem (wordX A) (wordY A) al.1 (al.1 + al.2))
      (w2 : al.1 + al.2 < span A), al = (a, l) →
      domEntry g (itemWord hA w1 w2) (itemWord_spec hA w1 w2).connected (x - al.1) (j - al.1)
        = domEntry g (itemWord hA w.1 w.2.1) (itemWord_spec hA w.1 w.2.1).connected (x - a)
          (j - a) := by
    rintro al w1 w2 rfl
    rfl
  exact key _ w'.1 w'.2.1 pair

/-- Without a wide item around the interval the entry is that of the word. -/
theorem domEntry_root (hA : IsConnectedSkew A) {x j N : ℕ} (hN : span A = N)
    (h : ∀ a l, ¬Wide A g x j a l) :
    domEntry g A hA x j = SkewExistenceAyb.ent (cM hA hN) x (N - j) := by
  classical
  subst hN
  rw [domEntry, dite_eq_right fun ⟨al, c⟩ => h al.1 al.2 c]

/-- Without items wider than `g` the entry is that of the word. -/
theorem domEntry_short (hA : IsConnectedSkew A) {x j N : ℕ} (hN : span A = N)
    (short : ShortItems A g) :
    domEntry g A hA x j = SkewExistenceAyb.ent (cM hA hN) x (N - j) :=
  domEntry_root hA hN fun a l w => by
    have := short a (a + l) w.1 w.2.1
    have := w.2.2.1
    omega

/-- The entry vanishes at the opening column. -/
theorem domEntry_opening (hA : IsConnectedSkew A) (j : ℕ) : domEntry g A hA 0 j = 0 := by
  rw [domEntry_root hA rfl fun a l w => by
    have := w.1.one_le
    have := w.2.2.2.1
    omega]
  exact ent_cM_row_zero hA rfl _

/-- The entry vanishes at the closing column. -/
theorem domEntry_closing (hA : IsConnectedSkew A) (x : ℕ) : domEntry g A hA x (span A) = 0 := by
  rw [domEntry_root hA rfl fun a l w => by
    have := w.2.1
    have := w.2.2.2.2
    omega, Nat.sub_self]
  exact ent_cM_col_zero hA rfl _

/-- **The entries of reach larger than `g` vanish**, with items of any width. -/
theorem domEntry_large (hA : IsConnectedSkew A) {x j : ℕ} (hj : j ≤ span A) (hxj : g + x < j) :
    domEntry g A hA x j = 0 := by
  obtain ⟨N, hN⟩ : ∃ N, span A = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing A x j with
  | _ N ih =>
    by_cases h : ∃ al : ℕ × ℕ, Wide A g x j al.1 al.2
    · obtain ⟨⟨a, l⟩, w⟩ := h
      have spec := itemWord_spec hA w.1 w.2.1
      have := w.1.one_le
      have := w.2.1
      have := w.2.2.2.1
      have := w.2.2.2.2
      rw [domEntry_item hA (by omega) w]
      exact ih l (by omega) spec.connected (by rw [spec.span_eq]; omega) (by omega) spec.span_eq
    rw [domEntry_root hA rfl fun a l w => h ⟨(a, l), w⟩]
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact ent_cM_row_zero hA rfl _
    rcases eq_or_lt_of_le hj with e | e
    · rw [e, Nat.sub_self]
      exact ent_cM_col_zero hA rfl _
    by_contra c
    obtain ⟨a, b, ha, hb, item, hbs⟩ :=
      exists_item_of_cM_ne_zero hA rfl (u := x) (v := j) hx (by omega) e c
    have hab : a + (b - a) = b := by omega
    exact h ⟨(a, b - a), by rwa [hab], by omega, by omega, ha, by omega⟩

/-- The entries depend only on the closed words. -/
theorem domEntry_congr {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') {l : ℕ}
    (hl : span D = l) (hl' : span D' = l)
    (hw : ∀ k ≤ l, wordX D k = wordX D' k ∧ wordY D k = wordY D' k) {x j : ℕ} (hxj : x < j) :
    domEntry g D hD x j = domEntry g D' hD' x j := by
  induction l using Nat.strong_induction_on generalizing D D' x j with
  | _ l ih =>
    have height : ∀ k ≤ l, wordHeight (wordX D) (wordY D) k = wordHeight (wordX D') (wordY D') k :=
      fun k hk => sum_congr rfl fun i hi => by
        rw [mem_range] at hi
        rw [(hw i (by omega)).1, (hw i (by omega)).2]
    have item : ∀ a b, b < l → (IsPositiveItem (wordX D) (wordY D) a b ↔
        IsPositiveItem (wordX D') (wordY D') a b) := by
      intro a b hb
      constructor
      · intro c
        have := c.lt
        exact ⟨c.one_le, c.lt, (height _ (by omega)).symm.trans c.cut,
          (height _ (by omega)).symm.trans c.ret,
          fun k h1 h2 => (height k (by omega)) ▸ c.above k h1 h2⟩
      · intro c
        have := c.lt
        exact ⟨c.one_le, c.lt, (height _ (by omega)).trans c.cut,
          (height _ (by omega)).trans c.ret,
          fun k h1 h2 => (height k (by omega)).symm ▸ c.above k h1 h2⟩
    by_cases h : ∃ al : ℕ × ℕ, Wide D g x j al.1 al.2
    · obtain ⟨⟨a, m⟩, w⟩ := h
      have am : a + m < l := hl ▸ w.2.1
      have w' : Wide D' g x j a m :=
        ⟨(item _ _ am).1 w.1, by omega, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩
      have spec := itemWord_spec hD w.1 w.2.1
      have spec' := itemWord_spec hD' w'.1 w'.2.1
      have := w.1.one_le
      have := w.2.2.2.1
      rw [domEntry_item hD hxj w, domEntry_item hD' hxj w']
      refine ih m (by omega) spec.connected spec'.connected spec.span_eq spec'.span_eq
        (fun k hk => ?_) (by omega)
      rw [spec.wordX_eq k hk, spec'.wordX_eq k hk, spec.wordY_eq k hk, spec'.wordY_eq k hk]
      exact hw (a + k) (by omega)
    have h' : ∀ a m, ¬Wide D' g x j a m := fun a m w => h ⟨(a, m), by
      have am : a + m < l := hl' ▸ w.2.1
      exact ⟨(item _ _ am).2 w.1, by omega, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩⟩
    rw [domEntry_root hD hl fun a m w => h ⟨(a, m), w⟩, domEntry_root hD' hl' h',
      cM_congr hD hD' hl hl' hw]

/-- A wide item of the word, turned. -/
theorem Wide.turn (hA : IsConnectedSkew A) {x j a l N : ℕ} (hN : span A = N)
    (w : Wide A g x j a l) : Wide (rotate A) g (N - j) (N - x) (N - (a + l)) l := by
  have spec := itemWord_spec hA w.1 w.2.1
  have t := spec.turn hA hN
  have h1 := w.1.one_le
  have h2 := w.2.1
  have h3 := w.2.2.1
  have h4 := w.2.2.2.1
  have h5 := w.2.2.2.2
  have hsp : span (rotate A) = N := span_rotate.trans hN
  refine ⟨⟨t.one_le, by omega, t.cut_left.2, t.cut_right.2, fun k k1 k2 => ?_⟩, by omega, h3,
    by omega, by omega⟩
  have hk : k < span A := by omega
  change 1 < heightB (rotate A) k
  rw [heightB_rotate_eq hA hk, hN]
  exact w.1.above (N - 1 - k) (by omega) (by omega)

/-- **The turned word has the reflected entries.** -/
theorem domEntry_rotate (hA : IsConnectedSkew A) {x j N : ℕ} (hN : span A = N) (hxj : x < j)
    (hj : j ≤ N) :
    domEntry g (rotate A) (isConnectedSkew_rotate hA) (N - j) (N - x) = domEntry g A hA x j := by
  have hsp : span (rotate A) = N := span_rotate.trans hN
  induction N using Nat.strong_induction_on generalizing A x j with
  | _ N ih =>
    by_cases h : ∃ al : ℕ × ℕ, Wide A g x j al.1 al.2
    · obtain ⟨⟨a, l⟩, w⟩ := h
      have w' := w.turn hA hN
      have spec := itemWord_spec hA w.1 w.2.1
      have spec' := itemWord_spec (isConnectedSkew_rotate hA) w'.1 w'.2.1
      have turned := spec.turn hA hN
      have h1 := w.1.one_le
      have h2 := w.2.1
      have h4 := w.2.2.2.1
      have h5 := w.2.2.2.2
      rw [domEntry_item hA hxj w,
        domEntry_item (isConnectedSkew_rotate hA) (by omega) w']
      have srot : span (rotate (itemWord hA w.1 w.2.1)) = l := span_rotate.trans spec.span_eq
      rw [domEntry_congr (g := g) spec'.connected (isConnectedSkew_rotate spec.connected)
        spec'.span_eq srot (fun k hk => by
          rw [spec'.wordX_eq k hk, spec'.wordY_eq k hk, turned.wordX_eq k hk, turned.wordY_eq k hk]
          exact ⟨rfl, rfl⟩) (by omega),
        show N - j - (N - (a + l)) = l - (j - a) by omega,
        show N - x - (N - (a + l)) = l - (x - a) by omega]
      exact ih l (by omega) spec.connected spec.span_eq (by omega) (by omega) srot
    have h' : ∀ a l, ¬Wide (rotate A) g (N - j) (N - x) a l := by
      intro a l w
      have w2 := w.turn (isConnectedSkew_rotate hA) hsp
      have e : rotate (rotate A) = A := SkewGluing.rotate_rotate
      rw [e, show N - (N - x) = x by omega, show N - (N - j) = j by omega] at w2
      exact h ⟨(_, _), w2⟩
    rw [domEntry_root (isConnectedSkew_rotate hA) hsp h',
      domEntry_root hA hN fun a l w => h ⟨(a, l), w⟩, cM_rotate hA hN hsp,
      show N - (N - x) = x by omega]
    exact SkewExistenceAyb.Placements.ent_transpose _ _ _

/-! ## The reading argument on these entries -/

/-- `c(y, y + T)` as a function of an actual position, zero off the word. -/
noncomputable def domC (g N : ℕ) (A : Diagram) (hA : IsConnectedSkew A) (T : ℕ) (y : ℤ) :
    HField :=
  if 0 ≤ y ∧ y + T ≤ N then domEntry g A hA y.toNat (y.toNat + T) else 0

/-- The turned entries are those of the turned word. -/
theorem turn_domC (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N) {T : ℕ} (hT : 0 < T)
    (y : ℤ) :
    turn N (domC g N A hA) T y = domC g N (rotate A) (isConnectedSkew_rotate hA) T y := by
  unfold turn domC
  by_cases c : 0 ≤ y ∧ y + T ≤ N
  · rw [ite_eq_left (show 0 ≤ (N : ℤ) - y - T ∧ (N : ℤ) - y - T + T ≤ N by omega),
      ite_eq_left c, ← domEntry_rotate hA hN (x := ((N : ℤ) - y - T).toNat)
        (j := ((N : ℤ) - y - T).toNat + T) (by omega) (by omega),
      show N - (((N : ℤ) - y - T).toNat + T) = y.toNat by omega,
      show N - ((N : ℤ) - y - T).toNat = y.toNat + T by omega]
  · rw [ite_eq_right (show ¬(0 ≤ (N : ℤ) - y - T ∧ (N : ℤ) - y - T + T ≤ N) by omega),
      ite_eq_right c]

/-- **`P(g)` for the smallest-domain entries**, items of any width: from the two transfer
equations of the word and of the turned word, the placement lemma, the relation at `H = 0` and the
growth chain. -/
theorem reading_of_domains {d g H N : ℕ} [NeZero d] [NeZero g] (hA : IsConnectedSkew A)
    (hN : span A = N) {F : ℕ → ZMod g → HField} (hdg : d ∣ g) (B : ZMod d → HField) (hHd : H < d)
    (hF0 : ∀ z, F 0 z = B (ZMod.castHom hdg (ZMod d) z))
    (hodd : ∀ i, B (-H - i) = -B i) (hblank : ∀ k ≤ H, B (-(k : ZMod d)) = 0)
    (hper : ∀ s, (∀ j, B (j + s) = B j) → s = 0)
    (hF : ∀ s < g, ∀ z : ZMod g, F s ((s : ZMod g) - H - z) = -F s z) (hNg : (N : ZMod g) = 0)
    (E : Window hdg H N F (domC g N A hA))
    (E' : Window hdg H N F (domC g N (rotate A) (isConnectedSkew_rotate hA)))
    (hmove : ∀ T y, 1 ≤ T → T ≤ g → Valid N T y → ∃ z, Inner g N T z ∧
      (z : ZMod g) = (y : ZMod g) ∧ domC g N A hA T z = domC g N A hA T y)
    (hmirror : ∀ T y, 1 ≤ T → T ≤ g → Valid N T y → ∃ z, Mirror g N T z ∧
      (z : ZMod g) = (y : ZMod g) ∧ domC g N A hA T z = domC g N A hA T y)
    (idem : H = 0 → ∀ T, 1 ≤ T → T ≤ g →
      (∀ T', T < T' → T' ≤ g → Same hdg N (domC g N A hA) T') →
      ∀ y y' : ℤ, Inner g N T y → Inner g N T y' → (y : ZMod g) = (y' : ZMod g) →
        ZMod.castHom hdg (ZMod d) (y : ZMod g) ≠ 0 →
        ZMod.castHom hdg (ZMod d) (y : ZMod g) + T ≠ 0 →
        (B (ZMod.castHom hdg (ZMod d) (y : ZMod g))
          + B (ZMod.castHom hdg (ZMod d) (y : ZMod g) + T))
            * (domC g N A hA T y - domC g N A hA T y') = 0)
    (n : ℕ) (δ : ℕ → ℕ) (δ0 : δ 0 = d) (δn : δ n = g) (hδ : ∀ i ≤ n, δ i ∣ g)
    (step : ∀ i < n, δ i ∣ δ (i + 1))
    (per : ∀ i (hi : i < n), ∀ s < δ i, ∀ z w : ZMod g,
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0 →
      (s ≠ H ∨ ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0) → F s (z + w) = F s z)
    (grow : ∀ i (hi : i < n), ∀ w : ZMod g, ZMod.castHom (hδ i hi.le) (ZMod (δ i)) w = 0 →
      (∀ s, 0 < s → s < δ i → ∀ z : ZMod g,
        (ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0 ∨ s ≠ H) → F s (z + w) = F s z) →
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0) :
    ∀ T, 1 ≤ T → T ≤ g → Same (dvd_refl g) N (domC g N A hA) T := by
  have turned : ∀ T, 0 < T → ∀ y, turn N (domC g N A hA) T y
      = domC g N (rotate A) (isConnectedSkew_rotate hA) T y :=
    fun T hT y => turn_domC hA hN hT y
  have Et : Window hdg H N F (turn N (domC g N A hA)) := by
    constructor
    · intro T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT
      have := E'.difference T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT
      have e1 : wsum1 F (turn N (domC g N A hA)) T y y' s
          = wsum1 F (domC g N (rotate A) (isConnectedSkew_rotate hA)) T y y' s :=
        sum_congr rfl fun u _ => by
          rw [turned (T + u) (by omega), turned (T + u) (by omega)]
      have e2 : wsum2 H F (turn N (domC g N A hA)) T y y' s
          = wsum2 H F (domC g N (rotate A) (isConnectedSkew_rotate hA)) T y y' s :=
        sum_congr rfl fun u _ => by
          rw [turned (T + u) (by omega), turned (T + u) (by omega)]
      rwa [e1, e2]
    · intro T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT higher
      have e1 : wsum1 F (turn N (domC g N A hA)) T y y' s
          = wsum1 F (domC g N (rotate A) (isConnectedSkew_rotate hA)) T y y' s :=
        sum_congr rfl fun u _ => by
          rw [turned (T + u) (by omega), turned (T + u) (by omega)]
      rw [e1]
      refine E'.contact T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT fun T' t1 t2 a b va vb ab p => ?_
      have := higher T' t1 t2 a b va vb ab p
      rwa [turned T' (by omega), turned T' (by omega)] at this
  exact wzero_off_g hdg B hHd hF0 hodd hblank hper hF hNg E Et hmove hmirror idem n δ δ0 δn hδ
    step per grow

end SkewExistenceAyb.FullDiagonal
