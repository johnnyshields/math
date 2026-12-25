/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.OwnerSquare
import SkewExistenceAyb.Slab.HolderGauge
import SkewExistenceAyb.FullDiagonal.DomainEntry
import SkewExistenceAyb.Induction.Heights

/-!
# `lem:holder-price`

The three items of the lemma.  The normalized entries `[X']` with `[X](u, v) = [X'](T u, T v)`
enter as data: `Strips` for the price strips `eq:price-strips`, `Grid` for a visible triangle on
both `b`-axes.  The owner `F` of the item at `a` and the exact width are hypotheses, as are the
normalized data on the turned heading; the owner at `z₀ = N - a - H` of the turn, its extreme,
the lag and the distinctness of the monics of two owners are derived.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff constantCoeff)
open SkewExistenceAyb.Induction (IsLag)

/-! ### Items and their turns -/

/-- The half-turns of a coequal pair. -/
theorem halfTurn {F G : Diagram} {N : ℕ} (h : Coequal F G N) :
    Coequal (rotate F) (rotate G) N :=
  ⟨isConnectedSkew_rotate h.left, isConnectedSkew_rotate h.right,
    (cellSchur_rotate F).trans (h.schur.trans (cellSchur_rotate G).symm), h.span_leftT⟩

/-- The monic depends only on the span and the letters. -/
theorem chi_of_words {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (s : span A = span B) (w : ∀ k ≤ span A, wordX B k = wordX A k ∧ wordY B k = wordY A k) :
    chi hA = chi hB := by
  rw [← vA_span hA, ← vA_span hB, ← s]
  unfold vA
  rw [uA_congr hA hB s w]

/-- A positive item turns into a positive item. -/
theorem exists_turned_item {A D : Diagram} (hA : IsConnectedSkew A) {N x H : ℕ}
    (hN : span A = N) (I : ItemOf A x H D) (H0 : 0 < H) :
    ∃ D', ItemOf (rotate A) (N - x - H) H D' := by
  have x1 := I.one_le
  have room : x + H < N := hN ▸ I.lt_span
  have hr : span (rotate A) = N := span_rotate.trans hN
  have rot : ∀ k < N, heightB (rotate A) k = heightB A (N - 1 - k) := fun k hk =>
    heightB_rotate hA hN hk
  have up : ∀ k < H, 1 < heightB A (x + k) := by
    intro k hk
    have cwD := closedWord_wordX_wordY I.connected
    have pos := cwD.height_pos k (by rw [I.span_eq]; exact hk)
    have cut : heightB A (x - 1) = 1 := I.cut_left.2
    have e : heightB A (x + k) = heightB A (x - 1) + wordHeight (wordX D) (wordY D) k := by
      unfold heightB wordHeight
      rw [show x + k + 1 = (x - 1 + 1) + (k + 1) by omega, sum_range_add]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [I.wordX_eq i (by omega), I.wordY_eq i (by omega), show x - 1 + 1 + i = x + i by omega]
    omega
  have item : IsPositiveItem (wordX (rotate A)) (wordY (rotate A)) (N - x - H) (N - x) := by
    refine ⟨by omega, by omega, ?_, ?_, fun k k1 k2 => ?_⟩
    · change heightB (rotate A) (N - x - H - 1) = 1
      rw [rot _ (by omega), show N - 1 - (N - x - H - 1) = x + H by omega]
      exact I.cut_right.2
    · change heightB (rotate A) (N - x) = 1
      rw [rot _ (by omega), show N - 1 - (N - x) = x - 1 by omega]
      exact I.cut_left.2
    · change 1 < heightB (rotate A) k
      rw [rot k (by omega), show N - 1 - k = x + (N - 1 - k - x) by omega]
      exact up _ (by omega)
  obtain ⟨E, hE⟩ := exists_itemOf (isConnectedSkew_rotate hA) item (by rw [hr]; omega)
  exact ⟨E, by rwa [show N - x - (N - x - H) = H by omega] at hE⟩

/-- An item of the turn comes from an item. -/
theorem exists_item_of_turned {A D : Diagram} (hA : IsConnectedSkew A) {N x H : ℕ}
    (hN : span A = N) (room : x + H < N) (I : ItemOf (rotate A) (N - x - H) H D) (H0 : 0 < H) :
    ∃ D', ItemOf A x H D' := by
  have z1 := I.one_le
  have lt : N - x - H + H < N := by
    have := I.lt_span
    rwa [span_rotate, hN] at this
  have item : IsPositiveItem (wordX (rotate A)) (wordY (rotate A)) (N - x - H) (N - x) := by
    have cwD := closedWord_wordX_wordY I.connected
    refine ⟨z1, by omega, I.cut_left.2, ?_, fun k k1 k2 => ?_⟩
    · have := I.cut_right.2
      rwa [show N - x - H + H = N - x by omega] at this
    · have pos := cwD.height_pos (k - (N - x - H)) (by rw [I.span_eq]; omega)
      have cut : heightB (rotate A) (N - x - H - 1) = 1 := I.cut_left.2
      have e : heightB (rotate A) k = heightB (rotate A) (N - x - H - 1)
          + wordHeight (wordX D) (wordY D) (k - (N - x - H)) := by
        unfold heightB wordHeight
        rw [show k + 1 = (N - x - H - 1 + 1) + (k - (N - x - H) + 1) by omega, sum_range_add]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [I.wordX_eq i (by omega), I.wordY_eq i (by omega),
          show N - x - H - 1 + 1 + i = N - x - H + i by omega]
      change 1 < heightB (rotate A) k
      omega
  have back := item_of_rotate hA hN (by omega) item
  rw [show N - (N - x) = x by omega, show N - (N - x - H) = x + H by omega] at back
  obtain ⟨E, hE⟩ := exists_itemOf hA back (by rw [hN]; exact room)
  exact ⟨E, by rwa [show x + H - x = H by omega] at hE⟩

/-- The monic of an item of the turn is that of the item. -/
theorem chi_turned {A D E : Diagram} (hA : IsConnectedSkew A) {N x H : ℕ} (hN : span A = N)
    (I : ItemOf A x H D) (J : ItemOf (rotate A) (N - x - H) H E) :
    chi J.connected = chi I.connected := by
  have room : x + H < N := hN ▸ I.lt_span
  rw [← chi_rotate I.connected]
  refine chi_of_words J.connected (isConnectedSkew_rotate I.connected)
    (by rw [span_rotate, I.span_eq, J.span_eq]) fun k hk => ?_
  rw [J.span_eq] at hk
  have kD : k ≤ span D := by rw [I.span_eq]; exact hk
  rw [wordX_rotate I.connected kD, wordY_rotate I.connected kD, I.span_eq, J.wordX_eq k hk,
    J.wordY_eq k hk, wordX_rotate hA (by omega), wordY_rotate hA (by omega), hN,
    I.wordY_eq _ (by omega), I.wordX_eq _ (by omega),
    show N - (N - x - H + k) = x + (H - k) by omega]
  exact ⟨rfl, rfl⟩

/-! ### The extreme of the holder -/

variable {F G : Diagram} {N : ℕ}

/-- Without an item of `G` on the interval, at the exact width the extreme of `G` vanishes. -/
theorem extreme_right_zero (h : Coequal F G N) {x H : ℕ} (x1 : 1 ≤ x) (H0 : 0 < H)
    (room : x + H < N) (exact_width : ∀ b e, h.Covers x H b e → b = x ∧ e = x + H)
    (none : ∀ E, ¬ItemOf G x H E) : ent (cM h.right h.span_right) x (N - (x + H)) = 0 := by
  by_contra ne
  obtain ⟨a', b', h1, h2, item, hb⟩ := exists_item_of_cM_ne_zero h.right h.span_right
    (u := x) (v := x + H) x1 (by omega) room ne
  have hbN : b' < N := h.span_right ▸ hb
  obtain ⟨c1, c2⟩ := exact_width a' b' ⟨Or.inr item, hbN, h1, h2⟩
  subst c1 c2
  obtain ⟨E, J⟩ := exists_itemOf h.right item hb
  exact none E (by rwa [show a' + H - a' = H by omega] at J)

/-- With two owners an active extreme separates the monics. -/
theorem distinct_of_active (h : Coequal F G N) {x H : ℕ} {D : Diagram} (I : ItemOf F x H D)
    (active : ent h.xM x (N - (x + H)) ≠ 0) (E : Diagram) (J : ItemOf G x H E) :
    chi J.connected ≠ chi I.connected := by
  intro c
  refine active ?_
  rw [h.ent_xM, I.extreme h.left h.span_left, J.extreme h.right h.span_right, c, sub_self]

/-- At the exact width the turned extreme is active with the extreme. -/
theorem active_turned (h : Coequal F G N) {x H : ℕ} {D D' : Diagram} (I : ItemOf F x H D)
    (I' : ItemOf (rotate F) (N - x - H) H D') (H0 : 0 < H)
    (exact_width : ∀ b e, h.Covers x H b e → b = x ∧ e = x + H)
    (active : ent h.xM x (N - (x + H)) ≠ 0) :
    ent (halfTurn h).xM (N - x - H) (N - (N - x - H + H)) ≠ 0 := by
  have x1 := I.one_le
  have room : x + H < N := h.span_left ▸ I.lt_span
  have z1 := I'.one_le
  have ew' := exact_width_rotate h (halfTurn h) room x1 exact_width
  rw [(halfTurn h).ent_xM, I'.extreme (halfTurn h).left (halfTurn h).span_left, sub_neg_eq_add]
  by_cases two : ∃ E, ItemOf G x H E
  · obtain ⟨E, J⟩ := two
    obtain ⟨E', J'⟩ := exists_turned_item h.right h.span_right J H0
    rw [J'.extreme (halfTurn h).right (halfTurn h).span_right, chi_turned h.right h.span_right J J',
      chi_turned h.left h.span_left I I', neg_add_eq_sub, sub_ne_zero, Ne, _root_.inv_inj]
    exact fun c => distinct_of_active h I active E J c.symm
  · rw [extreme_right_zero (halfTurn h) z1 H0 (by omega) ew' fun E J => two
      (exists_item_of_turned h.right h.span_right room J H0), zero_add]
    exact inv_ne_zero (chi_ne_zero _)

/-! ### The normalized data -/

/-- The price strips `eq:price-strips` at `x`: entries `[X']` with `[X](u, v) = [X'](T u, T v)`
on the rows of the holder, vanishing below the total `N - H` and on the two strips. -/
def Strips (x H b : ℕ) (T : PowerSeries HField) (h : Coequal F G N) : Prop :=
  ∃ X' : ℕ → ℕ → HField, (∀ p q, p + q < N - H → X' p q = 0) ∧
    (∀ i, 0 < i → i < b → X' (x + i) (N - H - (x + i)) = 0) ∧
    (∀ i j, j < i → i < b → X' (x + i) (N - H - x - j) = 0) ∧
    ∀ i < b, ∀ c ≤ N, ent h.xM (x + i) c = SkewExistenceAyb.Slab.subst T X' (x + i) c

/-- A normalized visible triangle on both `b`-axes, with `b ∣ x`. -/
def Grid (x H b : ℕ) (T : PowerSeries HField) (h : Coequal F G N) : Prop :=
  b ∣ x ∧ ∃ X' : ℕ → ℕ → HField, (∀ p q, p + q < N - H → X' p q = 0) ∧
    (∀ r ≤ x + (b - 1), ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c) ∧
    ∀ p q, p + q ≤ N → X' p q ≠ 0 → b ∣ p ∧ b ∣ q

theorem Grid.strips {x H b : ℕ} {T : PowerSeries HField} {h : Coequal F G N}
    (g : Grid x H b T h) (bH : b ≤ H) (room : x + H < N) : Strips x H b T h := by
  obtain ⟨bx, X', below, subs, visible⟩ := g
  have off : ∀ i, 0 < i → i < b → ∀ q, x + i + q ≤ N → X' (x + i) q = 0 := by
    intro i i0 ib q hq
    by_contra ne
    have d := (Nat.dvd_add_right bx).1 (visible _ _ hq ne).1
    exact absurd (Nat.le_of_dvd i0 d) (by omega)
  refine ⟨X', below, fun i i0 ib => off i i0 ib _ (by omega), fun i j ji ib => ?_,
    fun i ib c hc => subs (x + i) (by omega) c hc⟩
  exact off i (by omega) ib _ (by omega)

/-- The reading of the holder from the price strips. -/
private theorem exists_reading {x H b : ℕ} {T : PowerSeries HField} {h : Coequal F G N}
    (s : Strips x H b T h) (room : x + H < N) :
    ∃ R : Reading N b H x T F G, R.pair = h ∧ ∀ i < b, ∀ q < N - (x + H),
      ent R.pair.xM (x + i) q = SkewExistenceAyb.Slab.subst T R.X' (x + i) q := by
  obtain ⟨X', below, diag, strip, subs⟩ := s
  refine ⟨⟨h, X', below, room, diag, strip, fun i hi => ?_⟩, rfl,
    fun i hi q hq => subs i hi q (by omega)⟩
  rw [show N - H - x = N - (x + H) by omega]
  exact subs i hi _ (by omega)

/-! ### Item 2 -/

/-- **`lem:holder-price`, item 2.**  At the exact width, with the price strips on both headings
and the four initial inputs through `b - 1` missing `h_H`, the change is trivial below `b`, and
so are both gauges of every owner. -/
theorem holder_price_miss {a H b : ℕ} {T : PowerSeries HField} {D : Diagram}
    (h : Coequal F G N) (I : ItemOf F a H D) (T0 : constantCoeff T = 1) (a0 : 0 < a)
    (az : a < N - a - H) (bH : b ≤ H)
    (exact_width : ∀ b' e, h.Covers a H b' e → b' = a ∧ e = a + H)
    (active : ent h.xM a (N - (a + H)) ≠ 0) (s₁ : Strips a H b T h)
    (s₂ : Strips (N - a - H) H b T (halfTurn h)) (lH : ℕ+) (hlH : (lH : ℕ) = H)
    (miss : ∀ s < b, dh lH (uA h.left s) = 0 ∧ dh lH (uA h.right s) = 0 ∧
      dh lH (uA (halfTurn h).left s) = 0 ∧ dh lH (uA (halfTurn h).right s) = 0) :
    ∀ s, 0 < s → s < b → coeff s T = 0 ∧
      (∀ E (J : ItemOf F a H E), uA J.connected s = uA h.left s) ∧
      (∀ E (J : ItemOf G a H E), uA J.connected s = uA h.right s) ∧
      (∀ E (J : ItemOf (rotate F) (N - a - H) H E), uA J.connected s = uA (halfTurn h).left s) ∧
      (∀ E (J : ItemOf (rotate G) (N - a - H) H E), uA J.connected s = uA (halfTurn h).right s)
        := by
  intro s s0 sb
  have H0 : 0 < H := by omega
  have room : a + H < N := h.span_left ▸ I.lt_span
  -- any two items on one interval have one input
  have same : ∀ {A E E' : Diagram} {x : ℕ} (J : ItemOf A x H E) (J' : ItemOf A x H E'),
      uA J'.connected = uA J.connected := fun J J' =>
    (uA_congr J.connected J'.connected (J.span_eq.trans J'.span_eq.symm) fun k hk => by
      rw [J.span_eq] at hk
      exact ⟨by rw [J.wordX_eq k hk, J'.wordX_eq k hk],
        by rw [J.wordY_eq k hk, J'.wordY_eq k hk]⟩).symm
  obtain ⟨D', J⟩ := exists_turned_item h.left h.span_left I H0
  obtain ⟨R₁, rfl, later₁⟩ := exists_reading s₁ room
  have z1 := J.one_le
  have room₂ : N - a - H + H < N := by omega
  obtain ⟨R₂, e₂, later₂⟩ := exists_reading s₂ room₂
  have turn : chi J.connected = chi I.connected :=
    chi_turned R₁.pair.left R₁.pair.span_left I J
  have p₂ : R₂.pair = (halfTurn R₁.pair) := e₂
  by_cases two : ∃ E, ItemOf G a H E
  · obtain ⟨E, K⟩ := two
    obtain ⟨E', K'⟩ := exists_turned_item R₁.pair.right R₁.pair.span_right K H0
    have active₂ := active_turned R₁.pair I J H0 exact_width active
    rw [← p₂] at active₂
    have turnJ : chi K'.connected = chi K.connected :=
      chi_turned R₁.pair.right R₁.pair.span_right K K'
    obtain ⟨t, u1, u2, u3, u4⟩ := holder_exact_two R₁ R₂ T0 a0 az bH I K J K' turn turnJ
      active active₂ lH hlH miss s s0 sb
    refine ⟨t, fun E₁ J₁ => ?_, fun E₁ J₁ => ?_, fun E₁ J₁ => ?_, fun E₁ J₁ => ?_⟩
    · rw [same I J₁, u1]
    · rw [same K J₁, u2]
    · rw [same J J₁, u3]
    · rw [same K' J₁, u4]
  · have no₁ := extreme_right_zero R₁.pair a0 H0 room exact_width fun E K => two ⟨E, K⟩
    have no₂ : ent (cM R₂.pair.right R₂.pair.span_right) (N - a - H) (N - (N - a - H + H))
        = 0 := by
      refine extreme_right_zero R₂.pair z1 H0 room₂ ?_ fun E K => two
        (exists_item_of_turned R₁.pair.right R₁.pair.span_right room K H0)
      exact exact_width_rotate R₁.pair R₂.pair room a0 exact_width
    obtain ⟨t, u1, u2, -, -⟩ := holder_sole R₁ R₂ T0 a0 az bH rfl I J turn exact_width later₁
      later₂ no₁ no₂ lH hlH (fun s hs => (miss s hs).1) (fun s hs => (miss s hs).2.2.1) s s0 sb
    refine ⟨t, fun E₁ J₁ => ?_, fun E₁ J₁ => absurd ⟨E₁, J₁⟩ two, fun E₁ J₁ => ?_,
      fun E₁ J₁ => absurd (exists_item_of_turned R₁.pair.right R₁.pair.span_right room J₁ H0)
        two⟩
    · rw [same I J₁, u1]
    · rw [same J J₁, u2]

/-! ### Item 3 -/

/-- **`lem:holder-price`, item 3.**  At the exact width, with the whole normalized visible
triangle on both `b`-axes on both headings, the change is trivial below `b` and the owner square
`eq:owner-square` holds, on `F` at `a` and on its turn at `z₀ = N - a - H`.  No condition on
the lag. -/
theorem holder_price_grid {a H b : ℕ} {T : PowerSeries HField} {D : Diagram}
    (h : Coequal F G N) (I : ItemOf F a H D) (T0 : constantCoeff T = 1) (a0 : 0 < a)
    (az : a < N - a - H) (b1 : 1 < b) (bH : b ≤ H)
    (exact_width : ∀ b' e, h.Covers a H b' e → b' = a ∧ e = a + H)
    (active : ent h.xM a (N - (a + H)) ≠ 0) (g₁ : Grid a H b T h)
    (g₂ : Grid (N - a - H) H b T (halfTurn h)) :
    (∀ s, 0 < s → s < b → coeff s T = 0) ∧
      (∀ i j, 0 < i → i < b → 0 < j → j ≤ N - a →
        ent (cM h.left h.span_left) (a + i) (N - (a + j))
            = ent (cM h.left h.span_left) i (N - j) ∧
          (H < j → ent (cM h.left h.span_left) i (N - j) = 0)) ∧
      ∀ i j, 0 < i → i < b → 0 < j → j ≤ N - (N - a - H) →
        ent (cM (halfTurn h).left (halfTurn h).span_left) (N - a - H + i) (N - (N - a - H + j))
            = ent (cM (halfTurn h).left (halfTurn h).span_left) i (N - j) ∧
          (H < j → ent (cM (halfTurn h).left (halfTurn h).span_left) i (N - j) = 0) := by
  have H0 : 0 < H := by omega
  have room : a + H < N := h.span_left ▸ I.lt_span
  obtain ⟨D', J⟩ := exists_turned_item h.left h.span_left I H0
  have z1 := J.one_le
  have room₂ : N - a - H + H < N := by omega
  have ew₂ := exact_width_rotate h (halfTurn h) room a0 exact_width
  have active₂ := active_turned h I J H0 exact_width active
  -- the two words are not translates
  have hne : ¬IsTranslate F G := by
    refine fun tr => active ?_
    have w : ∀ k ≤ N, wordX F k = wordX G k ∧ wordY F k = wordY G k := fun k hk => by
      have e := words_of_isTranslate h.left tr (k := k) (by rw [h.span_left]; exact hk)
      exact ⟨e.1.symm, e.2.symm⟩
    rw [h.ent_xM, SkewExistenceAyb.FullDiagonal.cM_congr h.left h.right h.span_left
      h.span_right w, sub_self]
  -- the lag, at least `b` by the grid
  obtain ⟨q, q0, qN, low, diff, -, j, qj, entry⟩ := h.exists_pivot_row cutWindow hne
  have bq : b ≤ q := by
    by_contra c
    obtain ⟨-, X', -, subs, visible⟩ := g₁
    refine entry ?_
    rw [subs q (by omega) j (by omega)]
    unfold SkewExistenceAyb.Slab.subst
    refine sum_eq_zero fun p hp => sum_eq_zero fun r hr => ?_
    rw [mem_range] at hp hr
    by_cases ne : X' p r = 0
    · rw [ne, zero_mul, zero_mul]
    have d := (visible p r (by omega) ne).1
    have p0 : p = 0 := by
      by_contra p0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero p0) d) (by omega)
    rw [p0, pow_zero, PowerSeries.coeff_one, if_neg (by omega), mul_zero, zero_mul]
  have lag : IsLag h.left h.right q :=
    ⟨by rw [h.span_left]; exact qN, fun i hi => (low i hi).symm, fun e => diff e.symm⟩
  have lag₂ := lag.rotate h.left h.right h.schur
  have agree : ∀ k < q, uA h.right k = uA h.left k := lag.agree
  have turned : ∀ k < q, uA (halfTurn h).right k = uA (halfTurn h).left k := lag₂.agree
  by_cases long : H < q
  · -- the lag exceeds the width: the enlarged words
    have side : ∀ {F' G' E : Diagram} {x : ℕ} (h' : Coequal F' G' N) (K : ItemOf F' x H E),
        x + H < N → (∀ k < H + 1, uA h'.right k = uA h'.left k) →
        (∀ k < H + 1, uA (isConnectedSkew_rotate h'.right) k
          = uA (isConnectedSkew_rotate h'.left) k) → Grid x H b T h' →
        (∀ b' e, h'.Covers x H b' e → b' = x ∧ e = x + H) →
        ent h'.xM x (N - (x + H)) ≠ 0 → Side N x H b (H + 1) T h' E := by
      intro F' G' E x h' K rm ag tu g ew act
      obtain ⟨bx, X', below, subs, visible⟩ := g
      obtain ⟨R, rfl, later⟩ := exists_reading (Grid.strips ⟨bx, X', below, subs, visible⟩ bH rm)
        rm
      exact ⟨K, rm, ag, tu, ⟨X', subs, visible⟩, bx, ew, R.suffix later,
        distinct_of_active R.pair K act⟩
    have S₁ := side h I room (fun k hk => agree k (by omega)) (fun k hk => turned k (by omega))
      g₁ exact_width active
    have S₂ : Side N (N - a - H) H b (H + 1) T (halfTurn h) D' := by
      refine side (halfTurn h) J room₂ (fun k hk => turned k (by omega)) (fun k hk => ?_) g₂ ew₂
        active₂
      have back : ∀ (A : Diagram) (hA : IsConnectedSkew A),
          uA (isConnectedSkew_rotate (isConnectedSkew_rotate hA)) = uA hA := fun A hA => by
        refine uA_congr _ _ (by rw [span_rotate, span_rotate]) fun k hk => ?_
        rw [span_rotate, span_rotate] at hk
        have r : span (rotate A) = span A := span_rotate
        rw [wordX_rotate (isConnectedSkew_rotate hA) (by rw [r]; exact hk),
          wordY_rotate (isConnectedSkew_rotate hA) (by rw [r]; exact hk), r,
          wordX_rotate hA (Nat.sub_le _ _), wordY_rotate hA (Nat.sub_le _ _),
          Nat.sub_sub_self hk]
        exact ⟨rfl, rfl⟩
      rw [back _ h.right, back _ h.left]
      exact agree k (by omega)
    have Tb := angular_trivial S₁ S₂ T0 a0 az b1 bH (by omega)
    exact ⟨Tb, owner_square S₁ T0 b1 bH (by omega) Tb,
      owner_square S₂ T0 b1 bH (by omega) Tb⟩
  -- the lag is at most the width: the cuts before it
  have miss : ∀ (A : Diagram) (hA : IsConnectedSkew A), span A = N → heightB A (q - 1) = 1 →
      ∀ (lH : ℕ+), (lH : ℕ) = H → ∀ s < b, dh lH (uA hA s) = 0 := fun A hA sA cut lH e s hs =>
    inputs_miss_of_cut hA (by omega : q - 1 < span A) cut lH (by omega) s (by omega)
  have cuts : ∀ (A B : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
      span A = N → span B = N → IsLag hA hB q →
      heightB A (q - 1) = 1 ∧ heightB B (q - 1) = 1 := by
    intro A B hA hB sA sB L
    have ne : ¬IsTranslate A B := fun tr => by
      refine L.differ (by
        rw [uA_congr hA hB (sA.trans sB.symm) fun k hk =>
          words_of_isTranslate hA tr hk])
    obtain ⟨l, l1, lN, cut, words, ag, c, lc, d, -⟩ :=
      first_difference cutWindow hA hB sA sB ne
    have lq : l = q := by
      have d' : uA hB l ≠ uA hA l := fun e => d (by rw [e, sub_self]; exact (dhHom c).map_zero)
      rcases lt_trichotomy l q with o | o | o
      · exact absurd (L.agree l o) d'
      · exact o
      · exact absurd (ag q o).symm L.differ
    subst lq
    refine ⟨cut.2, ?_⟩
    have e : heightB B (l - 1) = heightB A (l - 1) := by
      unfold heightB wordHeight
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [(words j (by omega)).1, (words j (by omega)).2]
    rw [e]
    exact cut.2
  have c₁ := cuts F G h.left h.right h.span_left h.span_right lag
  have c₂ := cuts _ _ (halfTurn h).left (halfTurn h).right (halfTurn h).span_left (halfTurn
    h).span_right lag₂
  set lH : ℕ+ := ⟨H, H0⟩ with hlH
  have two := holder_price_miss h I T0 a0 az bH exact_width active (g₁.strips bH room)
    (g₂.strips bH room₂) lH rfl fun s hs =>
      ⟨miss _ h.left h.span_left c₁.1 lH rfl s hs, miss _ h.right h.span_right c₁.2 lH rfl s hs,
        miss _ (halfTurn h).left (halfTurn h).span_left c₂.1 lH rfl s hs,
        miss _ (halfTurn h).right (halfTurn h).span_right c₂.2 lH rfl s hs⟩
  have input : ∀ {A E : Diagram} {x : ℕ} (hA : IsConnectedSkew A) (K : ItemOf A x H E),
      (∀ s, 0 < s → s < b → uA K.connected s = uA hA s) →
      ∀ k < b, uA K.connected k = uA hA k := by
    intro A E x hA K e k hk
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [uA_zero, uA_zero]
    · exact e k k0 hk
  refine ⟨fun s s0 sb => (two s s0 sb).1,
    owner_square_of_word h I b1 bH I.connected (enlarges_self I)
      (input h.left I fun s s0 sb => (two s s0 sb).2.1 D I),
    owner_square_of_word (halfTurn h) J b1 bH J.connected (enlarges_self J)
      (input (halfTurn h).left J fun s s0 sb => (two s s0 sb).2.2.2.1 D' J)⟩

/-! ### Item 1 -/

/-- **`lem:holder-price`, item 1** (`K > 0`).  With the near gauges of the two holders equal to
`T ^ a` and `T ^ z₀` below `b` (`holder_gauge`) and `a < z₀`, the change is trivial below
`b`. -/
theorem holder_price_wide {A B D E : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) {a z₀ H K b : ℕ} {T : PowerSeries HField}
    (T0 : constantCoeff T = 1) (I : ItemOf A a (H + K) D) (J : ItemOf B z₀ (H + K) E)
    (a0 : 0 < a) (az : a < z₀) (bA : b ≤ span A) (bB : b ≤ span B) (bH : b ≤ H + K)
    (near : ∀ i < b, coeff i (I.nu hA) = coeff i (T ^ a))
    (far : ∀ i < b, coeff i (J.nu hB) = coeff i (T ^ z₀)) :
    ∀ k, 0 < k → k < b → coeff k T = 0 := by
  have input : ∀ {A D : Diagram} (hA : IsConnectedSkew A) {x : ℕ} (I : ItemOf A x (H + K) D),
      (∀ i < b, coeff i (I.nu hA) = coeff i (T ^ x)) →
      ∀ k < b, uA I.connected k = coeff k (T ^ x * uS hA) := by
    intro A D hA x I e k hk
    have id : I.nu hA * uS hA = uS I.connected := by
      rw [ItemOf.nu, mul_assoc, PowerSeries.inv_mul_cancel _
        (by rw [uS_coeff_zero]; exact one_ne_zero), mul_one]
    have v : uA I.connected k = coeff k (uS I.connected) := by rw [uS, PowerSeries.coeff_mk]
    rw [v, ← id, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [e p.1 (by omega)]
  exact theta_one I.connected hA J.connected hB T
    (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, T0]) a0 az
    (by rw [I.span_eq]; exact bH) bA (by rw [J.span_eq]; exact bH) bB (input hA I near)
    (input hB J far)

end SkewExistenceAyb.Layers
