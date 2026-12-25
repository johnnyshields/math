/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.HolderLemma
import SkewExistenceAyb.Boundary.Active

/-!
# `lem:holder-price` from one normalized matrix

The hypotheses of the three items on one heading: a matrix `[X']` with `[X](u, v) = [X'](T u, T v)`
vanishing below the total `N - H`, the item of `F` at `a`, and `a` the first row of the first
diagonal of `[X]`.  The data on the turned heading follow from `X_{F*, G*} = -X`, and the order
`a ≤ z₀` from the skewness of `X`.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff constantCoeff)

variable {F G : Diagram} {N : ℕ}

/-! ### The normalized matrix -/

private theorem subst_neg (T : PowerSeries HField) (X' : ℕ → ℕ → HField) (r c : ℕ) :
    SkewExistenceAyb.Slab.subst T (fun i j => -X' i j) r c
      = -SkewExistenceAyb.Slab.subst T X' r c := by
  unfold SkewExistenceAyb.Slab.subst
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- The normalized matrix vanishes below the total `m`, and so does `[X]`. -/
private theorem vanishes (h : Coequal F G N) {m : ℕ} {T : PowerSeries HField}
    {X' : ℕ → ℕ → HField} (below : ∀ p q, p + q < m → X' p q = 0)
    (subs : ∀ r ≤ N, ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c) :
    VanishesBelow (ent h.xM) N m := by
  intro r c hr hc lt
  rw [subs r hr c hc]
  unfold SkewExistenceAyb.Slab.subst
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  rw [mem_range] at hi hj
  rw [below i j (by omega), zero_mul, zero_mul]

/-- On the first total `[X]` is `[X']`. -/
private theorem leading (h : Coequal F G N) {m r c : ℕ} {T : PowerSeries HField}
    (T0 : constantCoeff T = 1) {X' : ℕ → ℕ → HField} (below : ∀ p q, p + q < m → X' p q = 0)
    (subs : ∀ r ≤ N, ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (hr : r ≤ N) (hc : c ≤ N) (total : r + c = m) : ent h.xM r c = X' r c := by
  rw [subs r hr c hc]
  unfold SkewExistenceAyb.Slab.subst
  rw [sum_eq_single r, sum_eq_single c]
  · rw [SkewExistenceAyb.Slab.coeff_phi_pow_self T0, SkewExistenceAyb.Slab.coeff_phi_pow_self T0,
      mul_one, mul_one]
  · intro j hj ne
    rw [mem_range] at hj
    rw [below r j (by omega), zero_mul, zero_mul]
  · intro c'
    exact absurd (mem_range.2 (by omega)) c'
  · intro i hi ne
    rw [mem_range] at hi
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    rw [below i j (by omega), zero_mul, zero_mul]
  · intro c'
    exact absurd (mem_range.2 (by omega)) c'

/-- The normalized data on the turned heading. -/
private theorem turned_subs (h : Coequal F G N) {T : PowerSeries HField}
    {X' : ℕ → ℕ → HField} {r c : ℕ}
    (e : ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c) :
    ent (halfTurn h).xM r c = SkewExistenceAyb.Slab.subst T (fun i j => -X' i j) r c := by
  rw [subst_neg, ← e]
  exact h.ent_rot r c

/-- The price strips `eq:price-strips` at the row `x`, with the diagonal. -/
def PriceStrip (N H b x : ℕ) (X' : ℕ → ℕ → HField) : Prop :=
  ∀ i j, 0 < i → i < b → j ≤ i → X' (x + i) (N - H - x - j) = 0

private theorem strips_of (h : Coequal F G N) {H b x : ℕ} {T : PowerSeries HField}
    {X' : ℕ → ℕ → HField} (below : ∀ p q, p + q < N - H → X' p q = 0)
    (strip : PriceStrip N H b x X') (room : x + b ≤ N)
    (subs : ∀ r ≤ N, ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c) :
    Strips x H b T h := by
  refine ⟨X', below, fun i i0 ib => ?_, fun i j ji ib => strip i j (by omega) ib ji.le,
    fun i ib c hc => subs _ (by omega) c hc⟩
  rw [show N - H - (x + i) = N - H - x - i by omega]
  exact strip i i i0 ib le_rfl

/-! ### Item 3 -/

/-- **`lem:holder-price`, item 3.**  At the exact width, with the whole normalized visible
triangle on both `b`-axes, the change is trivial below `b` and `eq:owner-square` holds on the
owner at `a` and on its turn at `z₀ = N - a - H`. -/
theorem holder_item3 {a H b : ℕ} {T : PowerSeries HField} {D : Diagram}
    (h : Coequal F G N) (I : ItemOf F a H D) (T0 : constantCoeff T = 1) (b1 : 1 < b)
    (bH : b ≤ H) (exact_width : ∀ b' e, h.Covers a H b' e → b' = a ∧ e = a + H)
    (active : ent h.xM a (N - H - a) ≠ 0) (first : ∀ i < a, ent h.xM i (N - H - i) = 0)
    (X' : ℕ → ℕ → HField) (below : ∀ p q, p + q < N - H → X' p q = 0)
    (subs : ∀ r ≤ N, ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (visible : ∀ p q, p + q ≤ N → X' p q ≠ 0 → b ∣ p ∧ b ∣ q) :
    (∀ s, 0 < s → s < b → coeff s T = 0) ∧
      (∀ i j, 0 < i → i < b → 0 < j → j ≤ N - a →
        ent (cM h.left h.span_left) (a + i) (N - (a + j))
            = ent (cM h.left h.span_left) i (N - j) ∧
          (H < j → ent (cM h.left h.span_left) i (N - j) = 0)) ∧
      ∀ i j, 0 < i → i < b → 0 < j → j ≤ N - (N - a - H) →
        ent (cM (halfTurn h).left (halfTurn h).span_left) (N - a - H + i) (N - (N - a - H + j))
            = ent (cM (halfTurn h).left (halfTurn h).span_left) i (N - j) ∧
          (H < j → ent (cM (halfTurn h).left (halfTurn h).span_left) i (N - j) = 0) := by
  have a1 := I.one_le
  have room : a + H < N := h.span_left ▸ I.lt_span
  have z0e : N - H - a = N - a - H := by omega
  have skew := h.ent_skew a (N - a - H)
  have az : a < N - a - H := by
    rcases lt_trichotomy a (N - a - H) with c | c | c
    · exact c
    · rw [z0e, ← c] at active
      rw [← c] at skew
      exact absurd (self_eq_neg.1 skew) active
    · have z := first _ c
      rw [show N - H - (N - a - H) = a by omega] at z
      rw [z, neg_zero, ← z0e] at skew
      exact absurd skew active
  have lead : ent h.xM a (N - a - H) = X' a (N - a - H) :=
    leading h T0 below subs (by omega) (by omega) (by omega)
  have grid := visible a (N - a - H) (by omega) (by rw [← lead, ← z0e]; exact active)
  have g₁ : Grid a H b T h :=
    ⟨grid.1, X', below, fun r hr c hc => subs r (by omega) c hc, visible⟩
  have g₂ : Grid (N - a - H) H b T (halfTurn h) := by
    refine ⟨grid.2, fun i j => -X' i j, fun p q pq => by simp [below p q pq],
      fun r hr c hc => turned_subs h (subs r (by omega) c hc), fun p q pq ne => ?_⟩
    exact visible p q pq (neg_ne_zero.1 ne)
  rw [show N - H - a = N - (a + H) by omega] at active
  exact holder_price_grid h I T0 (by omega) az b1 bH exact_width active g₁ g₂

/-! ### Item 2 -/

/-- **`lem:holder-price`, item 2.**  At the exact width, with the price strips at `a` and
`z₀ = N - a - H` and the four initial inputs below `b` missing `h_H`, the change is trivial below
`b` and so are both gauges of every owner. -/
theorem holder_item2 {a H b : ℕ} {T : PowerSeries HField} {D : Diagram}
    (h : Coequal F G N) (I : ItemOf F a H D) (T0 : constantCoeff T = 1) (bH : b ≤ H)
    (exact_width : ∀ b' e, h.Covers a H b' e → b' = a ∧ e = a + H)
    (active : ent h.xM a (N - H - a) ≠ 0) (first : ∀ i < a, ent h.xM i (N - H - i) = 0)
    (X' : ℕ → ℕ → HField) (below : ∀ p q, p + q < N - H → X' p q = 0)
    (subs : ∀ r ≤ N, ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (strip₁ : PriceStrip N H b a X') (strip₂ : PriceStrip N H b (N - a - H) X')
    (lH : ℕ+) (hlH : (lH : ℕ) = H)
    (miss : ∀ s < b, dh lH (uA h.left s) = 0 ∧ dh lH (uA h.right s) = 0 ∧
      dh lH (uA (halfTurn h).left s) = 0 ∧ dh lH (uA (halfTurn h).right s) = 0) :
    ∀ s, 0 < s → s < b → coeff s T = 0 ∧
      (∀ E (J : ItemOf F a H E), uA J.connected s = uA h.left s) ∧
      (∀ E (J : ItemOf G a H E), uA J.connected s = uA h.right s) ∧
      (∀ E (J : ItemOf (rotate F) (N - a - H) H E),
        uA J.connected s = uA (halfTurn h).left s) ∧
      (∀ E (J : ItemOf (rotate G) (N - a - H) H E),
        uA J.connected s = uA (halfTurn h).right s) := by
  have a1 := I.one_le
  have room : a + H < N := h.span_left ▸ I.lt_span
  have z0e : N - H - a = N - a - H := by omega
  have skew := h.ent_skew a (N - a - H)
  have az : a < N - a - H := by
    rcases lt_trichotomy a (N - a - H) with c | c | c
    · exact c
    · rw [z0e, ← c] at active
      rw [← c] at skew
      exact absurd (self_eq_neg.1 skew) active
    · have z := first _ c
      rw [show N - H - (N - a - H) = a by omega] at z
      rw [z, neg_zero, ← z0e] at skew
      exact absurd skew active
  have s₁ : Strips a H b T h := strips_of h below strip₁ (by omega) subs
  have s₂ : Strips (N - a - H) H b T (halfTurn h) := by
    refine strips_of (halfTurn h) (X' := fun i j => -X' i j)
      (fun p q pq => by simp [below p q pq]) (fun i j i0 ib ji => ?_) (by omega)
      fun r hr c hc => turned_subs h (subs r hr c hc)
    simp [strip₂ i j i0 ib ji]
  rw [show N - H - a = N - (a + H) by omega] at active
  exact holder_price_miss h I T0 (by omega) az bH exact_width active s₁ s₂ lH hlH miss

/-! ### Item 1 -/

/-- The input of a word on the turn depends only on the letters. -/
private theorem uS_turn_congr {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (s : span A = span B) (w : ∀ k ≤ span A, wordX B k = wordX A k ∧ wordY B k = wordY A k) :
    uS (isConnectedSkew_rotate hA) = uS (isConnectedSkew_rotate hB) := by
  unfold uS
  rw [uA_congr (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB)
    (by rw [span_rotate, span_rotate, s]) fun k hk => ?_]
  rw [span_rotate] at hk
  rw [wordX_rotate hA hk, wordY_rotate hA hk, wordX_rotate hB (by omega),
    wordY_rotate hB (by omega), ← s, (w _ (Nat.sub_le _ _)).1, (w _ (Nat.sub_le _ _)).2]
  exact ⟨rfl, rfl⟩

private theorem uS_congr {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (s : span A = span B) (w : ∀ k ≤ span A, wordX B k = wordX A k ∧ wordY B k = wordY A k) :
    uS hA = uS hB := by
  unfold uS
  rw [uA_congr hA hB s w]

/-- Two items on one interval have the same multipliers. -/
private theorem item_unique {A D E : Diagram} {x l : ℕ} (I : ItemOf A x l D)
    (J : ItemOf A x l E) (hA : IsConnectedSkew A) : J.nu hA = I.nu hA ∧ J.mu hA = I.mu hA := by
  have s : span D = span E := I.span_eq.trans J.span_eq.symm
  have w : ∀ k ≤ span D, wordX E k = wordX D k ∧ wordY E k = wordY D k := fun k hk => by
    rw [I.span_eq] at hk
    rw [I.wordX_eq k hk, I.wordY_eq k hk, J.wordX_eq k hk, J.wordY_eq k hk]
    exact ⟨rfl, rfl⟩
  unfold ItemOf.nu ItemOf.mu
  rw [uS_congr I.connected J.connected s w, uS_turn_congr I.connected J.connected s w]
  exact ⟨rfl, rfl⟩

/-- The letters of an item of the turn are those of the turned item. -/
private theorem turned_words {A D E : Diagram} (hA : IsConnectedSkew A) {x l z : ℕ}
    (hN : span A = N) (hz : z = N - x - l) (I : ItemOf A x l D)
    (J : ItemOf (rotate A) z l E) :
    ∀ k ≤ span E, wordX (rotate D) k = wordX E k ∧ wordY (rotate D) k = wordY E k := by
  subst hz
  have room : x + l < N := hN ▸ I.lt_span
  intro k hk
  rw [J.span_eq] at hk
  have kD : k ≤ span D := by rw [I.span_eq]; exact hk
  rw [wordX_rotate I.connected kD, wordY_rotate I.connected kD, I.span_eq, J.wordX_eq k hk,
    J.wordY_eq k hk, wordX_rotate hA (by omega), wordY_rotate hA (by omega), hN,
    I.wordY_eq _ (by omega), I.wordX_eq _ (by omega),
    show N - (N - x - l + k) = x + (l - k) by omega]
  exact ⟨rfl, rfl⟩

/-- On the turn the two multipliers are exchanged. -/
private theorem turned_multipliers {A D E : Diagram} (hA : IsConnectedSkew A) {x l z : ℕ}
    (hN : span A = N) (hz : z = N - x - l) (I : ItemOf A x l D)
    (J : ItemOf (rotate A) z l E) :
    J.nu (isConnectedSkew_rotate hA) = I.mu hA ∧ J.mu (isConnectedSkew_rotate hA) = I.nu hA := by
  have s : span E = span (rotate D) := by rw [span_rotate, I.span_eq, J.span_eq]
  have w := turned_words hA hN hz I J
  have e1 := uS_congr J.connected (isConnectedSkew_rotate I.connected) s w
  have e2 := uS_turn_congr J.connected (isConnectedSkew_rotate I.connected) s w
  rw [rotate_rotate_uS I.connected] at e2
  unfold ItemOf.nu ItemOf.mu
  rw [e1, e2, rotate_rotate_uS hA]
  exact ⟨rfl, rfl⟩

/-- The individual matrix of an item of the turn is the transpose. -/
private theorem turned_cM {A D E : Diagram} (hA : IsConnectedSkew A) {x l z : ℕ}
    (hN : span A = N) (hz : z = N - x - l) (I : ItemOf A x l D) (J : ItemOf (rotate A) z l E)
    (p q : ℕ) :
    ent (cM J.connected J.span_eq) p q = ent (cM I.connected I.span_eq) q p := by
  have sr : span (rotate D) = l := span_rotate.trans I.span_eq
  have w := turned_words hA hN hz I J
  have e : cM J.connected J.span_eq = cM (isConnectedSkew_rotate I.connected) sr := by
    refine SkewExistenceAyb.FullDiagonal.cM_congr _ _ _ _ fun k hk => ?_
    have := w k (by rw [J.span_eq]; exact hk)
    exact ⟨this.1.symm, this.2.symm⟩
  rw [e, cM_rotate I.connected I.span_eq]
  unfold ent
  by_cases c : p < l + 1 ∧ q < l + 1
  · rw [dif_pos c, dif_pos ⟨c.2, c.1⟩, Matrix.transpose_apply]
  · rw [dif_neg c, dif_neg fun d => c ⟨d.2, d.1⟩]

private theorem turned_monic {A D E : Diagram} (hA : IsConnectedSkew A) {x l z : ℕ}
    (hN : span A = N) (hz : z = N - x - l) (I : ItemOf A x l D) (J : ItemOf (rotate A) z l E) :
    chi J.connected = chi I.connected := by
  subst hz
  exact chi_turned hA hN I J

/-- The two multipliers of a matched item agree below `K`, the excess over `H`. -/
private theorem agree_below {D D' : Diagram} {h : Coequal F G N} {a H K : ℕ}
    (M : Matched (D := D) (D' := D') h a (H + K))
    (vX : VanishesBelow (ent h.xM) N (N - H)) (room : a + (H + K) < N) :
    (∀ k < K, coeff k (M.right.nu h.right) = coeff k (M.left.nu h.left)) ∧
      ∀ k < K, coeff k (M.right.mu h.right) = coeff k (M.left.mu h.left) := by
  have mu : ∀ y < K, coeff y (M.left.mu h.left) = coeff y (M.right.mu h.right) := by
    intro y hy
    have z : ent h.xM a (N - (a + (H + K) - y)) = 0 :=
      vX _ _ (by omega) (by omega) (by omega)
    rw [h.ent_xM, M.right.opening_row h.right h.span_right (by omega),
      M.left.opening_row h.left h.span_left (by omega), M.chi_eq, sub_eq_zero, neg_inj] at z
    exact (mul_right_cancel₀ (inv_ne_zero (chi_ne_zero _)) z).symm
  refine ⟨fun k hk => ?_, fun k hk => (mu k hk).symm⟩
  have c1 := constantCoeff_nu M.left h.left
  have c2 := constantCoeff_nu M.right h.right
  have hμ : Agree (K - 1) (M.left.mu h.left) (M.right.mu h.right) := fun j hj =>
    mu j (by omega)
  have mul : Agree (K - 1) (M.left.nu h.left * M.left.mu h.left)
      (M.right.nu h.right * M.right.mu h.right) := fun j hj => M.nu_mul_mu j (by omega)
  have i1 : PowerSeries.constantCoeff (M.left.mu h.left) ≠ 0 := by
    rw [c1.2]; exact one_ne_zero
  have i2 : PowerSeries.constantCoeff (M.right.mu h.right) ≠ 0 := by
    rw [c2.2]; exact one_ne_zero
  have := mul.mul (hμ.inv i1 i2)
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ i1, mul_one, mul_assoc,
    PowerSeries.mul_inv_cancel _ i2, mul_one] at this
  exact (this k (by omega)).symm

/-- **The intrinsic box**: the two words of the item have the same individual rows below `b`
through column `K`, by the strip at `0`. -/
private theorem box_of {D D' : Diagram} {h : Coequal F G N} {a H K b : ℕ}
    (M : Matched (D := D) (D' := D') h a (H + K)) {T : PowerSeries HField}
    (T0 : constantCoeff T = 1) {X' : ℕ → ℕ → HField} (H0 : 0 < H) (bK : b ≤ K) (room : a + (H +
      K) < N)
    (below : ∀ p q, p + q < N - H → X' p q = 0) (strip : PriceStrip N H b 0 X')
    (subs : ∀ r ≤ N, ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (near : ∀ k < K, coeff k (M.right.nu h.right) = coeff k (M.left.nu h.left)) :
    ∀ p < b, ∀ q ≤ K, ent M.coequal.xM p q = 0 := by
  intro p pb q qK
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · rw [ent_of_lt _ (Nat.succ_pos _) (by omega)]
    exact M.coequal.xM_zero_row _
  -- the rows of `[X]` below `b` vanish through the total `N`
  have row : ∀ c, c ≤ N - H → ent h.xM p c = 0 := by
    intro c hc
    rw [subs p (by omega) c (by omega)]
    unfold SkewExistenceAyb.Slab.subst
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    rw [mem_range] at hi hj
    have z : X' i j = 0 := by
      by_cases t : i + j < N - H
      · exact below i j t
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · have e := leading h T0 below subs (r := 0) (c := j) (by omega) (by omega) (by omega)
        rw [← e, ent_of_lt _ (Nat.succ_pos N) (by omega)]
        exact h.xM_zero_row _
      have := strip i (N - H - j) i0 (by omega) (by omega)
      rwa [Nat.zero_add, Nat.sub_zero, show N - H - (N - H - j) = j by omega] at this
    rw [z, zero_mul, zero_mul]
  refine row_zero_of_logs M.coequal (q := K) (by omega) (by omega) (fun s hs hsl => ?_) q qK
  have c1 : PowerSeries.constantCoeff (M.left.nu h.left) ≠ 0 := by
    rw [(constantCoeff_nu M.left h.left).1]; exact one_ne_zero
  have c2 : PowerSeries.constantCoeff (M.right.nu h.right) ≠ 0 := by
    rw [(constantCoeff_nu M.right h.right).1]; exact one_ne_zero
  have hν : Agree p (M.left.nu h.left) (M.right.nu h.right) := fun j hj =>
    (near j (by omega)).symm
  have hz : coeff p (zl (M.right.nu h.right)) = coeff p (zl (M.left.nu h.left)) :=
    (hν.zl c1 c2 p le_rfl).symm
  have amb : coeff p (qS h.right s) - coeff p (qS h.left s) = 0 := by
    rw [h.log_row s (by omega) (by omega)]
    refine sum_eq_zero fun c hc => ?_
    rw [mem_range] at hc
    rw [row c (by omega), zero_mul]
  have e := congrArg (dh s) (M.zlog_diff p)
  rw [hz, sub_self, add_zero, dh_sub, dh_sub, dh_coeff_zlog, dh_coeff_zlog, dh_coeff_zlog,
    dh_coeff_zlog, ← mul_sub, ← mul_sub, amb, mul_zero] at e
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 p0.ne'))

/-- **`lem:holder-price`, item 1** (`K > 0`).  With the price strips at `0`, `a` and
`z₀ = N - H - a - K`, the two physical gauges of the holders are `T ^ a` and `T ^ z₀` below `b`,
and the change is trivial below `b` if `a ≠ z₀`. -/
theorem holder_item1 {a H K b : ℕ} {T : PowerSeries HField} {D : Diagram}
    (h : Coequal F G N) (I : ItemOf F a (H + K) D) (T0 : constantCoeff T = 1) (H0 : 0 < H)
    (K0 : 0 < K) (bK : b ≤ K)
    (active : ent h.xM a (N - H - a) ≠ 0) (first : ∀ i < a, ent h.xM i (N - H - i) = 0)
    (X' : ℕ → ℕ → HField) (below : ∀ p q, p + q < N - H → X' p q = 0)
    (subs : ∀ r ≤ N, ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (strip₀ : PriceStrip N H b 0 X') (strip₁ : PriceStrip N H b a X')
    (strip₂ : PriceStrip N H b (N - H - a - K) X') :
    (∀ E (J : ItemOf F a (H + K) E), ∀ i < b,
        coeff i (J.nu h.left) = coeff i (T ^ a) ∧
          coeff i (J.mu h.left) = coeff i (T ^ (N - H - a - K))) ∧
      (∀ E (J : ItemOf G a (H + K) E), ∀ i < b,
        coeff i (J.nu h.right) = coeff i (T ^ a) ∧
          coeff i (J.mu h.right) = coeff i (T ^ (N - H - a - K))) ∧
      (a ≠ N - H - a - K → ∀ k, 0 < k → k < b → coeff k T = 0) := by
  have a1 := I.one_le
  have room : a + (H + K) < N := h.span_left ▸ I.lt_span
  have vX := vanishes h below subs
  -- the item of `F` covers, so it is the matched item of the width lemma
  have pos : IsPositiveItem (wordX F) (wordY F) a (a + (H + K)) := by
    have cwD := closedWord_wordX_wordY I.connected
    refine ⟨a1, by omega, I.cut_left.2, I.cut_right.2, fun k k1 k2 => ?_⟩
    have p := cwD.height_pos (k - a) (by rw [I.span_eq]; omega)
    have cut : heightB F (a - 1) = 1 := I.cut_left.2
    have e : heightB F k = heightB F (a - 1) + wordHeight (wordX D) (wordY D) (k - a) := by
      unfold heightB wordHeight
      rw [show k + 1 = (a - 1 + 1) + (k - a + 1) by omega, sum_range_add]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [I.wordX_eq i (by omega), I.wordY_eq i (by omega), show a - 1 + 1 + i = a + i by omega]
    change 1 < heightB F k
    omega
  have dl : diagList (ent h.xM) (N - H) a = ent h.xM a (N - H - a) := by
    unfold diagList
    rw [if_pos (by omega)]
  obtain ⟨l, Hl, -, -, unique, matched⟩ := h.width (m := N - H) (by omega) H0 vX (u := a) a1
    (by omega) (by rw [dl]; exact active) fun i hi => by
      unfold diagList
      rw [if_pos (by omega)]
      exact first i hi
  have lK : H + K = l := by
    have := (unique a (a + (H + K)) ⟨Or.inl pos, by omega, le_rfl, by omega⟩).2
    omega
  subst lK
  obtain ⟨D₀, D', M, ends⟩ := matched (by omega)
  obtain ⟨near, far⟩ := agree_below M vX room
  have box := box_of M T0 H0 bK room below strip₀ subs near
  -- the turned heading
  obtain ⟨E, J₀⟩ := exists_turned_item h.left h.span_left M.left (by omega)
  obtain ⟨E', J₀'⟩ := exists_turned_item h.right h.span_right M.right (by omega)
  have zz : N - H - a - K = N - a - (H + K) := by omega
  have J : ItemOf (rotate F) (N - H - a - K) (H + K) E := by rwa [zz]
  have J' : ItemOf (rotate G) (N - H - a - K) (H + K) E' := by rwa [zz]
  have nuF : J.nu (halfTurn h).left = M.left.mu h.left ∧
      J.mu (halfTurn h).left = M.left.nu h.left :=
    turned_multipliers h.left h.span_left zz M.left J
  have nuG : J'.nu (halfTurn h).right = M.right.mu h.right ∧
      J'.mu (halfTurn h).right = M.right.nu h.right :=
    turned_multipliers h.right h.span_right zz M.right J'
  have cF' : ∀ p q, ent (cM J.connected J.span_eq) p q
      = ent (cM M.left.connected M.left.span_eq) q p :=
    turned_cM h.left h.span_left zz M.left J
  have cG' : ∀ p q, ent (cM J'.connected J'.span_eq) p q
      = ent (cM M.right.connected M.right.span_eq) q p :=
    turned_cM h.right h.span_right zz M.right J'
  have chiT : chi J'.connected = chi J.connected := by
    rw [turned_monic h.right h.span_right zz M.right J',
      turned_monic h.left h.span_left zz M.left J, M.chi_eq]
  have Mt : Matched (D := E) (D' := E') (halfTurn h) (N - H - a - K) (H + K) :=
    ⟨J, J', chiT⟩
  -- the extreme on the turn, and the order of the two positions
  have end_eq : ent h.xM (a + K) (N - H - a - K) = -ent h.xM a (N - H - a) := by
    have e := ends.end_eq
    rw [show H + K - H = K by omega, dl] at e
    unfold diagList at e
    rw [if_pos (by omega), show N - H - (a + K) = N - H - a - K by omega] at e
    exact e
  have skew := h.ent_skew (N - H - a - K) (a + K)
  have turnX : ent h.xM (N - H - a - K) (a + K) = ent h.xM a (N - H - a) := by
    rw [skew, end_eq, neg_neg]
  have le : a ≤ N - H - a - K := by
    by_contra c
    have z := first (N - H - a - K) (by omega)
    rw [show N - H - (N - H - a - K) = a + K by omega, turnX] at z
    exact active z
  have extreme : ent (halfTurn h).xM (N - H - a - K) (N - (N - H - a - K + H)) ≠ 0 := by
    rw [show N - (N - H - a - K + H) = a + K by omega, show ent (halfTurn h).xM (N - H - a - K)
      (a + K) = -ent h.xM (N - H - a - K) (a + K) from h.ent_rot _ _, turnX]
    exact neg_ne_zero.2 active
  -- the two near gauges
  have g1 : ∀ i < b, coeff i (M.left.nu h.left) = coeff i (T ^ a) := by
    intro i hi
    refine SkewExistenceAyb.Slab.holder_gauge M (b := b) (T := T) (X' := X') rfl
      (fun k hk => near k (by omega)) far (fun p hp q hq => ?_) bK T0 below
      (fun i i0 ib => ?_) (fun i j ji ib => strip₁ i j (by omega) ib ji.le) (fun i ib => ?_)
      (by rwa [show N - (a + H) = N - H - a by omega]) hi
    · have := box p hp q hq
      rw [M.coequal.ent_xM, sub_eq_zero] at this
      exact this.symm
    · rw [show N - H - (a + i) = N - H - a - i by omega]
      exact strip₁ i i i0 ib le_rfl
    · rw [show N - (a + H) = N - H - a by omega]
      exact subs _ (by omega) _ (by omega)
  have g2 : ∀ i < b, coeff i (Mt.left.nu (halfTurn h).left) = coeff i (T ^ (N - H - a - K)) := by
    intro i hi
    have left : Mt.left = J := rfl
    refine SkewExistenceAyb.Slab.holder_gauge Mt (b := b) (T := T) (X' := fun i j => -X' i j) rfl
      (fun k hk => ?_) (fun k hk => ?_) (fun p hp q hq => ?_) bK T0
      (fun p q pq => by simp [below p q pq]) (fun i i0 ib => ?_) (fun i j ji ib => ?_)
      (fun i ib => ?_) extreme hi
    · change coeff k (J'.nu (halfTurn h).right) = coeff k (J.nu (halfTurn h).left)
      rw [nuG.1, nuF.1]
      exact far k (by omega)
    · change coeff k (J'.mu (halfTurn h).right) = coeff k (J.mu (halfTurn h).left)
      rw [nuG.2, nuF.2]
      exact near k hk
    · change ent (cM J.connected J.span_eq) p q = ent (cM J'.connected J'.span_eq) p q
      rw [cF', cG']
      have z := box p hp q hq
      have sk := M.coequal.ent_skew q p
      rw [z, neg_zero, M.coequal.ent_xM, sub_eq_zero] at sk
      exact sk.symm
    · rw [show N - H - (N - H - a - K + i) = N - H - (N - H - a - K) - i by omega]
      simp [strip₂ i i i0 ib le_rfl]
    · simp [strip₂ i j (by omega) ib ji.le]
    · rw [show N - (N - H - a - K + H) = N - H - (N - H - a - K) by omega]
      exact turned_subs h (subs _ (by omega) _ (by omega))
  have g2' : ∀ i < b, coeff i (M.left.mu h.left) = coeff i (T ^ (N - H - a - K)) := by
    intro i hi
    rw [← nuF.1]
    exact g2 i hi
  refine ⟨fun E₁ J₂ i hi => ?_, fun E₁ J₂ i hi => ?_, fun ne => ?_⟩
  · have u := item_unique M.left J₂ h.left
    rw [u.1, u.2]
    exact ⟨g1 i hi, g2' i hi⟩
  · have u := item_unique M.right J₂ h.right
    rw [u.1, u.2, near i (by omega), far i (by omega)]
    exact ⟨g1 i hi, g2' i hi⟩
  · refine holder_price_wide h.left (halfTurn h).left T0 M.left J (by omega) (by omega)
      (by rw [h.span_left]; omega) (by rw [(halfTurn h).span_left]; omega) (by omega) g1 g2

end SkewExistenceAyb.Layers
