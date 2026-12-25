/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.HolderExact

/-!
# No competitor at the exact width, and the column row identity

`lem:holder-price`.  At the exact width every item of either word covering `[a, a + H]` is that
interval.  An item of the other word which meets the closing column of the owner at depth `s`
therefore starts inside the owner: past the closing its extreme contradicts the zero suffix of
the owner's rows and the owner's cut, and starting earlier than `a + s` it contradicts the
earlier depths.  So the premise of the sole-owner induction holds.  The same file proves the
column row identity used at a lag above `H`.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff constantCoeff)

/-- A reading with a smaller bound on the depth. -/
def Reading.restrict {N b H x : ℕ} {T : PowerSeries HField} {F G : Diagram}
    (R : Reading N b H x T F G) {b' : ℕ} (hb : b' ≤ b) : Reading N b' H x T F G where
  pair := R.pair
  X' := R.X'
  below := R.below
  room := R.room
  diag i i0 ib := R.diag i i0 (by omega)
  strip i j ji ib := R.strip i j ji (by omega)
  subs i ib := R.subs i (by omega)

/-- **The zero suffix.**  The price strips and the undo past the holder column make the rows of
the holder vanish on every later input. -/
theorem Reading.suffix {N b H x : ℕ} {T : PowerSeries HField} {F G : Diagram}
    (R : Reading N b H x T F G)
    (later : ∀ i < b, ∀ q < N - (x + H), ent R.pair.xM (x + i) q
      = SkewExistenceAyb.Slab.subst T R.X' (x + i) q) :
    ∀ i < b, ∀ q < N - (x + H), ent R.pair.xM (x + i) q = 0 := by
  intro i ib q hq
  have room := R.room
  rw [later i ib q hq]
  exact Closeout.undo_column_later (m := N - H) R.below (by omega) R.diag R.strip ib (by omega)

/-- **The premise of the sole-owner step.**  At the exact width, with `F` carrying the cut after
the item, the rows of the holder vanishing on later inputs, `G` not having the item and no
earlier depth entered, a competitor at depth `s` is the item `[x + s, x + H]`. -/
theorem competitor_of {F G : Diagram} {N x H s : ℕ} (h : Coequal F G N) (x1 : 1 ≤ x)
    (room : x + H < N) (s0 : 0 < s) (sH : s < H)
    (exact_width : ∀ b e, h.Covers x H b e → b = x ∧ e = x + H) (cutF : IsCut F (x + H))
    (suffix : ∀ i ≤ s, ∀ q < N - (x + H), ent h.xM (x + i) q = 0)
    (none : ent (cM h.right h.span_right) x (N - (x + H)) = 0)
    (before : ∀ t, 0 < t → t < s → ent (cM h.right h.span_right) (x + t) (N - (x + H)) = 0) :
    Competitor G h.right h.span_right x H s := by
  by_cases zero : ent (cM h.right h.span_right) (x + s) (N - (x + H)) = 0
  · exact Or.inl zero
  obtain ⟨a', b', h1, h2, item, hb⟩ := exists_item_of_cM_ne_zero h.right h.span_right
    (u := x + s) (v := x + H) (by omega) (by omega) room zero
  have hbN : b' < N := h.span_right ▸ hb
  obtain ⟨E, J⟩ := exists_itemOf h.right item hb
  have lt := item.lt
  have extreme := J.extreme_ne_zero h.right h.span_right
  rw [show a' + (b' - a') = b' by omega] at extreme
  by_cases ax : a' ≤ x
  · obtain ⟨c1, c2⟩ := exact_width a' b' ⟨Or.inr item, hbN, ax, h2⟩
    rw [c1, c2] at extreme
    exact absurd none extreme
  rcases eq_or_lt_of_le h2 with e | e
  · obtain ⟨t, rfl⟩ : ∃ t, a' = x + t := ⟨a' - x, by omega⟩
    rcases eq_or_lt_of_le (show t ≤ s by omega) with c | c
    · subst c
      right
      exact ⟨E, by rwa [show b' - (x + t) = H - t by omega] at J⟩
    · rw [← e] at extreme
      exact absurd (before t (by omega) c) extreme
  · -- past the closing: the zero suffix and the owner's cut
    exfalso
    apply extreme
    have hF : ent (cM h.left h.span_left) a' (N - b') = 0 :=
      cM_eq_zero_of_cut h.left h.span_left cutF (by omega) e hbN.le
    have hX := suffix (a' - x) (by omega) (N - b') (by omega)
    rw [show x + (a' - x) = a' by omega, ent_xM h (by omega) (by omega), hF, sub_zero] at hX
    exact hX

/-! ### The turn -/

theorem heightB_rotate {A : Diagram} (hA : IsConnectedSkew A) {N k : ℕ} (hN : span A = N)
    (hk : k < N) : heightB (rotate A) k = heightB A (N - 1 - k) := by
  have cw := closedWord_wordX_wordY hA
  have sum : ∀ n, n ≤ N → ∑ i ∈ range n, (wordY (rotate A) i - wordX (rotate A) i)
      = ∑ i ∈ range n, (wordX A (N - i) - wordY A (N - i)) := by
    intro n hn
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [wordY_rotate hA (by omega), wordX_rotate hA (by omega), hN]
  have total : heightB A N = 0 := hN ▸ cw.height_span
  have split : heightB A N = heightB A (N - 1 - k)
      + ∑ i ∈ range (k + 1), (wordY A (N - i) - wordX A (N - i)) := by
    unfold heightB wordHeight
    have e : N + 1 = (N - 1 - k + 1) + (k + 1) := by omega
    rw [e, sum_range_add]
    congr 1
    rw [← sum_range_reflect (fun i => wordY A (N - i) - wordX A (N - i))]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show N - (k + 1 - 1 - i) = N - 1 - k + 1 + i by omega]
  have h1 : heightB (rotate A) k
      = -∑ i ∈ range (k + 1), (wordY A (N - i) - wordX A (N - i)) := by
    unfold heightB wordHeight
    rw [sum (k + 1) (by omega), ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h1]
  omega

/-- A positive item of the turn is the turn of a positive item. -/
theorem item_of_rotate {A : Diagram} (hA : IsConnectedSkew A) {N a b : ℕ} (hN : span A = N)
    (hb : b < N) (h : IsPositiveItem (wordX (rotate A)) (wordY (rotate A)) a b) :
    IsPositiveItem (wordX A) (wordY A) (N - b) (N - a) := by
  have a1 := h.one_le
  have ab := h.lt
  have H : ∀ k < N, wordHeight (wordX (rotate A)) (wordY (rotate A)) k
      = wordHeight (wordX A) (wordY A) (N - 1 - k) := fun k hk => heightB_rotate hA hN hk
  refine ⟨by omega, by omega, ?_, ?_, fun k k1 k2 => ?_⟩
  · have e := H b hb
    rw [h.ret, show N - 1 - b = N - b - 1 by omega] at e
    exact e.symm
  · have e := H (a - 1) (by omega)
    rw [h.cut, show N - 1 - (a - 1) = N - a by omega] at e
    exact e.symm
  · have e := H (N - 1 - k) (by omega)
    rw [show N - 1 - (N - 1 - k) = k by omega] at e
    rw [← e]
    exact h.above _ (by omega) (by omega)

/-- The exact width passes to the turn. -/
theorem exact_width_rotate {F G : Diagram} {N a H : ℕ} (h : Coequal F G N)
    (h' : Coequal (rotate F) (rotate G) N) (room : a + H < N) (a1 : 1 ≤ a)
    (exact_width : ∀ b e, h.Covers a H b e → b = a ∧ e = a + H) :
    ∀ b e, h'.Covers (N - a - H) H b e → b = N - a - H ∧ e = N - a - H + H := by
  rintro b e ⟨item, eN, bz, ze⟩
  have b1 : 1 ≤ b := by rcases item with i | i <;> exact i.one_le
  have be : b < e := by rcases item with i | i <;> exact i.lt
  have orig : h.Covers a H (N - e) (N - b) := by
    refine ⟨?_, by omega, by omega, by omega⟩
    rcases item with i | i
    · exact Or.inl (item_of_rotate h.left h.span_left eN i)
    · exact Or.inr (item_of_rotate h.right h.span_right eN i)
  obtain ⟨c1, c2⟩ := exact_width _ _ orig
  omega

/-! ### Item 2 at a sole owner, without the competitor premise -/

/-- **`lem:holder-price`, item 2, at a sole owner.**  At the exact width, with `F` owning the
item at `a` and its turn at `z₀ = N - a - H`, `G` not owning it, the price strips and the undo at
both ends and the two initial inputs missing `h_H`: below `b` the change is trivial, both gauges
are trivial and no competitor enters. -/
theorem holder_sole {N b H a z₀ : ℕ} {T : PowerSeries HField} {F G D D' : Diagram}
    (R₁ : Reading N b H a T F G) (R₂ : Reading N b H z₀ T (rotate F) (rotate G))
    (T0 : constantCoeff T = 1) (a0 : 0 < a) (az : a < z₀) (bH : b ≤ H) (hz : z₀ = N - a - H)
    (I₁ : ItemOf F a H D) (I₂ : ItemOf (rotate F) z₀ H D')
    (turn : chi I₂.connected = chi I₁.connected)
    (exact_width : ∀ b' e, R₁.pair.Covers a H b' e → b' = a ∧ e = a + H)
    (later₁ : ∀ i < b, ∀ q < N - (a + H), ent R₁.pair.xM (a + i) q
      = SkewExistenceAyb.Slab.subst T R₁.X' (a + i) q)
    (later₂ : ∀ i < b, ∀ q < N - (z₀ + H), ent R₂.pair.xM (z₀ + i) q
      = SkewExistenceAyb.Slab.subst T R₂.X' (z₀ + i) q)
    (no₁ : ent (cM R₁.pair.right R₁.pair.span_right) a (N - (a + H)) = 0)
    (no₂ : ent (cM R₂.pair.right R₂.pair.span_right) z₀ (N - (z₀ + H)) = 0)
    (lH : ℕ+) (hlH : (lH : ℕ) = H)
    (miss₁ : ∀ s < b, dh lH (uA R₁.pair.left s) = 0)
    (miss₂ : ∀ s < b, dh lH (uA R₂.pair.left s) = 0) :
    ∀ s, 0 < s → s < b → coeff s T = 0 ∧ uA I₁.connected s = uA R₁.pair.left s ∧
      uA I₂.connected s = uA R₂.pair.left s ∧
      ent (cM R₁.pair.right R₁.pair.span_right) (a + s) (N - (a + H)) = 0 ∧
      ent (cM R₂.pair.right R₂.pair.span_right) (z₀ + s) (N - (z₀ + H)) = 0 := by
  have r1 := R₁.room
  have r2 := R₂.room
  have exact₂ : ∀ b' e, R₂.pair.Covers z₀ H b' e → b' = z₀ ∧ e = z₀ + H := by
    subst hz
    exact exact_width_rotate R₁.pair R₂.pair r1 I₁.one_le exact_width
  have comp : ∀ s, 0 < s → s < b →
      Competitor G R₁.pair.right R₁.pair.span_right a H s ∧
      Competitor (rotate G) R₂.pair.right R₂.pair.span_right z₀ H s := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro s0 sb
      have prev := holder_exact_sole (R₁.restrict sb.le) (R₂.restrict sb.le) T0 a0 az
        (by omega) I₁ I₂ turn no₁ no₂ (fun t t0 ts => (ih t ts t0 (by omega)).1)
        (fun t t0 ts => (ih t ts t0 (by omega)).2) lH hlH
        (fun t ts => miss₁ t (by omega)) (fun t ts => miss₂ t (by omega))
      constructor
      · exact competitor_of R₁.pair I₁.one_le r1 s0 (by omega) exact_width I₁.cut_right
          (fun i hi => R₁.suffix later₁ i (by omega)) no₁
          (fun t t0 ts => (prev t t0 ts).2.2.2.1)
      · exact competitor_of R₂.pair I₂.one_le r2 s0 (by omega) exact₂ I₂.cut_right
          (fun i hi => R₂.suffix later₂ i (by omega)) no₂
          (fun t t0 ts => (prev t t0 ts).2.2.2.2)
  exact holder_exact_sole R₁ R₂ T0 a0 az bH I₁ I₂ turn no₁ no₂
    (fun s s0 sb => (comp s s0 sb).1) (fun s s0 sb => (comp s s0 sb).2) lH hlH miss₁ miss₂

/-! ### The column row identity at a lag above `H` -/

/-- **The column row identity** of `lem:holder-price`, item 3.  Let the visible triangle of the
normalized matrix lie on both `b`-axes and `b ∣ x`.  For an input `f` supported from `x + j` on,
`0 ≤ j < b`, whose response `[X] f` vanishes before `x`, the response through `x + j` is its
value at `x` times `T ^ x`. -/
theorem column_row {N x j b : ℕ} {T : PowerSeries HField} (T0 : constantCoeff T = 1)
    (X X' : ℕ → ℕ → HField) (f : ℕ → HField)
    (subs : ∀ r ≤ x + j, ∀ c ≤ N, X r c = SkewExistenceAyb.Slab.subst T X' r c)
    (visible : ∀ p q, p + q ≤ N → X' p q ≠ 0 → b ∣ p ∧ b ∣ q) (bx : b ∣ x) (jb : j < b)
    (supp : ∀ k < x + j, f k = 0)
    (before : ∀ r < x, ∑ k ∈ range (N + 1), X r (N - k) * f k = 0) :
    ∀ i ≤ j, ∑ k ∈ range (N + 1), X (x + i) (N - k) * f k
      = (∑ k ∈ range (N + 1), X x (N - k) * f k) * coeff i (T ^ x) := by
  -- the response of the normalized row `p`
  set g : ℕ → HField := fun p => ∑ k ∈ range (N + 1),
    (∑ q ∈ range (N - k + 1), X' p q * coeff (N - k) ((PowerSeries.X * T) ^ q)) * f k with hg
  have expand : ∀ r ≤ x + j, ∑ k ∈ range (N + 1), X r (N - k) * f k
      = ∑ p ∈ range (r + 1), coeff r ((PowerSeries.X * T) ^ p) * g p := by
    intro r hr
    have each : ∀ k ∈ range (N + 1), X r (N - k) * f k
        = ∑ p ∈ range (r + 1), coeff r ((PowerSeries.X * T) ^ p)
          * ((∑ q ∈ range (N - k + 1), X' p q * coeff (N - k) ((PowerSeries.X * T) ^ q)) * f k) :=
      fun k _ => by
        rw [subs r hr (N - k) (by omega)]
        unfold SkewExistenceAyb.Slab.subst
        rw [sum_mul]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_mul, sum_mul, mul_sum]
        exact sum_congr rfl fun q _ => by ring
    rw [sum_congr rfl each, sum_comm]
    exact sum_congr rfl fun p _ => by rw [hg, mul_sum]
  have diag : ∀ r, coeff r ((PowerSeries.X * T) ^ r) = 1 := fun r =>
    Slab.coeff_phi_pow_self T0
  have zero : ∀ p < x, g p = 0 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro px
      have h := expand p (by omega)
      rw [before p px, sum_range_succ, diag, one_mul,
        sum_eq_zero (fun q hq => by
          rw [mem_range] at hq
          rw [ih q hq (by omega), mul_zero]), zero_add] at h
      exact h.symm
  -- the rows `x + i`, `0 < i ≤ j`, are not visible
  have none : ∀ i, 0 < i → i ≤ j → g (x + i) = 0 := by
    intro i i0 ij
    refine sum_eq_zero fun k hk => ?_
    by_cases hf : f k = 0
    · rw [hf, mul_zero]
    have kx : x + j ≤ k := not_lt.1 fun c => hf (supp k c)
    rw [mem_range] at hk
    rw [sum_eq_zero, zero_mul]
    intro q hq
    rw [mem_range] at hq
    have : X' (x + i) q = 0 := by
      by_contra c
      have h := (visible _ _ (by omega) c).1
      have h2 := (Nat.dvd_add_right bx).1 h
      exact absurd (Nat.le_of_dvd i0 h2) (by omega)
    rw [this, zero_mul]
  intro i ij
  have val : ∀ i ≤ j, ∑ k ∈ range (N + 1), X (x + i) (N - k) * f k
      = coeff (x + i) ((PowerSeries.X * T) ^ x) * g x := by
    intro i ij
    rw [expand (x + i) (by omega), sum_eq_single x]
    · intro p hp px
      rw [mem_range] at hp
      rcases lt_or_gt_of_ne px with c | c
      · rw [zero p c, mul_zero]
      · obtain ⟨d, rfl⟩ : ∃ d, p = x + d := ⟨p - x, by omega⟩
        rw [none d (by omega) (by omega), mul_zero]
    · intro c
      exact absurd (mem_range.2 (by omega)) c
  have base : ∑ k ∈ range (N + 1), X x (N - k) * f k = g x := by
    have h := val 0 (Nat.zero_le _)
    simp only [Nat.add_zero] at h
    rw [h, diag x, one_mul]
  rw [val i ij, base, Slab.coeff_phi_pow (Nat.le_add_right x i), Nat.add_sub_cancel_left,
    mul_comm]

end SkewExistenceAyb.Layers
