/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.ShiftedAssembly

/-!
# Stationary private labels at any displacement, from `eq:simultaneous-change`

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, `subsec:reverse-masks`, items of any
width.

* `hsq_stationary`: all cell squares are equal.
* `stationaryPrivate_shifted`: the private labels are stationary.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d H : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- The first cell is repeated at a cell with a predecessor, and the last at a cell with a
successor. -/
private theorem hcopies (E : Setting h H g q M d Φ B₀) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < M ∧ k₂ + 2 ≤ M ∧
      (∀ x y, 0 < x → x < g → 0 < y → y < g → hsq E k₁ x y = hsq E 0 x y) ∧
      ∀ x y, 0 < x → x < g → 0 < y → y < g → hsq E (M - 1) x y = hsq E k₂ x y := by
  have g0 := E.g0
  have M2 := E.cells
  have room := E.room
  obtain ⟨L₀, R⟩ := E.rep
  obtain ⟨L₁, R'⟩ := E.turned
  obtain ⟨k₁, k₂, k0, kM, kM2, first, last⟩ := end_labels_of_repeats h.left h.span_left g0 E.span
    E.pos E.dvd (by omega) R R'
  refine ⟨k₁, k₂, k0, kM, kM2, fun x y x0 xg y0 yg => ?_, fun x y x0 xg y0 yg => ?_⟩
  · refine hsq_of_labels E kM (by omega) (fun σ σ0 σg => ?_) x0 xg y0 yg
    obtain ⟨eX, eY⟩ := first σ σ0 σg
    rw [zero_mul, zero_add, eX, eY]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · refine hsq_of_labels E (by omega) (by omega) (fun σ σ0 σg => ?_) x0 xg y0 yg
    obtain ⟨eX, eY⟩ := last σ σ0 σg
    rw [eX, eY]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- **All cell squares are equal**, items of any width, given `eq:simultaneous-change`. -/
theorem hsq_stationary (E : Setting h H g q M d Φ B₀) (sim : CellSimultaneous E) {k x y : ℕ}
    (hk : k < M) (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) :
    hsq E k x y = hsq E 0 x y := by
  have g0 := E.g0
  have M2 := E.cells
  have M0 : 0 < M := by omega
  have Hd := E.chain.lt
  have dg := E.chain.dvd
  have gc : (g : ZMod g) = 0 := ZMod.natCast_self g
  have Hg : H < g := lt_of_lt_of_le Hd (Nat.le_of_dvd g0 dg)
  obtain ⟨-, low, lead, blank⟩ := hlist_leading E
  have FH0 : hlist H Φ H 0 = 0 := by
    unfold hlist
    exact ite_eq_left ⟨rfl, rfl⟩
  obtain ⟨k₁, k₂, k10, k1M, k2M, first, lastc⟩ := hcopies E
  -- a changed cell has a copy with a successor
  have inner : ∀ m < M, ∀ a, 0 < a → a < g → hsq E m a a ≠ hsq E 0 a a →
      ∃ m', m' + 1 < M ∧ ∀ x y, 0 < x → x < g → 0 < y → y < g → hsq E m' x y = hsq E m x y := by
    intro m hm a a0 ag ne
    by_cases c : m + 1 < M
    · exact ⟨m, c, fun _ _ _ _ _ _ => rfl⟩
    obtain rfl : m = M - 1 := by omega
    exact ⟨k₂, by omega, fun x y x0 xg y0 yg => (lastc x y x0 xg y0 yg).symm⟩
  have diag : ∀ (m : Fin M) a, 0 < a → a < g → hchange E m a a = 0 := by
    have min0 : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → hchange E k r j ≠ 0 →
        0 ≤ r - j + min (delayAt (hlist H Φ) r) (delayAt (hlist H Φ) j) :=
      fun _ _ _ _ _ _ _ => Nat.zero_le _
    refine delay_of_classStep (hlist H Φ) (hchange E) (hlists_grow E).1 (hlists_grow E).2
      (fun m => (hchanges_of_minimal E ⟨0, M0⟩ min0 false m).block)
      (fun m L r j Lg j0 jr rg len ne on =>
        (hchanges_of_minimal E ⟨0, M0⟩ min0 false m).one L r j Lg j0 jr rg len ne on)
      (fun o m n n0 ng minimal a a0 ag change per => ?_) (fun m a a0 ag ne => ?_)
    swap
    · have c : hsq E m a a ≠ hsq E 0 a a := sub_ne_zero.1 ne
      obtain ⟨m', hm', same⟩ := inner m m.isLt a a0 ag c
      exact zero_shifted E sim hm' a0 ag (by rwa [same a a a0 ag a0 ag])
    have agg : a < g := by omega
    have aval : (a : ZMod g).val = a := ZMod.val_natCast_of_lt agg
    have Ha : H < a := by
      have := low _ (per 0 n0)
      rw [aval] at this
      exact lt_of_lt_of_le Hd (Nat.le_of_dvd a0 this)
    have nHg : n + H < g := by omega
    cases o
    · have ne : hsq E m a a ≠ hsq E 0 a a := sub_ne_zero.1 change
      obtain ⟨m', hm', same⟩ := inner m m.isLt a a0 agg ne
      have ne' : hsq E m' a a ≠ hsq E 0 a a := by rwa [same a a a0 agg a0 agg]
      obtain ⟨a₀, l, D, D', S, κ, α, words, ea, hκ, hα, P, P₀⟩ := shifted_board E hm'
      have αM : α < M := by omega
      have sq0 : ∀ x y, 0 < x → x < g → 0 < y → y < g → hsq E α x y = hsq E 0 x y :=
        fun x y x0 xg y0 yg => hsq_first E S words ea αM x0 xg y0 yg
      have ch0 : ∀ i, Changes (hlist H Φ) n (hchange E i) := fun i =>
        hchanges_of_minimal E ⟨0, M0⟩ minimal false i
      have dmin : ∀ j < M, ∀ z, 0 < z → z < g → hsq E j z z ≠ hsq E 0 z z →
          ∀ v < n, Function.Periodic (hlist H Φ v) (z : ZMod g) := by
        intro j hj z z0 zg c
        have := minimal ⟨j, hj⟩ z z z0 le_rfl zg (sub_ne_zero.2 c)
        rw [Nat.sub_self, zero_add, min_self] at this
        exact (le_delayAt ng.le).1 this
      have changeα : hsq E m' a a ≠ hsq E α a a := by rwa [sq0 a a a0 agg a0 agg]
      have out := shifted_classStep (d := d) (m := κ) (m₀ := 0) P P₀ n0 ng
        ((hlists_grow E).1 n n0 ng) dg Hd low lead blank FH0 (hchange E) ch0
        ⟨m', by omega⟩ ⟨m' + 1, hm'⟩ ⟨α + 1, hα⟩
        (fun x j x0 xg j0 jg => by
          rw [P.sq x j x0 xg j0 jg, P₀.sq x j x0 xg j0 jg, sq0 x j x0 xg j0 jg]
          rfl)
        (fun x j x0 xg j0 jg => by
          rw [P.sq' x j x0 xg j0 jg, P₀.sq' x j x0 xg j0 jg]
          simp only [hchange]
          ring)
        (cross_at_delay E S words hm' hα hκ (κ₀ := 0) (by rw [zero_mul, zero_add, ea]) P P₀
          n0 ng dmin)
        (fun x y x0 xy yg => ⟨hsq_strict E (by omega) αM x0 xy yg,
          hsq_strict E hm' hα x0 xy yg⟩)
        a0 agg (sub_ne_zero.2 ne')
        (sim m' (by omega) a a0 agg ne').1
        (fun x y x0 xa ay yg => ⟨split_change E (by omega) αM hm' changeα x0 xa ay yg,
          split_change E (by omega) αM hα changeα x0 xa ay yg⟩)
        (fun _ t tg differ => by
          rw [← Nat.cast_add, add_comm t]
          rcases lt_trichotomy (a + t) g with lo | on | hi
          · rw [show κ * g + a + t = κ * g + (a + t) by ring,
              show 0 * g + a + t = 0 * g + (a + t) by ring,
              P.sq _ _ (by omega) lo (by omega) lo,
              P₀.sq _ _ (by omega) lo (by omega) lo] at differ
            exact (zero_of_differ E sim (by omega) αM (by omega) lo (sub_ne_zero.1 differ)).1
          · rw [on, gc, FH0]
          have up : ∀ j : ℕ, j * g + a + t = (j + 1) * g + (a + t - g) := fun j => by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [up κ, up 0, P.sq' _ _ (by omega) (by omega) (by omega) (by omega),
            P₀.sq' _ _ (by omega) (by omega) (by omega) (by omega)] at differ
          have z := (zero_of_differ E sim hm' hα (by omega) (by omega)
            (sub_ne_zero.1 differ)).1
          rwa [Nat.cast_sub hi.le, gc, sub_zero] at z)
        per
      refine ⟨out.1, fun t => ?_⟩
      rw [← out.2 t]
      refine sum_congr rfl fun v hv => ?_
      have vn := mem_range.1 hv
      change (hsq E m (a + n - v) a - hsq E 0 (a + n - v) a) * _
        = (hsq E m' (a + n - v) a - hsq E 0 (a + n - v) a) * _
      rw [same (a + n - v) a (by omega) (by omega) a0 agg]
    · have witness : hsq E m (g - a) (g - a) ≠ hsq E 0 (g - a) (g - a) := sub_ne_zero.1 change
      have m0 : 0 < m.val := by
        refine Nat.pos_of_ne_zero fun c => witness ?_
        rw [c]
      obtain ⟨p, hp⟩ : ∃ p, m.val = p + 1 := ⟨m.val - 1, by omega⟩
      obtain ⟨p₁, hp₁⟩ : ∃ p, k₁ = p + 1 := ⟨k₁ - 1, by omega⟩
      have hpM : p + 1 < M := by have := m.isLt; omega
      have hp₁M : p₁ + 1 < M := by omega
      have rows := turned_rows E sim n0 ng minimal (p := p) (a := a) (m₁ := m) hpM m.isLt a0 ag
        Ha nHg witness per
      have rows₁ := turned_rows E sim n0 ng minimal (p := p₁) (a := a) (m₁ := m) hp₁M m.isLt a0
        ag Ha nHg witness per
      set F : ℕ → ZMod g → HField := fun v s => -hlist H Φ v s with hF
      set c : ℕ → HField := fun u => oriented g (hchange E) true m (a + u) a with hc
      -- the change from the first cell is the difference of the two changes from the last
      have split : ∀ r, 0 < r → r < g → oriented g (hchange E) true m r a
          = lastDiff E (p + 1) r a - lastDiff E (p₁ + 1) r a := by
        intro r r0 rg
        change hsq E m (g - a) (g - r) - hsq E 0 (g - a) (g - r)
          = (hsq E (p + 1) (g - a) (g - r) - hsq E (M - 1) (g - a) (g - r))
            - (hsq E (p₁ + 1) (g - a) (g - r) - hsq E (M - 1) (g - a) (g - r))
        rw [← hp, ← hp₁, first (g - a) (g - r) (by omega) (by omega) (by omega) (by omega)]
        ring
      have per' : ∀ (v : ℕ) (x : ZMod g), Function.Periodic (F v) x
          ↔ Function.Periodic (hlist H Φ v) x := fun v x =>
        ⟨fun p s => neg_injective (p s), fun p s => by simp only [hF, p s]⟩
      have ch := hchanges_of_minimal E ⟨0, M0⟩ minimal true m
      set Pg : AddSubgroup (ZMod g) :=
        { carrier := {x | ∀ v < n, Function.Periodic (F v) x}
          zero_mem' := fun v _ t => by rw [add_zero]
          add_mem' := fun h h' v hv => (h v hv).add_period (h' v hv)
          neg_mem' := fun h v hv => (h v hv).neg } with hPg
      have aP : (a : ZMod g) ∈ Pg := fun v vn => (per' v _).2 (per v vn)
      have gr : ∀ x ∈ Pg, x ≠ 0 → n < x.val := fun x hx x0 =>
        (hlists_grow E).1 n n0 ng x x0 fun v vn => (per' v x).1 (hx v vn)
      have inside : ∀ t : ℕ, 0 < t → t < g → (t : ZMod g) ∈ Pg → t + n < g := by
        intro t t0 tg tP
        have tne : (t : ZMod g) ≠ 0 := fun c => by
          have := ZMod.val_natCast_of_lt tg
          rw [c, ZMod.val_zero] at this
          omega
        have h2 := gr _ (Pg.neg_mem tP) (neg_ne_zero.2 tne)
        have : NeZero (t : ZMod g) := ⟨tne⟩
        rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt tg] at h2
        omega
      have row : ∀ t : ℕ, 0 < t → t + n < g → ((t : ZMod g) + n - H) ∉ Pg →
          c 0 * (F n (t + a) - F n t)
            + ∑ v ∈ range n, c (n - v) * (F v (t + (n - v : ℕ)) - F v t) = 0 := by
        intro t t0 tg toff
        have toff' : ¬∀ v < n, Function.Periodic (hlist H Φ v) ((t : ZMod g) + n - H) :=
          fun q => toff fun v vn => (per' v _).2 (q v vn)
        have r := rows.1 t t0 tg toff'
        have r₁ := rows₁.1 t t0 tg toff'
        have e0 : c 0 = lastDiff E (p + 1) a a - lastDiff E (p₁ + 1) a a := split a a0 agg
        have es : ∑ v ∈ range n, c (n - v) * (F v (t + (n - v : ℕ)) - F v t)
            = ∑ v ∈ range n, lastDiff E (p + 1) (a + n - v) a
                * (F v (t + (n - v : ℕ)) - F v t)
              - ∑ v ∈ range n, lastDiff E (p₁ + 1) (a + n - v) a
                * (F v (t + (n - v : ℕ)) - F v t) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun v hv => ?_
          have vn := mem_range.1 hv
          have : c (n - v) = lastDiff E (p + 1) (a + n - v) a
              - lastDiff E (p₁ + 1) (a + n - v) a := by
            rw [hc]
            change oriented g (hchange E) true m (a + (n - v)) a = _
            rw [show a + (n - v) = a + n - v by omega]
            exact split _ (by omega) (by omega)
          rw [this, sub_mul]
        rw [e0, es]
        simp only [hF]
        linear_combination r - r₁
      -- the extra diagonal term at `n = H`
      let good : ℕ → Prop := fun t => n = H ∧ 0 < t ∧ t + n < g ∧
        (∀ v < n, Function.Periodic (hlist H Φ v) (t : ZMod g)) ∧ (t : ZMod g) + a ≠ 0
      have vs : ∀ t, good t → ∃ V : HField × HField,
          (V.1 ≠ 0 → hlist H Φ H ((t : ZMod g) + a) = 0) ∧
          (V.2 ≠ 0 → hlist H Φ H ((t : ZMod g) + a) = 0) ∧
          c 0 * (F n (t + a) - F n t)
            + ∑ v ∈ range n, c (n - v) * (F v (t + (n - v : ℕ)) - F v t)
            + F n t * (V.1 - V.2) = 0 := by
        rintro t ⟨nH, t0, tg, tP, ta⟩
        obtain ⟨V, hV, r⟩ := rows.2 nH t t0 tg tP ta
        obtain ⟨W, hW, r₁⟩ := rows₁.2 nH t t0 tg tP ta
        refine ⟨(V, W), hV, hW, ?_⟩
        have e0 : c 0 = lastDiff E (p + 1) a a - lastDiff E (p₁ + 1) a a := split a a0 agg
        have es : ∑ v ∈ range n, c (n - v) * (F v (t + (n - v : ℕ)) - F v t)
            = ∑ v ∈ range n, lastDiff E (p + 1) (a + n - v) a
                * (F v (t + (n - v : ℕ)) - F v t)
              - ∑ v ∈ range n, lastDiff E (p₁ + 1) (a + n - v) a
                * (F v (t + (n - v : ℕ)) - F v t) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun v hv => ?_
          have vn := mem_range.1 hv
          have : c (n - v) = lastDiff E (p + 1) (a + n - v) a
              - lastDiff E (p₁ + 1) (a + n - v) a := by
            rw [hc]
            change oriented g (hchange E) true m (a + (n - v)) a = _
            rw [show a + (n - v) = a + n - v by omega]
            exact split _ (by omega) (by omega)
          rw [this, sub_mul]
        rw [e0, es]
        simp only [hF]
        linear_combination r - r₁
      classical
      set Dg : ℕ → HField := fun t => if c : good t then
          (Classical.choose (vs t c)).1 - (Classical.choose (vs t c)).2 else 0
        with hDg
      have out := periodic_of_shifted_row F (δ := H)
        (fun v vg s => by
          change -hlist H Φ v (H - v - s) = -(-hlist H Φ v s)
          rw [hlist_skew E vg s])
        n0 ng Pg (fun _ => Iff.rfl) gr dg Hd (fun x hx => low x ((per' 0 x).1 (hx 0 n0)))
        ((per' 0 _).2 lead) (fun j jH => by
          change -hlist H Φ 0 j = 0
          rw [blank j jH, neg_zero])
        a0 agg aP c change
        (fun v v0 vn ne => by
          have min := ch.minimal (a + (n - v)) a a0 (by omega) (by omega) ne
          have w : 1 ≤ delayAt (hlist H Φ) ((a + (n - v) : ℕ) : ZMod g) := by omega
          have q := (le_delayAt (by omega : 1 ≤ g)).1 w 0 Nat.one_pos
          have q' := q.sub_period (per 0 n0)
          rw [show ((a + (n - v) : ℕ) : ZMod g) - a = ((n - v : ℕ) : ZMod g) by
            rw [Nat.cast_add, add_sub_cancel_left]] at q'
          have := low _ q'
          rwa [ZMod.val_natCast_of_lt (by omega : n - v < g)] at this)
        row Dg
        (fun nH t t0 tg tP ta => by
          have g' : good t := ⟨nH, t0, inside t t0 tg tP, fun v vn => (per' v _).1 (tP v vn), ta⟩
          simp only [hDg, dite_eq_left g']
          exact (Classical.choose_spec (vs t g')).2.2)
        (fun nH t ne => by
          simp only [hDg] at ne
          split_ifs at ne with g'
          swap
          · exact absurd rfl ne
          have spec := Classical.choose_spec (vs t g')
          change -hlist H Φ n (t + a) = 0
          rw [nH, neg_eq_zero]
          by_cases z : (Classical.choose (vs t g')).1 = 0
          · refine spec.2.1 fun z' => ne ?_
            rw [z, z', sub_self]
          · exact spec.1 z)
        (fun nH => by
          have z := (zero_of_differ E sim m.isLt M0 (by omega : 0 < g - a) (by omega) witness).1
          have sk := hlist_skew E (v := H) Hg ((g - a : ℕ) : ZMod g)
          rw [z, neg_zero, Nat.cast_sub (by omega), gc, zero_sub,
            show (H : ZMod g) - H - -(a : ZMod g) = a by ring] at sk
          change -hlist H Φ n 0 = 0 ∧ -hlist H Φ n a = 0
          rw [nH, FH0, sk, neg_zero]
          exact ⟨rfl, rfl⟩)
      refine ⟨(per' n _).1 out.1, fun t => ?_⟩
      have s := out.2 t
      have e : ∑ v ∈ range n, c (n - v) * (F v (t + (n - v : ℕ)) - F v t)
          = -∑ v ∈ range n, oriented g (hchange E) true m (a + n - v) a
              * (hlist H Φ v (t + (n - v : ℕ)) - hlist H Φ v t) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun v hv => ?_
        have vn := mem_range.1 hv
        simp only [hc, hF]
        rw [show a + (n - v) = a + n - v by omega]
        ring
      rw [e, neg_eq_zero] at s
      exact s
  by_contra ne
  rcases lt_or_ge x y with lt | ge
  · exact ne (hsq_strict E hk M0 x0 lt yg)
  obtain ⟨z, z1, z2, zne⟩ := hsq_block E hk y0 ge xg ne
  exact zne (sub_eq_zero.1 (diag ⟨k, hk⟩ z (by omega) (by omega)))

/-- The words of a connected diagram take the values `0` and `1`. -/
private theorem word_bits {C : Diagram} (hC : IsConnectedSkew C) (k : ℕ) :
    (wordX C k = 0 ∨ wordX C k = 1) ∧ (wordY C k = 0 ∨ wordY C k = 1) := by
  obtain ⟨v, hv⟩ := hC.exists_translate_cells
  have eX : wordX C k = wordX ((cellProfile C).2.cells) k := by
    conv_lhs => rw [hv]
    exact SkewRestorationClock.Operators.wordX_translate v
      ((cellProfile C).2.isConnectedSkew_cells) k
  have eY : wordY C k = wordY ((cellProfile C).2.cells) k := by
    conv_lhs => rw [hv]
    exact SkewRestorationClock.Operators.wordY_translate v
      ((cellProfile C).2.isConnectedSkew_cells) k
  rw [eX, eY, SkewRestorationClock.Operators.Prof.wordX_cells,
    SkewRestorationClock.Operators.Prof.wordY_cells]
  constructor <;> split_ifs <;> simp

/-- **Stationary private labels**, items of any width, given `eq:simultaneous-change`. -/
theorem stationaryPrivate_shifted (E : Setting h H g q M d Φ B₀) (sim : CellSimultaneous E) :
    StationaryPrivate A g := by
  intro ℓ a k a0 ag le
  have g0 := E.g0
  have M2 := E.cells
  have M0 : 0 < M := by omega
  rw [h.span_left, E.span] at le
  have hk : k < M := lt_of_mul_lt_mul_right (show k * g < M * g by omega) (Nat.zero_le g)
  set W := hwin E hk
  set W₀ := hwin E M0
  have lab := hlabels_of_sq E hk M0 (c := g - 1) (by omega) W W₀ W.w.right W₀.w.right
    (fun x y x0 xy yc => hsq_stationary E sim hk x0 (by omega) (by omega) (by omega))
    a a0 (by omega)
  rw [zero_mul, zero_add] at lab
  have bit : ∀ {u v : ℤ}, (u = 1 ↔ v = 1) → (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) → u = v := by
    omega
  cases ℓ
  · exact bit lab.1 (word_bits h.left _).1 (word_bits h.left _).1
  · exact bit lab.2 (word_bits h.left _).2 (word_bits h.left _).2

end SkewExistenceAyb.WideCross
