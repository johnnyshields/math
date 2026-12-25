/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wide.Main
import SkewExistenceAyb.FullDiagonal.WordData

/-!
# Compensated idempotence with proper items of any width

`shields-2026-skew-existence-ayb.tex`, `subsec:full-read`, `H = 0`: every longer interval which
contains an interval is read in the smallest domain containing it, where the relation of
compensated idempotence holds.

* `exists_interval_domain`: the smallest domain containing an interval.
* `idem_domC`: `(B_x + B_{x+T}) (c(x) - c(x')) = 0` for `domC`.
* `wide_reading`: `P(g)`, items of any width.
-/

namespace SkewExistenceAyb.Wide

open Finset SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock
  SkewRestorationClock.Words SkewExistenceAyb.FullDiagonal
open PowerSeries (coeff)

variable {d g N q L₀ L₁ : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField}
  {B₀ : ZMod d → HField}

/-- **The smallest domain containing an interval** (`subsec:full-domains`): no proper item of its
word wider than `g` contains the interval. -/
theorem exists_interval_domain [NeZero g] {H : ℕ} {h : Coequal A B N} (L : Lists h H g Φ)
    (C : Chain H d g B₀ Φ) (hN : g ∣ N) (two : 2 * g ≤ N) {I J : ℕ} (JN : J ≤ N) :
    ∃ a l D D', ∃ _ : Domain h H g Φ a l D D', a ≤ I ∧ J ≤ a + l ∧
      ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
        ¬(a' ≤ I - a ∧ J - a ≤ a' + l') := by
  have key : ∀ l a D D', Domain h H g Φ a l D D' → a ≤ I → J ≤ a + l →
      ∃ a l D D', ∃ _ : Domain h H g Φ a l D D', a ≤ I ∧ J ≤ a + l ∧
        ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
          ¬(a' ≤ I - a ∧ J - a ≤ a' + l') := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro a D D' S i1 j2
      by_cases s : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l →
          g < l' → ¬(a' ≤ I - a ∧ J - a ≤ a' + l')
      · exact ⟨a, l, D, D', S, i1, j2, s⟩
      push Not at s
      obtain ⟨a', l', It, lt, gl, hI, hJ⟩ := s
      obtain ⟨E, E', ⟨T⟩⟩ := S.child C It (by rw [S.pair.span_left]; exact lt) gl
      have := It.one_le
      exact ih l' (by omega) (a + a') E E' T (by omega) (by omega)
  exact key N 0 A B (Domain.root L hN two) (Nat.zero_le _) (by omega)

/-- **The idempotence relation for `domC`** (`subsec:full-read`, `H = 0`). -/
theorem idem_domC_at [NeZero d] [NeZero g] {h : Coequal A B N} (L : Lists h 0 g Φ)
    (C : Chain 0 d g B₀ Φ) (hN : g ∣ N) (two : 2 * g ≤ N) {T : ℕ} (hT1 : 1 ≤ T) (hTg : T ≤ g)
    (ih : ∀ T', T < T' → T' ≤ g → Cut.Same C.dvd N (domC g N A h.left) T')
    (y y' : ℤ) (iy : 0 ≤ y ∧ y + T ≤ N) (iy' : 0 ≤ y' ∧ y' + T ≤ N)
    (e : (y : ZMod g) = (y' : ZMod g))
    (hx : ZMod.castHom C.dvd (ZMod d) (y : ZMod g) ≠ 0)
    (hxT : ZMod.castHom C.dvd (ZMod d) (y : ZMod g) + T ≠ 0) :
    (B₀ (ZMod.castHom C.dvd (ZMod d) (y : ZMod g))
      + B₀ (ZMod.castHom C.dvd (ZMod d) (y : ZMod g) + T))
        * (domC g N A h.left T y - domC g N A h.left T y') = 0 := by
  have hg0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  set w : ℕ → HField := fun m => coeff m (wS h.left * hS) with hw
  set c := domC g N A h.left with hc
  set α : ℕ → ZMod g → HField := fun v z => ∑ u ∈ range (v + 1), w (v - u) * Φ u (z + T + u)
    with hα
  set β : ℕ → ZMod g → HField := fun v z => ∑ u ∈ range (v + 1), w (v - u) * Φ u z with hβ
  have eq : ∀ z : ℤ, (0 ≤ z ∧ z + T ≤ N) → (z : ZMod g) = (y : ZMod g) →
      ∑ v ∈ range (g - T + 1),
        (c (T + v) z * α v (y : ZMod g) + c (T + v) (z - v) * β v (y : ZMod g)) = 0 := by
    intro z iz ez
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by omega)
    subst hi
    obtain ⟨a, l, D, D', S, ai, jl, small⟩ :=
      exists_interval_domain (I := i) (J := i + T) L C hN two (by omega)
    obtain ⟨x, rfl⟩ : ∃ x, i = a + x := ⟨i - a, by omega⟩
    have lT := S.two
    have xT : x + T ≤ l := by omega
    have az : (a : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_offset
    have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
    have zc : (x : ZMod g) = (y : ZMod g) := by
      rwa [Int.cast_natCast, Nat.cast_add, az, zero_add] at ez
    -- the entries of the domain around the interval are those of the whole word
    have own : ∀ p r, p ≤ x → x + T ≤ r → r ≤ l →
        SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) p (l - r)
          = c (r - p) ((a : ℤ) + p) := by
      intro p r px xr rl
      have := S.fit
      have e1 : c (r - p) ((a : ℤ) + p) = domEntry g A h.left (a + p) (a + r) := by
        rw [hc, domC, ite_eq_left (by omega), show ((a : ℤ) + p).toNat = a + p by omega,
          show a + p + (r - p) = a + r by omega]
      rw [e1, S.inside p r (by omega) rl, domEntry_root S.pair.left S.pair.span_left]
      intro a' l' W
      obtain ⟨It, hb, gl, h1, h2⟩ := W
      exact small a' l' It (S.pair.span_left ▸ hb) gl ⟨by omega, by omega⟩
    have large : ∀ (T' : ℕ) (z : ℤ), g < T' → c T' z = 0 := by
      intro T' z hT'
      rw [hc]
      unfold domC
      split_ifs with q
      · exact domEntry_large h.left (by have := h.span_left; omega) (by omega)
      · rfl
    -- the entries leaving the domain vanish
    have across : ∀ (p r : ℕ), p < r → r ≤ N → (p < a ∧ a < r) ∨ (p < a + l ∧ a + l < r) →
        c (r - p) p = 0 := by
      intro p r pr rN q
      have e1 : c (r - p) p = domEntry g A h.left p r := by
        rw [hc, domC, ite_eq_left (by omega), Int.toNat_natCast, show p + (r - p) = r by omega]
      rw [e1]
      exact S.cross p r pr rN q
    have H0 := idem_entries S.pair (fun i j hij => S.lists.reach i j (by omega)) (x := x) (T := T)
      (by omega) xT
    have wt : ∀ m < g, coeff m (wS S.pair.left * hS) = w m := by
      intro m hm
      have one : ∀ {E : Diagram} (hE : IsConnectedSkew E),
          PowerSeries.constantCoeff (wS hE) ≠ 0 := fun hE => by
        rw [wS, map_mul, uS, uS, PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk,
          uA_zero, uA_zero, mul_one]
        exact one_ne_zero
      have agree : PowerSeries.trunc g (wS S.pair.left)⁻¹ = PowerSeries.trunc g (wS h.left)⁻¹ := by
        ext m
        rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
        split_ifs with c'
        · exact S.weights m c'
        · rfl
      have dv : (PowerSeries.X : PowerSeries HField) ^ g
          ∣ (wS S.pair.left)⁻¹ - (wS h.left)⁻¹ := by
        refine PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_
        rw [map_sub, S.weights m hm, sub_self]
      have dv' : (PowerSeries.X : PowerSeries HField) ^ g ∣ wS S.pair.left - wS h.left := by
        have key : wS S.pair.left - wS h.left
            = -(wS S.pair.left * wS h.left) * ((wS S.pair.left)⁻¹ - (wS h.left)⁻¹) := by
          have a1 := PowerSeries.mul_inv_cancel _ (one S.pair.left)
          have a2 := PowerSeries.mul_inv_cancel _ (one h.left)
          linear_combination (wS h.left) * a1 - (wS S.pair.left) * a2
        rw [key]
        exact dvd_mul_of_dvd_right dv _
      have z := PowerSeries.X_pow_dvd_iff.1 (dv'.mul_right hS) m hm
      rwa [sub_mul, map_sub, sub_eq_zero] at z
    have arm : ∀ i j u : ℕ, i + j = l + u → u < g → u ≤ i → i ≤ l →
        ((i : ZMod g) ≠ 0 ∨ u ≠ 0) → SkewExistenceAyb.ent S.pair.xM i j = Φ u (i : ZMod g) := by
      intro i j u e1 hu h1 h2 hp
      rw [← S.lists.arms u hu i (by omega) h2 (by omega) hp,
        show l + u - 0 - i = j by omega]
    have offx : (x : ZMod g) ≠ 0 := fun q => hx (by rw [← zc, q, map_zero])
    have offxT : ((x + T : ℕ) : ZMod g) ≠ 0 := fun q => hxT (by
      rw [Nat.cast_add, zc] at q
      have := congrArg (ZMod.castHom C.dvd (ZMod d)) q
      rwa [map_add, map_natCast, map_zero] at this)
    have zi : ((a + x : ℕ) : ℤ) = (a : ℤ) + x := by push_cast; ring
    -- both families, truncated at the reach `g` and read in the domain
    have first : ∀ v ≤ l - x - T, v ≤ g - T →
        SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) x (l - x - T - v)
          = c (T + v) ((a + x : ℕ) : ℤ) := by
      intro v hv _
      rw [show l - x - T - v = l - (x + T + v) by omega,
        own x (x + T + v) le_rfl (by omega) (by omega), show x + T + v - x = T + v by omega, zi]
    have firstz : ∀ v ≤ l - x - T, g - T < v →
        SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) x (l - x - T - v) = 0 := by
      intro v hv far
      rw [show l - x - T - v = l - (x + T + v) by omega,
        own x (x + T + v) le_rfl (by omega) (by omega)]
      exact large _ _ (by omega)
    have S1 : ∑ v ∈ range (l - x - T + 1),
          SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) x (l - x - T - v)
            * ∑ u ∈ range (v + 1), coeff (v - u) (wS S.pair.left * hS)
              * SkewExistenceAyb.ent S.pair.xM (x + T + u) (l - x - T)
        = ∑ v ∈ range (g - T + 1), c (T + v) ((a + x : ℕ) : ℤ) * α v (y : ZMod g) := by
      have F : ∀ v ∈ range (l - x - T + 1),
          SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) x (l - x - T - v)
            * ∑ u ∈ range (v + 1), coeff (v - u) (wS S.pair.left * hS)
              * SkewExistenceAyb.ent S.pair.xM (x + T + u) (l - x - T)
          = if v < g - T + 1 then c (T + v) ((a + x : ℕ) : ℤ) * α v (y : ZMod g) else 0 := by
        intro v hv
        rw [mem_range] at hv
        split_ifs with q
        swap
        · rw [firstz v (by omega) (by omega), zero_mul]
        rw [first v (by omega) (by omega)]
        congr 1
        refine sum_congr rfl fun u hu => ?_
        rw [mem_range] at hu
        have hp : (((x + T + u : ℕ)) : ZMod g) ≠ 0 ∨ u ≠ 0 := by
          rcases Nat.eq_zero_or_pos u with rfl | h'
          · exact Or.inl (by rwa [Nat.add_zero])
          · exact Or.inr h'.ne'
        rw [wt _ (by omega), arm (x + T + u) (l - x - T) u (by omega) (by omega) (by omega)
          (by omega) hp, Nat.cast_add, Nat.cast_add, zc]
      have G : ∀ v ∈ range (g - T + 1), ¬v < l - x - T + 1 →
          c (T + v) ((a + x : ℕ) : ℤ) * α v (y : ZMod g) = 0 := by
        intro v hv q
        rw [mem_range] at hv
        have := S.fit
        have z : c (T + v) ((a + x : ℕ) : ℤ) = 0 := by
          by_cases r : a + x + (T + v) ≤ N
          · have := across (a + x) (a + x + (T + v)) (by omega) r (Or.inr ⟨by omega, by omega⟩)
            rwa [show a + x + (T + v) - (a + x) = T + v by omega] at this
          · rw [hc]
            unfold domC
            exact ite_eq_right (by omega)
        rw [z, zero_mul]
      rw [sum_congr rfl F, ← sum_filter]
      refine sum_subset (fun v hv => ?_) fun v hv hv' => G v hv fun q => hv' ?_
      · rw [mem_filter] at hv
        exact mem_range.2 hv.2
      · rw [mem_filter]
        exact ⟨mem_range.2 q, mem_range.1 hv⟩
    have second : ∀ v ≤ x,
        SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) (x - v) (l - x - T)
          = c (T + v) (((a + x : ℕ) : ℤ) - v) := by
      intro v hv
      rw [show l - x - T = l - (x + T) by omega, own (x - v) (x + T) (by omega) le_rfl xT,
        show x + T - (x - v) = T + v by omega,
        show (a : ℤ) + ((x - v : ℕ) : ℤ) = ((a + x : ℕ) : ℤ) - v by omega]
    have S2 : ∑ v ∈ range (x + 1),
          SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) (x - v) (l - x - T)
            * ∑ u ∈ range (v + 1), coeff (v - u) (wS S.pair.left * hS)
              * SkewExistenceAyb.ent S.pair.xM x (l - x + u)
        = ∑ v ∈ range (g - T + 1),
            c (T + v) (((a + x : ℕ) : ℤ) - v) * β v (y : ZMod g) := by
      have F : ∀ v ∈ range (x + 1),
          SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) (x - v) (l - x - T)
            * ∑ u ∈ range (v + 1), coeff (v - u) (wS S.pair.left * hS)
              * SkewExistenceAyb.ent S.pair.xM x (l - x + u)
          = if v < g - T + 1 then c (T + v) (((a + x : ℕ) : ℤ) - v) * β v (y : ZMod g)
              else 0 := by
        intro v hv
        rw [mem_range] at hv
        split_ifs with q
        swap
        · rw [second v (by omega), large _ _ (by omega), zero_mul]
        rw [second v (by omega)]
        congr 1
        refine sum_congr rfl fun u hu => ?_
        rw [mem_range] at hu
        rw [wt _ (by omega), arm x (l - x + u) u (by omega) (by omega) (by omega) (by omega)
          (Or.inl offx), zc]
      have G : ∀ v ∈ range (g - T + 1), ¬v < x + 1 →
          c (T + v) (((a + x : ℕ) : ℤ) - v) * β v (y : ZMod g) = 0 := by
        intro v hv q
        rw [mem_range] at hv
        have z : c (T + v) (((a + x : ℕ) : ℤ) - v) = 0 := by
          by_cases r : v ≤ a + x
          · have := across (a + x - v) (a + x - v + (T + v)) (by omega) (by omega)
              (Or.inl ⟨by omega, by omega⟩)
            rwa [show a + x - v + (T + v) - (a + x - v) = T + v by omega,
              show ((a + x - v : ℕ) : ℤ) = ((a + x : ℕ) : ℤ) - v by omega] at this
          · rw [hc]
            unfold domC
            exact ite_eq_right (by omega)
        rw [z, zero_mul]
      rw [sum_congr rfl F, ← sum_filter]
      refine sum_subset (fun v hv => ?_) fun v hv hv' => G v hv fun q => hv' ?_
      · rw [mem_filter] at hv
        exact mem_range.2 hv.2
      · rw [mem_filter]
        exact ⟨mem_range.2 q, mem_range.1 hv⟩
    rw [S1, S2, ← sum_add_distrib] at H0
    exact H0
  have h1 := eq y iy rfl
  have h2 := eq y' iy' e.symm
  have h3 := sub_eq_zero.2 (h1.trans h2.symm)
  rw [← sum_sub_distrib, sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _)) fun v hv h0 => ?_]
    at h3
  swap
  · rw [mem_range] at hv
    have hv0 : 0 < v := Nat.pos_of_ne_zero h0
    have e1 : c (T + v) y = c (T + v) y' := by
      refine ih (T + v) (by omega) (by omega) y y' ?_ ?_ e (Or.inl hx)
      · unfold Cut.Valid; omega
      · unfold Cut.Valid; omega
    have e2 : c (T + v) (y - v) = c (T + v) (y' - v) := by
      refine ih (T + v) (by omega) (by omega) _ _ ?_ ?_ (by push_cast; rw [e]) (Or.inr ?_)
      · unfold Cut.Valid; omega
      · unfold Cut.Valid; omega
      rw [Int.cast_sub, Int.cast_natCast, map_sub, map_natCast, Nat.cast_add]
      intro q
      exact hxT (by linear_combination q)
    rw [e1, e2, sub_self]
  have w0 : w 0 = 1 := by
    simp only [hw]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, wS, map_mul, uS, uS,
      PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one,
      one_mul]
    rw [hS, PowerSeries.constantCoeff_mk, hK, show hPos 0 = 1 from SkewGluing.hh_zero ▸ by
      simp [SkewGluing.hh], map_one]
  have a0 : α 0 (y : ZMod g) = B₀ (ZMod.castHom C.dvd (ZMod d) (y : ZMod g) + T) := by
    simp only [hα]
    rw [zero_add, sum_range_one, Nat.sub_self, w0, one_mul, Nat.cast_zero, add_zero, C.lead,
      map_add, map_natCast]
  have b0 : β 0 (y : ZMod g) = B₀ (ZMod.castHom C.dvd (ZMod d) (y : ZMod g)) := by
    simp only [hβ]
    rw [zero_add, sum_range_one, Nat.sub_self, w0, one_mul, C.lead]
  rw [a0, b0, Nat.add_zero, Nat.cast_zero, sub_zero, sub_zero] at h3
  linear_combination h3

/-- Compensated idempotence with a full strict margin. -/
theorem idem_domC [NeZero d] [NeZero g] {h : Coequal A B N} (L : Lists h 0 g Φ)
    (C : Chain 0 d g B₀ Φ) (hN : g ∣ N) (two : 2 * g ≤ N) {T : ℕ} (hT1 : 1 ≤ T) (hTg : T ≤ g)
    (ih : ∀ T', T < T' → T' ≤ g → Cut.Same C.dvd N (domC g N A h.left) T')
    (y y' : ℤ) (iy : Cut.Inner g N T y) (iy' : Cut.Inner g N T y')
    (e : (y : ZMod g) = (y' : ZMod g))
    (hx : ZMod.castHom C.dvd (ZMod d) (y : ZMod g) ≠ 0)
    (hxT : ZMod.castHom C.dvd (ZMod d) (y : ZMod g) + T ≠ 0) :
    (B₀ (ZMod.castHom C.dvd (ZMod d) (y : ZMod g))
      + B₀ (ZMod.castHom C.dvd (ZMod d) (y : ZMod g) + T))
        * (domC g N A h.left T y - domC g N A h.left T y') = 0 := by
  unfold Cut.Inner at iy iy'
  exact idem_domC_at L C hN two hT1 hTg ih y y' (by omega) (by omega) e hx hxT

/-- **`P(g)`, items of any width** (`subsec:full-read`): two placements of an interval of reach at
most `g` with an endpoint off `g` have the same entry in the smallest domain containing it. -/
theorem wide_reading [NeZero d] [NeZero g] {H : ℕ} {h : Coequal A B N} (L : Lists h H g Φ)
    (C : Chain H d g B₀ Φ) (hN : g ∣ N) (g2 : 2 ≤ g) (q0 : 0 < q) (gq : g ∣ q)
    (room : q + 4 * g ≤ N) (R : Repeats A N q g L₀) (R' : Repeats (rotate A) N q g L₁) :
    ∀ T, 1 ≤ T → T ≤ g → Cut.Same (dvd_refl g) N (domC g N A h.left) T := by
  refine wide_same L C hN g2 q0 gq room R R' fun H0 T t1 t2 ih y y' iy iy' e hx hxT => ?_
  subst H0
  exact idem_domC L C hN (by omega) t1 t2 ih y y' iy iy' e hx hxT

end SkewExistenceAyb.Wide
