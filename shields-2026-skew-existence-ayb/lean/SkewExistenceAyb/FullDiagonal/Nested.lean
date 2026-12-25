/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.ReachMatch
import SkewExistenceAyb.FullDiagonal.DomainEntry

/-!
# The domain of an aligned item

`shields-2026-skew-existence-ayb.tex`, `subsec:full-domains`: an item of width at least `2 g`
whose opening and width are multiples of `g`, and whose gauges are one below `g`, inherits the
lists of the pair.

* `Lists`: reach `H`, the lists as profiles on `ℤ / g`, and their blanks.
* `Lists.mu_agree`, `nu_agree`: the multipliers of the two words agree below the width.
* `Lists.item`: the intrinsic pair of the item satisfies `Lists` with the same profiles.
* `domEntry_near_end`: an interval starting or ending within `g` of an end of the item has the
  same entry in the item and in the whole word.
-/

namespace SkewExistenceAyb.FullDiagonal

open Finset SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {g H N a l : ℕ} {F G D D' : Diagram}

/-- The lists of a coequal pair at reach `H`: the differences of reach larger than `H` vanish,
the lists at the grades below `g` are profiles on `ℤ / g`, and the profiles below `H` are blank
at the class of zero. -/
structure Lists (h : Coequal F G N) (H g : ℕ) (Φ : ℕ → ZMod g → HField) : Prop where
  reach : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.xM i j = 0
  arms : ∀ u < g, ∀ i : ℕ, u ≤ i + H → i ≤ N → i + H ≤ N + u → ((i : ZMod g) ≠ 0 ∨ u ≠ H) →
    SkewExistenceAyb.ent h.xM i (N + u - H - i) = Φ u i
  blank : ∀ u < H, ∀ z : ℤ, (u : ℤ) - H ≤ z → z ≤ 0 → Φ u z = 0

namespace Lists

variable {h : Coequal F G N} {Φ : ℕ → ZMod g → HField}

/-- **The multipliers of the column agree below the width.** -/
theorem mu_agree (L : Lists h H g Φ) (M : Matched (D := D) (D' := D') h a l) (Hg : H < g)
    (ha : g ∣ a) (a0 : 0 < a) :
    ∀ y < l, coeff y (M.left.mu h.left) = coeff y (M.right.mu h.right) := by
  intro y hy
  have hN := M.lt_top
  have h0 : SkewExistenceAyb.ent h.xM a (N - (a + l - y)) = 0 := by
    by_cases c : y + H < l
    · exact L.reach _ _ (by omega)
    have e : N - (a + l - y) = N + (H - (l - y)) - H - a := by omega
    have az : (a : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
    rw [e, L.arms _ (by omega) a (by omega) (by omega) (by omega) (Or.inr (by omega)), az,
      (show Φ (H - (l - y)) 0 = 0 by
        simpa using L.blank _ (by omega) 0 (by omega) le_rfl)]
  rw [M.lower_row hy.le] at h0
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp h0).resolve_right (inv_ne_zero (chi_ne_zero _)))

/-- **The multipliers of the row agree below the width.** -/
theorem nu_agree (M : Matched (D := D) (D' := D') h a l)
    (hμ : ∀ y < l, coeff y (M.left.mu h.left) = coeff y (M.right.mu h.right)) :
    ∀ k < l, coeff k (M.left.nu h.left) = coeff k (M.right.nu h.right) := by
  intro k hk
  have c1 : PowerSeries.constantCoeff (M.left.mu h.left) ≠ 0 := by
    rw [(constantCoeff_nu M.left h.left).2]; exact one_ne_zero
  have c2 : PowerSeries.constantCoeff (M.right.mu h.right) ≠ 0 := by
    rw [(constantCoeff_nu M.right h.right).2]; exact one_ne_zero
  have hμ' : Agree (l - 1) (M.left.mu h.left) (M.right.mu h.right) := fun j hj =>
    hμ j (by omega)
  have hmul : Agree (l - 1) (M.left.nu h.left * M.left.mu h.left)
      (M.right.nu h.right * M.right.mu h.right) := fun j hj => M.nu_mul_mu j (by omega)
  have := hmul.mul (hμ'.inv c1 c2)
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ c1, mul_one, mul_assoc,
    PowerSeries.mul_inv_cancel _ c2, mul_one] at this
  exact this k (by omega)

end Lists

/-- The ambient difference in an item, expanded in the two local blocks. -/
theorem xM_local {h : Coequal F G N} (M : Matched (D := D) (D' := D') h a l) {x y : ℕ}
    (hx : x ≤ l) (hy : y ≤ l) :
    SkewExistenceAyb.ent h.xM (a + x) (N - (a + l - y))
      = (∑ p ∈ range (x + 1), ∑ q ∈ range (y + 1),
          coeff (x - p) (M.left.nu h.left) * coeff (y - q) (M.left.mu h.left)
            * SkewExistenceAyb.ent M.coequal.xM p q)
        + ∑ p ∈ range (x + 1), ∑ q ∈ range (y + 1),
          (coeff (x - p) (M.right.nu h.right) * coeff (y - q) (M.right.mu h.right)
              - coeff (x - p) (M.left.nu h.left) * coeff (y - q) (M.left.mu h.left))
            * (SkewExistenceAyb.ent (cM M.right.connected M.right.span_eq) p q
              - if p = 0 ∧ q = 0 then (chi M.left.connected)⁻¹ else 0) := by
  rw [h.ent_xM, M.right.local_block h.right h.span_right hx hy,
    M.left.local_block h.left h.span_left hx hy, M.chi_eq, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [M.coequal.ent_xM]
  ring

/-- The first row of an intrinsic word vanishes off the corner. -/
private theorem cM_row {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = l) {y : ℕ}
    (y0 : 0 < y) (yl : y < l) : SkewExistenceAyb.ent (cM hA hN) 0 y = 0 := by
  have cut : IsCut A 0 := by
    refine ⟨by omega, ?_⟩
    unfold heightB
    rw [SkewRestorationClock.Words.wordHeight, sum_range_one,
      SkewRestorationClock.Words.wordY_zero, SkewRestorationClock.Words.wordX_zero, sub_zero]
  have := cM_eq_zero_of_cut hA hN cut (i := 0) (j := l - y) le_rfl (by omega) (by omega)
  rwa [show l - (l - y) = y by omega] at this

/-- The last column of an intrinsic word vanishes off the corner. -/
private theorem cM_column {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = l) {x : ℕ}
    (x0 : 0 < x) (xl : x < l) : SkewExistenceAyb.ent (cM hA hN) x 0 = 0 := by
  have cut : IsCut A (l - 1) := by
    refine ⟨by omega, ?_⟩
    rw [← hN]
    exact (SkewRestorationClock.Words.closedWord_wordX_wordY hA).height_pred
  have := cM_eq_zero_of_cut hA hN cut (i := x) (j := l) (by omega) (by omega) le_rfl
  rwa [Nat.sub_self] at this

/-- The terms of the second sum of `xM_local` vanish for the entries read by the lists. -/
theorem xM_local_of_gauge {h : Coequal F G N} (M : Matched (D := D) (D' := D') h a l)
    (hμ : ∀ y < l, coeff y (M.left.mu h.left) = coeff y (M.right.mu h.right))
    (ν1 : ∀ s, 0 < s → s < g → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < g → coeff s (M.left.mu h.left) = 0) (gl : 2 * g ≤ l) {x y : ℕ}
    (hx : x ≤ l) (hy : y ≤ l)
    (edge : (x < l ∧ y < l) ∨ (x = l ∧ 0 < y ∧ y < g) ∨ (y = l ∧ 0 < x ∧ x < g)) :
    SkewExistenceAyb.ent h.xM (a + x) (N - (a + l - y))
      = ∑ p ∈ range (x + 1), ∑ q ∈ range (y + 1),
          coeff (x - p) (M.left.nu h.left) * coeff (y - q) (M.left.mu h.left)
            * SkewExistenceAyb.ent M.coequal.xM p q := by
  have hν := Lists.nu_agree M hμ
  rw [xM_local M hx hy, add_eq_left]
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  rw [mem_range] at hp hq
  have same : x - p < l → y - q < l →
      (coeff (x - p) (M.right.nu h.right) * coeff (y - q) (M.right.mu h.right)
        - coeff (x - p) (M.left.nu h.left) * coeff (y - q) (M.left.mu h.left)) = 0 :=
    fun c1 c2 => by rw [← hν _ c1, ← hμ _ c2, sub_self]
  rcases edge with ⟨c1, c2⟩ | ⟨rfl, y0, yg⟩ | ⟨rfl, x0, xg⟩
  · rw [same (by omega) (by omega), zero_mul]
  · rcases Nat.eq_zero_or_pos p with rfl | p0
    swap
    · rw [same (by omega) (by omega), zero_mul]
    by_cases c : q = y
    · subst c
      rw [ite_eq_right (by omega), sub_zero,
        cM_row M.right.connected M.right.span_eq y0 (by omega), mul_zero]
    have m1 := μ1 (y - q) (by omega) (by omega)
    rw [← hμ (y - q) (by omega), m1, mul_zero, mul_zero, sub_self, zero_mul]
  · rcases Nat.eq_zero_or_pos q with rfl | q0
    swap
    · rw [same (by omega) (by omega), zero_mul]
    by_cases c : p = x
    · subst c
      rw [ite_eq_right (by omega), sub_zero,
        cM_column M.right.connected M.right.span_eq x0 (by omega), mul_zero]
    have n1 := ν1 (x - p) (by omega) (by omega)
    rw [← hν (x - p) (by omega), n1, zero_mul, zero_mul, sub_self, zero_mul]

namespace Lists

variable {h : Coequal F G N} {Φ : ℕ → ZMod g → HField}

/-- **The intrinsic pair of an aligned item inherits the lists** (`subsec:full-domains`). -/
theorem item (L : Lists h H g Φ) (M : Matched (D := D) (D' := D') h a l) (Hg : H < g)
    (ha : g ∣ a) (a0 : 0 < a) (hl : g ∣ l) (gl : 2 * g ≤ l)
    (ν1 : ∀ s, 0 < s → s < g → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < g → coeff s (M.left.mu h.left) = 0) :
    Lists M.coequal H g Φ := by
  have hμ := L.mu_agree M Hg ha a0
  have hN := M.lt_top
  have block := fun {x y : ℕ} (hx : x ≤ l) (hy : y ≤ l) edge =>
    xM_local_of_gauge (g := g) M hμ ν1 μ1 gl (x := x) (y := y) hx hy edge
  have c0 := constantCoeff_nu M.left h.left
  have one : coeff 0 (M.left.nu h.left) = 1 ∧ coeff 0 (M.left.mu h.left) = 1 := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using c0
  -- the reach is inherited
  have reach : ∀ s x y, x + y = s → x + y + H < l →
      SkewExistenceAyb.ent M.coequal.xM x y = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro x y e c
      have b := block (x := x) (y := y) (by omega) (by omega) (Or.inl (by omega))
      rw [L.reach _ _ (by omega), sum_eq_single_of_mem x (self_mem_range_succ _) ?_,
        sum_eq_single_of_mem y (self_mem_range_succ _) ?_, Nat.sub_self, Nat.sub_self, one.1,
        one.2, one_mul, one_mul] at b
      · exact b.symm
      · intro q hq ne
        rw [mem_range] at hq
        rw [ih (x + q) (by omega) x q rfl (by omega), mul_zero]
      · intro p hp ne
        rw [mem_range] at hp
        refine sum_eq_zero fun q hq => ?_
        rw [mem_range] at hq
        rw [ih (p + q) (by omega) p q rfl (by omega), mul_zero]
  have vD : ∀ x y, x + y + H < l → SkewExistenceAyb.ent M.coequal.xM x y = 0 := fun x y c =>
    reach _ x y rfl c
  refine ⟨vD, fun u hu i h1 h2 h3 off => ?_, L.blank⟩
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hl
  have az : (a : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  obtain ⟨y, hy⟩ : ∃ y, y + i + H = l + u := ⟨l + u - H - i, by omega⟩
  rw [show l + u - H - i = y by omega]
  have edge : (i < l ∧ y < l) ∨ (i = l ∧ 0 < y ∧ y < g) ∨ (y = l ∧ 0 < i ∧ i < g) := by
    have il : i = l → u ≠ H := fun e => off.resolve_left (by rw [e, lz]; exact not_not.2 rfl)
    have i0 : i = 0 → u ≠ H := fun e =>
      off.resolve_left (by rw [e, Nat.cast_zero]; exact not_not.2 rfl)
    omega
  have yl : y ≤ l := by omega
  have b := block h2 yl edge
  have top : SkewExistenceAyb.ent h.xM (a + i) (N - (a + l - y)) = Φ u i := by
    rw [show N - (a + l - y) = N + u - H - (a + i) by omega,
      L.arms u hu (a + i) (by omega) (by omega) (by omega)
        (by rwa [Nat.cast_add, az, zero_add]),
      Nat.cast_add, az, zero_add]
  have low : ∀ p ≤ i, ∀ q ≤ y, (p ≠ i ∨ q ≠ y) →
      coeff (i - p) (M.left.nu h.left) * coeff (y - q) (M.left.mu h.left)
        * SkewExistenceAyb.ent M.coequal.xM p q = 0 := by
    intro p hp q hq ne
    by_cases c : p + q + H < l
    · rw [vD p q c, mul_zero]
    by_cases e : p = i
    · rw [μ1 (y - q) (by omega) (by omega), mul_zero, zero_mul]
    · rw [ν1 (i - p) (by omega) (by omega), zero_mul, zero_mul]
  rw [top, sum_eq_single_of_mem i (self_mem_range_succ _) ?_,
    sum_eq_single_of_mem y (self_mem_range_succ _) ?_, Nat.sub_self, Nat.sub_self, one.1,
    one.2, one_mul, one_mul] at b
  · exact b.symm
  · intro q hq ne
    rw [mem_range] at hq
    exact low i le_rfl q (by omega) (Or.inr ne)
  · intro p hp ne
    rw [mem_range] at hp
    refine sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    exact low p (by omega) q (by omega) (Or.inl ne)

end Lists

/-- **The entry near an end of an item** (`subsec:full-domains`): for a strict interval of an
aligned item starting below `g` or ending within `g` of the closing, the entry of the whole word,
the entry of the item's own word and the entry in the smallest domain agree. -/
theorem domEntry_near_end {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (hD : ItemOf A a l D) (hpos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (gl : g < l)
    (hl : g ∣ l)
    (aligned : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < span D →
      g < l' → g ∣ a' ∧ g ∣ l')
    (ν1 : ∀ s, 0 < s → s < g → coeff s (hD.nu hA) = 0)
    (μ1 : ∀ s, 0 < s → s < g → coeff s (hD.mu hA) = 0) {x j : ℕ} (x0 : 0 < x) (xj : x < j)
    (jl : j < l) (near : x < g ∨ l - j < g) :
    domEntry g A hA (a + x) (a + j) = SkewExistenceAyb.ent (cM hA hN) (a + x) (N - (a + j)) := by
  have g0 : 0 < g := by omega
  have Ds := hD.span_eq
  -- no item of the item's word wider than `g` contains a near interval
  have free : ∀ p q, p < q → q ≤ l → (p < g ∨ l - q < g) → ∀ a' l', ¬Wide D g p q a' l' := by
    rintro p q pq ql c a' l' ⟨I, hb, wide, h1, h2⟩
    obtain ⟨al, ll⟩ := aligned a' l' I hb wide
    have a1 := I.one_le
    have ga : g ≤ a' := Nat.le_of_dvd (by omega) al
    have dv : g ∣ l - (a' + l') := Nat.sub_add_eq l a' l' ▸ Nat.dvd_sub (Nat.dvd_sub hl al) ll
    have gap : g ≤ l - (a' + l') := Nat.le_of_dvd (by omega) dv
    omega
  have own : ∀ p q, p < q → q ≤ l → (p < g ∨ l - q < g) →
      domEntry g D hD.connected p q = SkewExistenceAyb.ent (cM hD.connected hD.span_eq) p (l - q) :=
    fun p q pq ql c => domEntry_root hD.connected hD.span_eq (free p q pq ql c)
  have W : Wide A g (a + x) (a + j) a l :=
    ⟨hpos, hD.lt_span, gl, by omega, by omega⟩
  have E := itemWord_spec hA W.1 W.2.1
  rw [domEntry_item hA (by omega) W, show a + x - a = x by omega, show a + j - a = j by omega,
    domEntry_congr E.connected hD.connected E.span_eq Ds (fun k hk => ?_) xj,
    own x j xj jl.le near]
  swap
  · exact ⟨(E.wordX_eq k hk).trans (hD.wordX_eq k hk).symm,
      (E.wordY_eq k hk).trans (hD.wordY_eq k hk).symm⟩
  refine (ent_cM_item hD hA hN x0 xj jl near ν1 μ1 fun p q px jq ql far => ?_).symm
  rw [← own p q (by omega) ql (by omega)]
  exact domEntry_large hD.connected (by omega) (by omega)

end SkewExistenceAyb.FullDiagonal
