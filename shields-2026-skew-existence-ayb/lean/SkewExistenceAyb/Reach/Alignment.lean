/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Active
import SkewExistenceAyb.Reach.Conjugation
import Mathlib.Data.ZMod.Basic

/-!
# The endpoints of a proper item are aligned

Formalizes the first assertion of `lem:proper-alignment` of
`shields-2026-skew-existence-ayb.tex`: a positive item `[a, a + l]` of width `l ≥ d` has
`d ∣ a` and `l ≡ c (mod d)`.  Only the leading list is used.  Also the case of the second
assertion in which the actual leading value at `b` is nonzero.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N a l e : ℕ}

/-- **Levels of an odd function on `ℤ / d`.**  If `B (ρ - x) = -B x` and the shift by `t`
preserves every nonzero value except possibly at one point, then `t` is a period of `B`. -/
theorem periodic_of_one_exception {d : ℕ} [NeZero d] {K : Type*} [Field K] [CharZero K]
    (B : ZMod d → K) (ρ t z₀ : ZMod d) (odd : ∀ x, B (ρ - x) = -B x)
    (shift : ∀ x, x ≠ z₀ → B x ≠ 0 → B (x + t) = B x) : ∀ x, B (x + t) = B x := by
  classical
  have level : ∀ v ≠ 0, v ≠ B z₀ → ∀ x, B (x + t) = v ↔ B x = v := by
    intro v hv hv0 x
    set L := Finset.univ.filter fun x => B x = v with hL
    have memL : ∀ y, y ∈ L ↔ B y = v := fun y => by simp [hL]
    have into : L.image (· + t) ⊆ L := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      rw [memL] at hz ⊢
      rw [shift z (fun c => hv0 (by rw [← hz, c])) (by rw [hz]; exact hv), hz]
    have eq : L.image (· + t) = L :=
      Finset.eq_of_subset_of_card_le into
        (Finset.card_image_of_injective _ (add_left_injective t)).ge
    constructor
    · intro hx
      have : x + t ∈ L.image (· + t) := by rw [eq, memL]; exact hx
      obtain ⟨z, hz, e⟩ := Finset.mem_image.mp this
      rw [← add_right_cancel e]; exact (memL z).mp hz
    · intro hx
      exact (memL _).mp (into (Finset.mem_image_of_mem _ ((memL x).mpr hx)))
  have all : ∀ v ≠ 0, ∀ x, B (x + t) = v ↔ B x = v := by
    intro v hv x
    by_cases c : v = B z₀
    swap
    · exact level v hv c x
    have nv : -v ≠ B z₀ := fun h => hv (by
      rw [← c] at h
      have : (2 : K) * v = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero)
    have flip : ∀ y, B y = v ↔ B (ρ - y) = -v := fun y => by rw [odd, neg_inj]
    have := level (-v) (neg_ne_zero.mpr hv) nv (ρ - x - t)
    rw [sub_add_cancel] at this
    rw [flip, flip, this, sub_sub]
  intro x
  by_cases hx : B x = 0
  · by_contra c
    rw [hx] at c
    have := (all _ c x).mp rfl
    exact c (this.symm.trans hx)
  · exact (all _ hx x).mpr rfl

/-- The height of the turned diagram. -/
theorem heightB_rotate_eq {A : Diagram} (hA : IsConnectedSkew A) {i : ℕ} (hi : i < span A) :
    heightB (rotate A) i = heightB A (span A - 1 - i) := by
  set M := span A with hM
  have e : ∀ t ≤ i, wordY (rotate A) t - wordX (rotate A) t
      = -(wordY A (M - t) - wordX A (M - t)) := by
    intro t ht
    rw [wordY_rotate hA (by omega), wordX_rotate hA (by omega), ← hM]
    ring
  have h1 : heightB (rotate A) i = -∑ t ∈ Finset.range (i + 1), (wordY A (M - t)
      - wordX A (M - t)) := by
    unfold heightB wordHeight
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t ht => e t (by
      have := Finset.mem_range.mp ht; omega)
  have h2 := sum_window (wordX A) (wordY A) (M - 1 - i) (i + 1)
  have h3 : wordHeight (wordX A) (wordY A) M = 0 := (closedWord_wordX_wordY hA).height_span
  have h4 : ∑ t ∈ Finset.range (i + 1), (wordY A (M - t) - wordX A (M - t))
      = ∑ t ∈ Finset.range (i + 1),
        (wordY A (M - 1 - i + 1 + t) - wordX A (M - 1 - i + 1 + t)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.mp ht
    rw [show M - (i + 1 - 1 - t) = M - 1 - i + 1 + t by omega]
  rw [h1, h4, h2, show M - 1 - i + (i + 1) = M by omega, h3]
  unfold heightB
  ring

/-- An item of a diagram, turned. -/
theorem ItemOf.turn {A D : Diagram} (h : ItemOf A a l D) (hA : IsConnectedSkew A)
    (hN : span A = N) : ItemOf (rotate A) (N - (a + l)) l (rotate D) := by
  have ha := h.one_le
  have hal : a + l < N := hN ▸ h.lt_span
  have hsp : span (rotate A) = N := (span_rotate (D := A)).trans hN
  refine ⟨isConnectedSkew_rotate h.connected, (span_rotate (D := D)).trans h.span_eq,
    by omega, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, fun k hk => ?_, fun k hk => ?_⟩
  · rw [heightB_rotate_eq hA (by omega), hN, show N - 1 - (N - (a + l) - 1) = a + l by omega]
    exact h.cut_right.2
  · rw [heightB_rotate_eq hA (by omega), hN, show N - 1 - (N - (a + l) + l) = a - 1 by omega]
    exact h.cut_left.2
  · rw [wordX_rotate h.connected (h.span_eq.symm ▸ hk), wordX_rotate hA (by omega), h.span_eq, hN,
      h.wordY_eq _ (Nat.sub_le _ _), show a + (l - k) = N - (N - (a + l) + k) by omega]
  · rw [wordY_rotate h.connected (h.span_eq.symm ▸ hk), wordY_rotate hA (by omega), h.span_eq, hN,
      h.wordX_eq _ (Nat.sub_le _ _), show a + (l - k) = N - (N - (a + l) + k) by omega]

namespace Coequal

variable {F G : Diagram}

theorem rx_rot (h : Coequal F G N) (i j : ℕ) : h.rot.rx i j = -h.rx i j := h.ent_rot _ _

theorem reachLE_rot {h : Coequal F G N} (r : h.ReachLE e) : h.rot.ReachLE e :=
  fun i j hi hj hij => by rw [h.ent_rot, r i j hi hj hij, neg_zero]

end Coequal

namespace Matched

variable {F G D D' : Diagram} {h : Coequal F G N}

/-- A matched item, turned. -/
theorem turn (M : Matched (D := D) (D' := D') h a l) :
    Matched (D := rotate D) (D' := rotate D') h.rot (N - (a + l)) l where
  left := M.left.turn h.left h.span_left
  right := M.right.turn h.right h.span_right
  chi_eq := (chi_rotate M.right.connected).trans
    (M.chi_eq.trans (chi_rotate M.left.connected).symm)

end Matched

/-- **The leading list of a comparison at reach `e`** (`subsec:proper-alignment`):
`f_0(i) = [X]_{i, i+e}` on the proper pairs is given by a cycle `B` on `ℤ / d` of least period
`d`, completed by zero at coincidence (`c = e`), where the values at `b ∣ i` are not prescribed.
`blank` is the blank `[-e, -1]` and `odd` the skewness `B (c - e - x) = -B x`. -/
structure LeadingCycle {F G : Diagram} (h : Coequal F G N) (e b c d : ℕ)
    (B : ZMod d → HField) : Prop where
  reach : h.ReachLE e
  lt_step : e < d
  step_dvd : d ∣ b
  pos : 0 < b
  span_eq : (N : ZMod d) = c
  values : ∀ i, 1 ≤ i → i + e < N → ¬ (c = e ∧ b ∣ i) → h.rx i (i + e) = B i
  blank : ∀ k, 1 ≤ k → k ≤ e → B (-(k : ZMod d)) = 0
  odd : ∀ x, B ((c : ZMod d) - e - x) = -B x
  least : ∀ t : ZMod d, (∀ x, B (x + t) = B x) → t = 0

namespace LeadingCycle

variable {F G D D' : Diagram} {h : Coequal F G N} {b c d : ℕ} {B : ZMod d → HField}

theorem turn (H : LeadingCycle h e b c d B) : LeadingCycle h.rot e b c d (-B) where
  reach := Coequal.reachLE_rot H.reach
  lt_step := H.lt_step
  step_dvd := H.step_dvd
  pos := H.pos
  span_eq := H.span_eq
  values i hi hiN hex := by rw [h.rx_rot, H.values i hi hiN hex, Pi.neg_apply]
  blank k hk hke := by rw [Pi.neg_apply, H.blank k hk hke, neg_zero]
  odd x := by rw [Pi.neg_apply, Pi.neg_apply, H.odd]
  least t ht := H.least t fun x => by simpa using ht x

/-- The start of a matched item of width at least `d` is a multiple of `d`. -/
theorem dvd_start (H : LeadingCycle h e b c d B) (M : Matched (D := D) (D' := D') h a l)
    (hl : d ≤ l) : d ∣ a := by
  have hed := H.lt_step
  have : NeZero d := ⟨by omega⟩
  have hdb : d ≤ b := Nat.le_of_dvd H.pos H.step_dvd
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  have ha := M.left.one_le
  rw [← ZMod.natCast_eq_zero_iff]
  refine H.least _ (periodic_of_one_exception B ((c : ZMod d) - e) (a : ZMod d)
    (if c = e then -(a : ZMod d) else 0) H.odd fun x hx hBx => ?_)
  have x0 : x ≠ 0 := by
    intro e0
    by_cases hc : c = e
    · have := H.odd 0
      rw [hc, sub_self, sub_zero] at this
      have h2 : (2 : HField) * B 0 = 0 := by linear_combination this
      exact hBx (e0 ▸ (mul_eq_zero.mp h2).resolve_left two_ne_zero)
    · rw [ite_eq_right hc] at hx
      exact hx e0
  set j := x.val with hj
  have hjx : (j : ZMod d) = x := ZMod.natCast_zmod_val x
  have hjd : j < d := ZMod.val_lt x
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun c0 => x0 (by rw [← hjx, c0, Nat.cast_zero])
  have hje : j + e < d := by
    by_contra c0
    refine hBx ?_
    have := H.blank (d - j) (by omega) (by omega)
    rwa [Nat.cast_sub hjd.le, ZMod.natCast_self, zero_sub, neg_neg, hjx] at this
  have shift := M.lead_shift H.reach (j := j) hj0 (by omega)
  have v1 := H.values j hj0 (by omega) fun c0 =>
    absurd (Nat.le_of_dvd hj0 c0.2) (by omega)
  have v2 := H.values (a + j) (by omega) (by omega) fun c0 => by
    rw [ite_eq_left c0.1] at hx
    have : ((a + j : ℕ) : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (H.step_dvd.trans c0.2)
    rw [Nat.cast_add, hjx] at this
    exact hx (eq_neg_of_add_eq_zero_right this)
  rw [v1, v2, Nat.cast_add, hjx, add_comm] at shift
  exact shift

/-- **`lem:proper-alignment`, the first assertion**: a positive item `[a, a + l]` of width
`l ≥ d` has `d ∣ a` and `l ≡ c (mod d)`. -/
theorem proper_alignment (H : LeadingCycle h e b c d B) (hD : ItemOf F a l D)
    (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (hl : d ≤ l) :
    d ∣ a ∧ (l : ZMod d) = c := by
  have hed := H.lt_step
  obtain ⟨D', M, -⟩ := h.reach_match_item H.reach hD hpos (by omega)
  have h1 := H.dvd_start M hl
  have h2 := H.turn.dvd_start M.turn hl
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  refine ⟨h1, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff] at h1 h2
  rw [Nat.cast_sub hlN.le, Nat.cast_add, h1, zero_add, H.span_eq, sub_eq_zero] at h2
  exact h2.symm

/-- **`lem:proper-alignment` at coincidence with a nonzero leading value at `b`**: if `c = e`,
`[X]_{b, b+e} ≠ 0` and `l > b + c`, then `b ∣ a` and `l ≡ c (mod b)`. -/
theorem proper_alignment_of_value (H : LeadingCycle h e b c d B) (hce : c = e)
    (hNb : (N : ZMod b) = c) (hv : h.rx b (b + e) ≠ 0) (hD : ItemOf F a l D)
    (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (hl : b + c < l) :
    b ∣ a ∧ (l : ZMod b) = c := by
  have hed := H.lt_step
  have hb := H.pos
  have hdb : d ≤ b := Nat.le_of_dvd H.pos H.step_dvd
  obtain ⟨D', M, -⟩ := h.reach_match_item H.reach hD hpos (by omega)
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  have start : ∀ {F G D D' : Diagram} {h : Coequal F G N} {B : ZMod d → HField} {a : ℕ},
      LeadingCycle h e b c d B → Matched (D := D) (D' := D') h a l → h.rx b (b + e) ≠ 0 →
        b ∣ a := by
    intro F G D D' h B a H M hv
    have : NeZero d := ⟨by omega⟩
    have hlN : a + l < N := h.span_left ▸ M.left.lt_span
    have ha := M.left.one_le
    by_contra c0
    have shift := M.lead_shift H.reach (j := b) hb (by omega)
    have v := H.values (a + b) (by omega) (by omega) fun c1 =>
      c0 ((Nat.dvd_add_left (dvd_refl b)).mp c1.2)
    have da : (a : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (H.dvd_start M (by omega))
    have db : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr H.step_dvd
    have B0 : B 0 = 0 := by
      have := H.odd 0
      rw [hce, sub_self, sub_zero] at this
      have h2 : (2 : HField) * B 0 = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [Nat.cast_add, da, db, add_zero, B0] at v
    exact hv (shift.symm.trans v)
  have h1 := start H M hv
  have h2 := start H.turn M.turn (by rw [h.rx_rot, neg_ne_zero]; exact hv)
  refine ⟨h1, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff] at h1 h2
  rw [Nat.cast_sub hlN.le, Nat.cast_add, h1, zero_add, hNb, sub_eq_zero] at h2
  exact h2.symm

end LeadingCycle

end SkewExistenceAyb
