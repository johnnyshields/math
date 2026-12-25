/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Nested
import SkewExistenceAyb.Prefix.Growth

/-!
# Every wide item is aligned, at every depth

`shields-2026-skew-existence-ayb.tex`, `subsec:full-domains`: `lem:proper-alignment` with
`(b, c, e) = (g, 0, H)` applied to the root and to the intrinsic pair of each longer item.

* `Chain`: the growth steps from `d` to `g` for the profiles.
* `Lists.wide`: a positive item of width larger than `g` has `g ∣ a`, `g ∣ l`, `2 g ≤ l`, both
  gauges one below `g`, and its intrinsic pair satisfies `Lists` with the same profiles.
* `Lists.aligned_inside`: the items of the intrinsic word of such an item are aligned too.
-/

namespace SkewExistenceAyb.FullDiagonal

open Finset SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {d g H N a l : ℕ} {F G D : Diagram} {Φ : ℕ → ZMod g → HField}

/-- The leading profile and the growth steps from `d` to `g` of the profiles, the data of
`lem:proper-alignment` which does not depend on the domain. -/
structure Chain (H d g : ℕ) (B : ZMod d → HField) (Φ : ℕ → ZMod g → HField) : Prop where
  lt : H < d
  dvd : d ∣ g
  lead : ∀ z, Φ 0 z = B (ZMod.castHom dvd (ZMod d) z)
  odd : ∀ i, B (-H - i) = -B i
  blank : ∀ k ≤ H, B (-(k : ZMod d)) = 0
  least : ∀ s, (∀ j, B (j + s) = B j) → s = 0
  growth : ∃ n D, Growth Φ H 0 d n D

/-- The growth steps in the form of `chain_of_stable` give `Growth`. -/
theorem growth_of_steps [NeZero g] (hHd : H < d) (hdg : d ∣ g) (n : ℕ) (δ : ℕ → ℕ)
    (δ0 : δ 0 = d) (δn : δ n = g) (hδ : ∀ i ≤ n, δ i ∣ g) (step : ∀ i < n, δ i ∣ δ (i + 1))
    (per : ∀ i (hi : i < n), ∀ s < δ i, ∀ z w : ZMod g,
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0 →
      (s ≠ H ∨ ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0) → Φ s (z + w) = Φ s z)
    (grow : ∀ i (hi : i < n), ∀ w : ZMod g, ZMod.castHom (hδ i hi.le) (ZMod (δ i)) w = 0 →
      (∀ s, 0 < s → s < δ i → ∀ z : ZMod g,
        (ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0 ∨ s ≠ H) → Φ s (z + w) = Φ s z) →
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0) :
    Growth Φ H 0 d n δ := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have dδ : ∀ i ≤ n, d ∣ δ i := by
    intro i
    induction i with
    | zero => intro _; rw [δ0]
    | succ i ih => intro hi; exact (ih (by omega)).trans (step i hi)
  -- the omitted class
  have omitted : ∀ i ≤ n, ∀ s < δ i, (((0 : ℕ) : ZMod (δ i)) - H + s = 0 ↔ s = H) := by
    intro i hi s hs
    have Hδ : H < δ i := lt_of_lt_of_le hHd
      (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (hδ i hi) g0) (dδ i hi))
    rw [Nat.cast_zero, zero_sub, neg_add_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt Hδ,
      Nat.mod_eq_of_lt hs, eq_comm]
  have val : ∀ i (hi : i ≤ n) (x : ZMod g),
      ZMod.castHom (hδ i hi) (ZMod (δ i)) x = (x.val : ZMod (δ i)) := fun i hi x => by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  refine ⟨δ0, δn, step, fun i hi v v0 hv x off => ?_, fun i hi t ht keep => ?_⟩
  · refine per i hi v hv x _ (by rw [map_natCast, ZMod.natCast_self]) ?_
    by_cases c : v = H
    · exact Or.inr fun q => off ⟨(omitted i hi.le v hv).2 c, (val i hi.le x).symm.trans q⟩
    · exact Or.inl c
  · have w := grow i hi (t : ZMod g)
      (by rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact ht)
      (fun s s0 hs z c => keep s s0 hs z fun q => ?_)
    · rwa [map_natCast, ZMod.natCast_eq_zero_iff] at w
    have e := (omitted i hi.le s hs).1 q.1
    exact c.elim (fun c => c ((val i hi.le z).trans q.2)) fun c => c e

namespace Lists

variable {h : Coequal F G N} {B : ZMod d → HField}

/-- **A wide item** (`subsec:full-domains`): it is aligned, its gauges are one below `g`, and its
intrinsic pair carries the same lists. -/
theorem wide [NeZero g] (L : Lists h H g Φ) (C : Chain H d g B Φ) (hN : (N : ZMod g) = 0)
    (hD : ItemOf F a l D) (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (gl : g < l) :
    g ∣ a ∧ g ∣ l ∧ 2 * g ≤ l ∧
      (∀ s, 0 < s → s < g → coeff s (hD.nu h.left) = 0) ∧
      (∀ s, 0 < s → s < g → coeff s (hD.mu h.left) = 0) ∧
      ∃ (D' : Diagram) (M : Matched (D := D) (D' := D') h a l), Lists M.coequal H g Φ := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Hg : H < g := lt_of_lt_of_le C.lt (Nat.le_of_dvd g0 C.dvd)
  have r : h.ReachLE H := fun i j _ _ hij => L.reach i j (by omega)
  have hdN : (N : ZMod d) = ((0 : ℕ) : ZMod d) := by
    rw [Nat.cast_zero, ZMod.natCast_eq_zero_iff]
    exact C.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 hN)
  have cyc : LeadingCycle h H g 0 d B := by
    refine ⟨r, C.lt, C.dvd, g0, hdN, fun i i1 iN off => ?_, fun k _ hk => C.blank k hk,
      fun x => by rw [Nat.cast_zero, zero_sub]; exact C.odd x, C.least⟩
    have e := L.arms 0 g0 i (by omega) (by omega) (by omega) (by
      by_cases c : (i : ZMod g) = 0
      · exact Or.inr fun q => off ⟨q, (ZMod.natCast_eq_zero_iff _ _).1 c⟩
      · exact Or.inl c)
    rw [C.lead, map_natCast] at e
    unfold Coequal.rx
    rw [show N - (i + H) = N + 0 - H - i by omega]
    exact e
  have full : FullLists h H g 0 Φ := by
    intro u hu i i1 ui iN il off
    have e := L.arms u hu i (by omega) il (by omega) (by
      by_cases c : (i : ZMod g) = 0
      · refine Or.inr fun q => off ⟨?_, c⟩
        rw [q, Nat.cast_zero, zero_sub, neg_add_cancel]
      · exact Or.inl c)
    unfold Coequal.rx
    rw [show N - (i + H - u) = N + u - H - i by omega]
    exact e
  obtain ⟨n, δ, Gr⟩ := C.growth
  obtain ⟨al, ll, two, ν1, μ1⟩ := cyc.proper_alignment_growth full Gr
    (by rw [Nat.cast_zero]; exact hN) hD hpos (by omega)
  have dl : g ∣ l := by
    rw [← ZMod.natCast_eq_zero_iff, ll, Nat.cast_zero]
  obtain ⟨D', M, -⟩ := h.reach_match_item r hD hpos (by omega)
  have two' : 2 * g ≤ l := by omega
  exact ⟨al, dl, two', ν1, μ1, D', M, L.item M Hg al hpos.one_le dl two' ν1 μ1⟩

/-- **The items inside a wide item are aligned**, so `domEntry_near_end` applies to every wide
item. -/
theorem aligned_inside [NeZero g] (L : Lists h H g Φ) (C : Chain H d g B Φ) (hN : (N : ZMod g) = 0)
    (hD : ItemOf F a l D) (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (gl : g < l)
    {a' l' : ℕ} (I : IsPositiveItem (wordX D) (wordY D) a' (a' + l')) (hb : a' + l' < span D)
    (gl' : g < l') : g ∣ a' ∧ g ∣ l' := by
  obtain ⟨-, dl, -, -, -, D', M, LD⟩ := L.wide C hN hD hpos gl
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dl
  obtain ⟨al, ll, -⟩ := LD.wide C lz (itemWord_spec M.left.connected I hb) I gl'
  exact ⟨al, ll⟩

/-- **The entry near an end of a wide item** agrees in the word, in the item and in the smallest
domain. -/
theorem near_end [NeZero g] (L : Lists h H g Φ) (C : Chain H d g B Φ) (hN : (N : ZMod g) = 0)
    (hD : ItemOf F a l D) (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (gl : g < l)
    {x j : ℕ} (x0 : 0 < x) (xj : x < j) (jl : j < l) (near : x < g ∨ l - j < g) :
    domEntry g F h.left (a + x) (a + j)
      = SkewExistenceAyb.ent (cM h.left h.span_left) (a + x) (N - (a + j)) := by
  obtain ⟨-, dl, -, ν1, μ1, -⟩ := L.wide C hN hD hpos gl
  exact domEntry_near_end h.left h.span_left hD hpos gl dl
    (fun a' l' I hb c => L.aligned_inside C hN hD hpos gl I hb c) ν1 μ1 x0 xj jl near

end Lists

end SkewExistenceAyb.FullDiagonal
