/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The charged sum of ages

The finite calculation of `subsec:charged-sum` in `shields-2026-skew-existence-ayb.tex`:
`eq:charged-sum` and `eq:charged-partner`, for an odd list `A` of length `M` whose support is
coprime to `M`, force `V = W = 0` when `A 1 = 0` (the least active index exceeds one), and also
when `A 1 ≠ 0` and some `A i` with `2 ≤ i ≤ M - 2` is nonzero.
-/

namespace SkewExistenceAyb.Coefficient

open Finset
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]

/-- A function on `ℤ` whose periods include `g` and a set coprime to `g` is constant. -/
private theorem const_of_periods (f : ℤ → K) (g : ℕ) (S : Finset ℕ) (hg : f.Periodic g)
    (hS : ∀ a ∈ S, f.Periodic a) (h : Nat.gcd g (S.gcd id) = 1) (z : ℤ) : f z = f 0 := by
  let H : AddSubgroup ℤ :=
    { carrier := {c | f.Periodic c}
      add_mem' := fun a b => a.add_period b
      zero_mem' := fun x => by rw [add_zero]
      neg_mem' := fun a => a.neg }
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic H
  have mem : ∀ c : ℤ, c ∈ H → d ∣ c := by
    intro c hc
    rw [hd, ← AddSubgroup.zmultiples_eq_closure] at hc
    exact Int.mem_zmultiples_iff.mp hc
  have dg : d.natAbs ∣ g := Int.natAbs_dvd_natAbs.mpr (mem g hg)
  have dS : d.natAbs ∣ S.gcd id :=
    dvd_gcd fun a ha => Int.natAbs_dvd_natAbs.mpr (mem a (hS a ha))
  have d1 : d.natAbs = 1 := Nat.dvd_one.mp (h ▸ Nat.dvd_gcd dg dS)
  have one : (1 : ℤ) ∈ H := by
    rw [hd, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff]
    exact Int.natAbs_dvd_natAbs.mp (by rw [d1]; exact one_dvd _)
  have p1 : f.Periodic 1 := one
  have := (p1.int_mul z) 0
  simpa using this

/-- A shift of a periodic function which preserves each nonzero value is a period. -/
private theorem periodic_of_levels (f : ℤ → K) (g a : ℕ) (hg0 : 0 < g) (hg : f.Periodic g)
    (h : ∀ z, f z ≠ 0 → f (z + a) = f z) : f.Periodic a := by
  have iter : ∀ z, f z ≠ 0 → ∀ n : ℕ, f (z + n * a) = f z := by
    intro z hz n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : z + ((n + 1 : ℕ) : ℤ) * a = z + n * a + a := by push_cast; ring
      rw [e, h _ (by rw [ih]; exact hz), ih]
  intro z
  by_cases hz : f z = 0
  swap
  · exact h z hz
  rw [hz]
  by_contra hc
  have e := iter _ hc (g - 1)
  have e2 : z + (a : ℤ) + ((g - 1 : ℕ) : ℤ) * a = z + (a : ℤ) * (g : ℤ) := by
    rw [Nat.cast_sub hg0]; push_cast; ring
  rw [e2] at e
  have := (hg.nat_mul a) z
  rw [this, hz] at e
  exact hc e.symm

/-- The data of `subsec:charged-sum`: an odd list `A` on `[0, M]` with coprime support, the lists
`W` and `V` with `W 0 = 0` and `V` odd about `(M - 1) / 2`, and the two families of equations. -/
structure ChargedData (M : ℕ) (A W V : ℕ → K) : Prop where
  three_le : 3 ≤ M
  zero : A 0 = 0
  odd : ∀ i ≤ M, A (M - i) = -A i
  coprime : Nat.gcd M (((range (M + 1)).filter fun i => A i ≠ 0).gcd id) = 1
  W_zero : W 0 = 0
  V_odd : ∀ i ≤ M - 1, V (M - 1 - i) = -V i
  /-- `eq:charged-sum` -/
  sum : ∀ i j, i < M - 1 → j < M - 1 → i + j ≤ M - 1 →
    (A i + A j) * W (i + j) =
      A i * W j + A j * W i - (if i + j = M - 2 then V i + V j else 0)
  /-- `eq:charged-partner` -/
  partner : ∀ i, 1 ≤ i → i < M - 1 → A i * (V 0 - V i) = A (i + 1) * (V 0 + V i)

namespace ChargedData

variable {M : ℕ} {A W V : ℕ → K} (h : ChargedData M A W V)
include h

/-- An uncharged split with first age `a`. -/
private theorem split {i j n : ℕ} (hn : i + j = n) (hi : i < M - 1) (hj : j < M - 1)
    (hle : n ≤ M - 1) (hne : n ≠ M - 2) :
    (A i + A j) * W n = A i * W j + A j * W i := by
  subst hn
  have := h.sum i j hi hj hle
  rwa [ite_eq_right hne, sub_zero] at this

/-- A charged split. -/
private theorem charged {i j : ℕ} (hn : i + j = M - 2) :
    (A i + A j) * W (M - 2) = A i * W j + A j * W i - (V i + V j) := by
  have h3 := h.three_le
  have := h.sum i j (by omega) (by omega) (by omega)
  rwa [ite_eq_left hn, hn] at this

/-- Every active age below `M - 2` has value zero. -/
private theorem active_zero {j : ℕ} (hj : j ≤ M - 3) (ha : A j ≠ 0) : W j = 0 := by
  have h3 := h.three_le
  have e := h.split (i := 0) (j := j) (n := j) (Nat.zero_add j) (by omega) (by omega) (by omega)
    (by omega)
  rw [h.zero, zero_add, zero_mul, zero_add, h.W_zero, mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left ha

private theorem inactive_of_ne {j : ℕ} (hj : j ≤ M - 3) (hw : W j ≠ 0) : A j = 0 :=
  by_contra fun c => hw (h.active_zero hj c)

/-- A clean split against an inactive age. -/
private theorem step {a i n : ℕ} (hn : i + a = n) (ha : A a ≠ 0) (hi : A i = 0) (haM : a < M - 1)
    (hiM : i < M - 1) (hle : n ≤ M - 1) (hne : n ≠ M - 2) : W n = W i := by
  have e := h.split (i := a) (j := i) (n := n) (by omega) haM hiM hle hne
  rw [hi, add_zero, zero_mul, add_zero] at e
  exact mul_left_cancel₀ ha e

/-- A nonzero level propagates upward by every fitting active shift. -/
private theorem level {a i : ℕ} (ha : A a ≠ 0) (hle : i + a ≤ M - 3) (hw : W i ≠ 0) :
    W (i + a) = W i := by
  have h3 := h.three_le
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun c => ha (c ▸ h.zero)
  exact h.step (a := a) rfl ha (h.inactive_of_ne (by omega) hw) (by omega) (by omega) (by omega)
    (by omega)

/-! ### The least active index exceeds one -/

private theorem odd_ne {i : ℕ} (hi : i ≤ M) (ha : A i ≠ 0) : A (M - i) ≠ 0 := by
  rw [h.odd i hi]; exact neg_ne_zero.mpr ha

/-- The case `A (l + 1) = 0` for the least active index `l > 1`. -/
private theorem case_gap {l : ℕ} (hl : 2 ≤ l) (hlM : 2 * l + 1 ≤ M) (hAl : A l ≠ 0)
    (hlow : ∀ i < l, A i = 0) (hgap : A (l + 1) = 0) :
    (∀ i ≤ M - 3, W i = 0) ∧ W (M - 1) = 0 := by
  classical
  have h3 := h.three_le
  -- the first active age with another value
  have hMl : A (M - l) = -A l := h.odd l (by omega)
  have ex : ∃ t, A t ≠ 0 ∧ A t ≠ A l := by
    refine ⟨M - l, h.odd_ne (by omega) hAl, fun c => ?_⟩
    rw [hMl] at c
    exact hAl (CharZero.neg_eq_self_iff.mp c)
  set t := Nat.find ex with ht
  obtain ⟨hAt, htne⟩ := Nat.find_spec ex
  rw [← ht] at hAt htne
  have htmin : ∀ i < t, A i ≠ 0 → A i = A l := by
    intro i hi ha
    by_contra c
    exact Nat.find_min ex hi ⟨ha, c⟩
  have htMl : t ≤ M - l :=
    Nat.find_min' ex ⟨h.odd_ne (by omega) hAl, fun c => by
      rw [hMl] at c
      exact hAl (CharZero.neg_eq_self_iff.mp c)⟩
  have htl : l + 2 ≤ t := by
    rcases lt_trichotomy t l with c | c | c
    · exact absurd (hlow t c) hAt
    · exact absurd (congrArg A c) htne
    · have : t ≠ l + 1 := fun e => hAt (e ▸ hgap)
      omega
  set p := M - t with hp
  have hAp : A p = -A t := h.odd t (by omega)
  have hApne : A p ≠ 0 := by rw [hAp]; exact neg_ne_zero.mpr hAt
  have hpl : l ≤ p := by omega
  have hpM : p ≤ M - 3 := by omega
  have hWp : W p = 0 := h.active_zero hpM hApne
  have per : ∀ i, i + p ≤ M - 3 → W (i + p) = W i := by
    intro i hi
    have e := h.split (i := p) (j := i) (n := i + p) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rw [hWp, mul_zero, add_zero] at e
    by_cases hAi : A i = 0
    · rw [hAi, add_zero] at e
      exact mul_left_cancel₀ hApne e
    have hWi : W i = 0 := h.active_zero (by omega) hAi
    have hval : A i = A l := htmin i (by omega) hAi
    have hsum : A p + A i ≠ 0 := by
      rw [hAp, hval, neg_add_eq_sub, sub_ne_zero]
      exact htne.symm
    rw [hWi, mul_zero] at e
    rw [hWi]
    exact (mul_eq_zero.mp e).resolve_left hsum
  -- reduction modulo `p`
  have perMod : ∀ i ≤ M - 3, W i = W (i % p) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.lt_or_ge i p with c | c
      · rw [Nat.mod_eq_of_lt c]
      have e := per (i - p) (by omega)
      rw [Nat.sub_add_cancel c] at e
      rw [e, ih (i - p) (by omega) (by omega), ← Nat.mod_eq_sub_mod c]
  have hp0 : 0 < p := by omega
  set u : ℤ → K := fun z => W (z % (p : ℤ)).toNat with hu
  have uper : u.Periodic p := fun z => by simp only [hu, Int.add_emod_right]
  have uval : ∀ n : ℕ, u n = W (n % p) := by
    intro n
    simp only [hu, ← Int.natCast_mod, Int.toNat_natCast]
  have ulam : u.Periodic l := by
    refine periodic_of_levels u p l hp0 uper fun z hz => ?_
    obtain ⟨r, hr, hzr⟩ : ∃ r : ℕ, r < p ∧ z % (p : ℤ) = r := by
      have h1 := Int.emod_nonneg z (show (p : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos z (show (0 : ℤ) < p by omega)
      exact ⟨(z % (p : ℤ)).toNat, by omega, by omega⟩
    have uz : u z = W r := by simp only [hu, hzr, Int.toNat_natCast]
    have uzl : u (z + l) = u ((r + l : ℕ) : ℤ) := by
      simp only [hu]
      rw [Nat.cast_add, ← hzr, Int.emod_add_emod]
    rw [uz] at hz ⊢
    rw [uzl, uval, ← perMod (r + l) (by omega)]
    exact h.level hAl (by omega) hz
  set g := Nat.gcd p l with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hp0
  have hgl : g ≤ l := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have ug : u.Periodic g := by
    have e : (g : ℤ) = p * Nat.gcdA p l + l * Nat.gcdB p l := by
      rw [hg, Nat.gcd_eq_gcd_ab]
    rw [e, mul_comm (p : ℤ), mul_comm (l : ℤ)]
    exact (uper.int_mul _).add_period (ulam.int_mul _)
  have modg : ∀ i ≤ M - 3, W i = W (i % g) := by
    intro i hi
    have hmod : i % g < p := lt_of_lt_of_le (Nat.mod_lt _ hg0) (by omega)
    have e1 : u i = W i := by rw [uval, ← perMod i hi]
    have e2 : u ((i % g : ℕ) : ℤ) = W (i % g) := by rw [uval, Nat.mod_eq_of_lt hmod]
    rw [← e1, ← e2, Int.natCast_mod]
    have := (ug.int_mul ((i : ℤ) / g)) ((i : ℤ) % g)
    rw [← this]
    congr 1
    rw [mul_comm]
    exact (Int.emod_add_mul_ediv _ _).symm
  set w : ℤ → K := fun z => W (z % (g : ℤ)).toNat with hw
  have wper : w.Periodic g := fun z => by simp only [hw, Int.add_emod_right]
  have wval : ∀ n : ℕ, w n = W (n % g) := by
    intro n
    simp only [hw, ← Int.natCast_mod, Int.toNat_natCast]
  have wW : ∀ n ≤ M - 3, w n = W n := fun n hn => by rw [wval, ← modg n hn]
  -- the two splits at `M - 1`
  have WL1 : W (M - 1) = W (M - 1 - l) := by
    have hA : A (M - 1 - l) = 0 := by
      rw [show M - 1 - l = M - (l + 1) by omega, h.odd _ (by omega), hgap, neg_zero]
    exact h.step (a := l) (i := M - 1 - l) (by omega) hAl hA (by omega) (by omega) le_rfl
      (by omega)
  have WL2 : W (M - 1) = W (l - 1) :=
    h.step (a := M - l) (i := l - 1) (by omega) (h.odd_ne (by omega) hAl) (hlow _ (by omega))
      (by omega) (by omega) le_rfl (by omega)
  have shift : ∀ a ≤ M, A a ≠ 0 → w.Periodic a := by
    intro a haM ha
    have hal : a ≤ M - l := by
      by_contra c
      exact h.odd_ne haM ha (hlow _ (by omega))
    have ha1 : a ≠ M - l - 1 := by
      intro e
      apply ha
      rw [e, show M - l - 1 = M - (l + 1) by omega, h.odd _ (by omega), hgap, neg_zero]
    rcases Nat.lt_or_ge a (M - l - 1) with c | c
    · refine periodic_of_levels w g a hg0 wper fun z hz => ?_
      obtain ⟨r, hr, hzr⟩ : ∃ r : ℕ, r < g ∧ z % (g : ℤ) = r := by
        have h1 := Int.emod_nonneg z (show (g : ℤ) ≠ 0 by omega)
        have h2 := Int.emod_lt_of_pos z (show (0 : ℤ) < g by omega)
        exact ⟨(z % (g : ℤ)).toNat, by omega, by omega⟩
      have wz : w z = W r := by simp only [hw, hzr, Int.toNat_natCast]
      have wza : w (z + a) = w ((r + a : ℕ) : ℤ) := by
        simp only [hw]
        rw [Nat.cast_add, ← hzr, Int.emod_add_emod]
      rw [wz] at hz ⊢
      rw [wza, wW _ (by omega)]
      exact h.level ha (by omega) hz
    have e : a = M - l := by omega
    have other : ∀ r < l, r ≠ l - 2 → w ((r + a : ℕ) : ℤ) = w r := by
      intro r hr hr2
      rcases eq_or_ne r (l - 1) with c1 | c1
      · have e1 : w ((r + a : ℕ) : ℤ) = w ((M - 1 - l : ℕ) : ℤ) := by
          rw [wval, wval]
          have : r + a = M - 1 - l + l := by omega
          have hdl : g ∣ l := by rw [hg]; exact Nat.gcd_dvd_right p l
          rw [this, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdl, add_zero, Nat.mod_mod]
        rw [e1, wW _ (by omega), wW _ (by omega), c1, ← WL1, WL2]
      · rw [wW _ (by omega), wW _ (by omega)]
        exact h.step (a := a) (i := r) rfl ha (hlow r hr) (by omega) (by omega) (by omega)
          (by omega)
    have diff : (fun z => w (z + a) - w z).Periodic g := fun z => by
      change w (z + g + a) - w (z + g) = w (z + a) - w z
      rw [add_right_comm, wper, wper]
    have total : ∑ r ∈ range g, (w ((r : ℤ) + a) - w r) = 0 := by
      have s1 : ∀ n : ℕ, ∑ r ∈ range g, w ((r : ℤ) + n) = ∑ r ∈ range g, w r := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [← ih]
          have e1 := sum_range_succ' (fun r => w ((r : ℤ) + n)) g
          have e2 := sum_range_succ (fun r => w ((r : ℤ) + n)) g
          have e3 : w ((g : ℤ) + n) = w (((0 : ℕ) : ℤ) + n) := by
            rw [Nat.cast_zero, zero_add, add_comm, wper]
          rw [e2, e3] at e1
          have e4 := add_right_cancel e1
          rw [e4]
          exact sum_congr rfl fun r _ => by
            congr 1; push_cast; ring
      rw [sum_sub_distrib, s1, sub_self]
    have each : ∀ r ∈ range g, w ((r : ℤ) + a) - w r = 0 := by
      set r0 := (l - 2) % g with hr0
      have r0g : r0 ∈ range g := mem_range.mpr (Nat.mod_lt _ hg0)
      have others : ∀ r ∈ range g, r ≠ r0 → w ((r : ℤ) + a) - w r = 0 := by
        intro r hr hne
        have hr' := mem_range.mp hr
        have : r ≠ l - 2 := fun c2 => hne (by rw [hr0, ← c2, Nat.mod_eq_of_lt hr'])
        rw [← Nat.cast_add, other r (by omega) this, sub_self]
      intro r hr
      by_cases hne : r = r0
      · rw [sum_eq_single r0 others (fun c2 => absurd r0g c2)] at total
        rw [hne]; exact total
      · exact others r hr hne
    intro z
    have h1 := Int.emod_nonneg z (show (g : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos z (show (0 : ℤ) < g by omega)
    have e1 := each (z % (g : ℤ)).toNat (mem_range.mpr (by omega))
    rw [Int.toNat_of_nonneg h1] at e1
    have e2 := (diff.int_mul (z / (g : ℤ))) (z % (g : ℤ))
    rw [Int.cast_id, mul_comm, Int.emod_add_mul_ediv z g] at e2
    exact sub_eq_zero.mp (e2.trans e1)
  -- the support is coprime to `g`
  have cop : Nat.gcd g ((((range (M + 1)).filter fun i => A i ≠ 0)).gcd id) = 1 := by
    set S := (range (M + 1)).filter fun i => A i ≠ 0 with hS
    have mem : ∀ a, a ≤ M → A a ≠ 0 → S.gcd id ∣ a := fun a haM ha =>
      gcd_dvd (f := id) (by rw [hS, mem_filter, mem_range]; exact ⟨by omega, ha⟩)
    have dM : S.gcd id ∣ M := by
      have := Nat.dvd_add (mem l (by omega) hAl) (mem (M - l) (by omega) (h.odd_ne (by omega) hAl))
      rwa [show l + (M - l) = M by omega] at this
    have : S.gcd id = 1 := by
      have := h.coprime
      rw [← hS, Nat.gcd_eq_right dM] at this
      exact this
    rw [this, Nat.gcd_one_right]
  have zero : ∀ z, w z = 0 := by
    intro z
    have := const_of_periods w g _ wper (fun a ha => shift a
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ha).1)) (mem_filter.mp ha).2) cop z
    rw [this, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, wval, Nat.zero_mod, h.W_zero]
  have low : ∀ i ≤ M - 3, W i = 0 := fun i hi => by rw [← wW i hi, zero]
  exact ⟨low, by rw [WL2, low _ (by omega)]⟩

/-- The case `A (l + 1) ≠ 0` with `M ≥ 2 l + 2`. -/
private theorem case_nogap {l : ℕ} (hl : 2 ≤ l) (hlM : 2 * l + 2 ≤ M) (hAl : A l ≠ 0)
    (hlow : ∀ i < l, A i = 0) (hgap : A (l + 1) ≠ 0) :
    (∀ i ≤ M - 3, W i = 0) ∧ W (M - 1) = 0 := by
  have h3 := h.three_le
  have hMl : A (M - l) ≠ 0 := h.odd_ne (by omega) hAl
  have hMl1 : A (M - (l + 1)) ≠ 0 := h.odd_ne (by omega) hgap
  have small : ∀ i, i ≤ l - 2 → W i = 0 := by
    have eq : ∀ j, j + 3 ≤ l → W j = W (j + 1) := by
      intro j hj
      have e1 : W (M - l + j) = W j :=
        h.step (a := M - l) (i := j) (by omega) hMl (hlow _ (by omega)) (by omega) (by omega)
          (by omega) (by omega)
      have e2 : W (M - l + j) = W (j + 1) :=
        h.step (a := M - (l + 1)) (i := j + 1) (by omega) hMl1 (hlow _ (by omega)) (by omega)
          (by omega) (by omega) (by omega)
      rw [← e1, e2]
    intro i
    induction i with
    | zero => intro _; exact h.W_zero
    | succ i ih =>
      intro hi
      rw [← eq i (by omega)]
      exact ih (by omega)
  have Wl2 : W (l - 2) = 0 := small _ le_rfl
  have Wl1 : W (l - 1) = 0 := by
    have e1 : W (2 * l - 1) = W (l - 1) :=
      h.step (a := l) (i := l - 1) (by omega) hAl (hlow _ (by omega)) (by omega) (by omega)
        (by omega) (by omega)
    have e2 : W (2 * l - 1) = W (l - 2) :=
      h.step (a := l + 1) (i := l - 2) (by omega) hgap (hlow _ (by omega)) (by omega) (by omega)
        (by omega) (by omega)
    rw [← e1, e2, Wl2]
  have WL : W (M - 1) = 0 := by
    have : W (M - 1) = W (l - 1) :=
      h.step (a := M - l) (i := l - 1) (by omega) hMl (hlow _ (by omega)) (by omega) (by omega)
        le_rfl (by omega)
    rw [this, Wl1]
  refine ⟨fun j => ?_, WL⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_contra hw
    have hAj : A j = 0 := h.inactive_of_ne hj hw
    have hjl : l < j := by
      rcases lt_trichotomy j l with c | c | c
      · rcases Nat.lt_or_ge j (l - 1) with c1 | c1
        · exact absurd (small j (by omega)) hw
        · exact absurd (show W j = 0 by rw [show j = l - 1 by omega]; exact Wl1) hw
      · exact absurd (c ▸ hAj) hAl
      · exact c
    have pair : ∀ i, 0 < i → i < j → A i = -A (j - i) := by
      intro i hi hij
      have e := h.split (i := i) (j := j - i) (n := j) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      rw [ih (j - i) (by omega) (by omega), ih i hij (by omega), mul_zero, mul_zero,
        add_zero] at e
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_right hw)
    have hA1 : A (j - 1) = 0 := by
      have := pair 1 (by omega) (by omega)
      rw [hlow 1 (by omega)] at this
      exact neg_eq_zero.mp this.symm
    have hj2 : j ≤ M - l - 2 := by
      by_contra c
      rcases lt_trichotomy j (M - l) with c1 | c1 | c1
      · exact hMl1 (show A (M - (l + 1)) = 0 by
          rw [show M - (l + 1) = j by omega]; exact hAj)
      · exact hMl (c1 ▸ hAj)
      · have : W j = W (j - (M - l)) :=
          h.step (a := M - l) (i := j - (M - l)) (by omega) hMl (hlow _ (by omega)) (by omega)
            (by omega) (by omega) (by omega)
        exact hw (by rw [this, small _ (by omega)])
    rcases lt_or_eq_of_le hj2 with c | c
    · have e1 : W (j + l) = W j :=
        h.step (a := l) (i := j) rfl hAl hAj (by omega) (by omega) (by omega) (by omega)
      have e2 : W (j + l) = W (j - 1) :=
        h.step (a := l + 1) (i := j - 1) (by omega) hgap hA1 (by omega) (by omega) (by omega)
          (by omega)
      exact hw (by rw [← e1, e2, ih (j - 1) (by omega) (by omega)])
    · have : W (M - 1) = W j :=
        h.step (a := l + 1) (i := j) (by omega) hgap hAj (by omega) (by omega) le_rfl (by omega)
      exact hw (by rw [← this, WL])

/-- The case `M = 2 l + 1`, where only `l` and `l + 1` are active. -/
private theorem case_short {l : ℕ} (hl : 2 ≤ l) (hlM : M = 2 * l + 1) (hAl : A l ≠ 0)
    (hlow : ∀ i < l, A i = 0) : (∀ i ≤ M - 1, W i = 0) ∧ ∀ i ≤ M - 1, V i = 0 := by
  have h3 := h.three_le
  have hA1 : A (l + 1) = -A l := by
    rw [show l + 1 = M - l by omega, h.odd _ (by omega)]
  have hAl1 : A (l + 1) ≠ 0 := by rw [hA1]; exact neg_ne_zero.mpr hAl
  have small : ∀ i, i ≤ l - 2 → W i = 0 := by
    have eq : ∀ j, j + 3 ≤ l → W j = W (j + 1) := by
      intro j hj
      have e1 : W (l + 1 + j) = W j :=
        h.step (a := l + 1) (i := j) (by omega) hAl1 (hlow _ (by omega)) (by omega) (by omega)
          (by omega) (by omega)
      have e2 : W (l + 1 + j) = W (j + 1) :=
        h.step (a := l) (i := j + 1) (by omega) hAl (hlow _ (by omega)) (by omega) (by omega)
          (by omega) (by omega)
      rw [← e1, e2]
    intro i
    induction i with
    | zero => intro _; exact h.W_zero
    | succ i ih =>
      intro hi
      rw [← eq i (by omega)]
      exact ih (by omega)
  have mid : ∀ r, r ≤ l - 2 → W (r + l) = 0 := by
    intro r hr
    have : W (r + l) = W r :=
      h.step (a := l) (i := r) rfl hAl (hlow _ (by omega)) (by omega) (by omega) (by omega)
        (by omega)
    rw [this, small r hr]
  have Wl : W l = 0 := h.active_zero (by omega) hAl
  have WL : W (M - 1) = W (l - 1) :=
    h.step (a := l + 1) (i := l - 1) (by omega) hAl1 (hlow _ (by omega)) (by omega) (by omega)
      le_rfl (by omega)
  -- the partner equations
  have V0 : V 0 = 0 := by
    have e := h.partner l (by omega) (by omega)
    rw [hA1] at e
    have : (2 : K) * A l * V 0 = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hAl)
  have Vl1 : V (l - 1) = 0 := by
    have e := h.partner (l - 1) (by omega) (by omega)
    rw [hlow (l - 1) (by omega), zero_mul, show l - 1 + 1 = l by omega, V0, zero_add] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hAl
  have Vsmall : ∀ i ≤ l - 2, V i = 0 := by
    intro i
    induction i with
    | zero => intro _; exact V0
    | succ i ih =>
      intro hi
      have e := h.charged (i := i) (j := M - 2 - i) (by omega)
      have hv : V (M - 2 - i) = -V (i + 1) := by
        rw [show M - 2 - i = M - 1 - (i + 1) by omega, h.V_odd _ (by omega)]
      have ha : A (M - 2 - i) = 0 := by
        rw [show M - 2 - i = M - (i + 2) by omega, h.odd _ (by omega), hlow _ (by omega),
          neg_zero]
      rw [hlow i (by omega), ha, hv, ih (by omega), add_zero, zero_mul, zero_mul, zero_mul,
        add_zero, zero_sub, zero_add, neg_neg] at e
      exact e.symm
  have Vl : V l = 0 := by
    have := h.V_odd l (by omega)
    rw [show M - 1 - l = l by omega] at this
    exact CharZero.eq_neg_self_iff.mp this
  have Wtop : W (M - 2) = 0 := by
    have e := h.charged (i := l - 2) (j := l + 1) (by omega)
    have hv : V (l + 1) = 0 := by
      rw [show l + 1 = M - 1 - (l - 1) by omega, h.V_odd _ (by omega), Vl1, neg_zero]
    rw [hlow (l - 2) (by omega), zero_add, small _ le_rfl, Vsmall _ le_rfl, hv, zero_mul,
      zero_add, mul_zero, add_zero, sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hAl1
  have Wl1 : W (l - 1) = 0 := by
    have e := h.charged (i := l - 1) (j := l) (by omega)
    rw [hlow (l - 1) (by omega), Wtop, Wl, Vl1, Vl, mul_zero, zero_mul, zero_add, add_zero,
      sub_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hAl
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rcases (show i ≤ l - 2 ∨ i = l - 1 ∨ i = l ∨ (l + 1 ≤ i ∧ i ≤ M - 3) ∨ i = M - 2 ∨ i = M - 1
        by omega) with c | c | c | c | c | c
    · exact small i c
    · rw [c, Wl1]
    · rw [c, Wl]
    · have := mid (i - l) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    · rw [c, Wtop]
    · rw [c, WL, Wl1]
  · have half : ∀ j ≤ l, V j = 0 := by
      intro j hj
      rcases (show j ≤ l - 2 ∨ j = l - 1 ∨ j = l by omega) with c | c | c
      · exact Vsmall j c
      · rw [c, Vl1]
      · rw [c, Vl]
    rcases Nat.lt_or_ge l i with c | c
    · have := h.V_odd (M - 1 - i) (by omega)
      rw [show M - 1 - (M - 1 - i) = i by omega, half (M - 1 - i) (by omega), neg_zero] at this
      exact this
    · exact half i c

/-- The second part of the calculation when the least active index `l` exceeds one: from the
vanishing of `W` away from `M - 2` to `V = W = 0`. -/
private theorem finish {l : ℕ} (hl : 2 ≤ l) (hlM : 2 * l + 1 ≤ M) (hAl : A l ≠ 0)
    (hlow : ∀ i < l, A i = 0) (low : ∀ i ≤ M - 3, W i = 0) (WL : W (M - 1) = 0) :
    (∀ i ≤ M - 1, W i = 0) ∧ ∀ i ≤ M - 1, V i = 0 := by
  have h3 := h.three_le
  have A1 : A 1 = 0 := hlow 1 (by omega)
  set w := W (M - 2) with hw
  have diff : ∀ i, i < M - 1 → V i - V (i + 1) = -(A i - A (i + 2)) * w := by
    intro i hi
    have e := h.charged (i := i) (j := M - 2 - i) (by omega)
    have hv : V (M - 2 - i) = -V (i + 1) := by
      rw [show M - 2 - i = M - 1 - (i + 1) by omega, h.V_odd _ (by omega)]
    have ha : A (M - 2 - i) = -A (i + 2) := by
      rw [show M - 2 - i = M - (i + 2) by omega, h.odd _ (by omega)]
    have p1 : A i * W (M - 2 - i) = 0 := by
      rcases Nat.eq_zero_or_pos i with c | c
      · rw [c, h.zero, zero_mul]
      · rw [low _ (by omega), mul_zero]
    have p2 : A (M - 2 - i) * W i = 0 := by
      rcases Nat.lt_or_ge i (M - 2) with c | c
      · rw [low _ (by omega), mul_zero]
      · rw [show M - 2 - i = 0 by omega, h.zero, zero_mul]
    rw [p1, p2, hv, ha, ← hw] at e
    linear_combination e
  have formula : ∀ i ≤ M - 1, V i = V 0 - (A i + A (i + 1)) * w := by
    intro i
    induction i with
    | zero => intro _; rw [h.zero, zero_add, A1]; ring
    | succ i ih =>
      intro hi
      have e := diff i (by omega)
      rw [ih (by omega)] at e
      linear_combination -e
  have V0 : V 0 = 0 := by
    have e1 := h.V_odd 0 (by omega)
    rw [Nat.sub_zero] at e1
    have e2 := formula (M - 1) le_rfl
    have a1 : A (M - 1) = 0 := by rw [h.odd 1 (by omega), A1, neg_zero]
    have a2 : A (M - 1 + 1) = 0 := by
      rw [show M - 1 + 1 = M - 0 by omega, h.odd 0 (by omega), h.zero, neg_zero]
    rw [a1, a2, add_zero, zero_mul, sub_zero, e1] at e2
    exact CharZero.neg_eq_self_iff.mp e2
  have w0 : w = 0 := by
    have e := h.partner (l - 1) (by omega) (by omega)
    rw [hlow (l - 1) (by omega), zero_mul, show l - 1 + 1 = l by omega, V0, zero_add] at e
    have f := formula (l - 1) (by omega)
    rw [hlow (l - 1) (by omega), show l - 1 + 1 = l by omega, zero_add, V0, zero_sub,
      (mul_eq_zero.mp e.symm).resolve_left hAl, eq_comm, neg_eq_zero] at f
    exact (mul_eq_zero.mp f).resolve_left hAl
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rcases (show i ≤ M - 3 ∨ i = M - 2 ∨ i = M - 1 by omega) with c | c | c
    · exact low i c
    · rw [c, ← hw, w0]
    · rw [c, WL]
  · rw [formula i hi, V0, w0, mul_zero, sub_zero]

/-- **`subsec:charged-sum`, least active index above one.** -/
theorem eq_zero_of_apply_one (h1 : A 1 = 0) :
    (∀ i ≤ M - 1, W i = 0) ∧ ∀ i ≤ M - 1, V i = 0 := by
  classical
  have h3 := h.three_le
  have AM : A M = 0 := by
    have := h.odd M le_rfl
    rw [Nat.sub_self, h.zero] at this
    exact neg_eq_zero.mp this.symm
  have ex : ∃ i, i ≤ M ∧ A i ≠ 0 := by
    by_contra c
    push Not at c
    have e : (range (M + 1)).filter (fun i => A i ≠ 0) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i hi => ?_
      rw [not_not]
      exact c i (Nat.lt_succ_iff.mp (mem_range.mp hi))
    have := h.coprime
    rw [e, gcd_empty] at this
    change Nat.gcd M 0 = 1 at this
    rw [Nat.gcd_zero_right] at this
    omega
  set l := Nat.find ex with hl
  obtain ⟨hlM, hAl⟩ := Nat.find_spec ex
  rw [← hl] at hlM hAl
  have hlow : ∀ i < l, A i = 0 := by
    intro i hi
    by_contra c
    exact Nat.find_min ex hi ⟨by omega, c⟩
  have hl2 : 2 ≤ l := by
    have h0 : l ≠ 0 := fun c => hAl (by rw [c, h.zero])
    have h1' : l ≠ 1 := fun c => hAl (by rw [c, h1])
    omega
  have hlne : l ≠ M := fun c => hAl (by rw [c, AM])
  have hlle : l ≤ M - l := Nat.find_min' ex ⟨by omega, h.odd_ne hlM hAl⟩
  have hne : l ≠ M - l := by
    intro c
    have e := h.odd l hlM
    rw [← c] at e
    exact hAl (CharZero.eq_neg_self_iff.mp e)
  have hlM' : 2 * l + 1 ≤ M := by omega
  by_cases hgap : A (l + 1) = 0
  · obtain ⟨low, WL⟩ := h.case_gap hl2 hlM' hAl hlow hgap
    exact h.finish hl2 hlM' hAl hlow low WL
  rcases (show M = 2 * l + 1 ∨ 2 * l + 2 ≤ M by omega) with c | c
  · exact h.case_short hl2 c hAl hlow
  · obtain ⟨low, WL⟩ := h.case_nogap hl2 c hAl hlow hgap
    exact h.finish hl2 hlM' hAl hlow low WL

/-! ### The least active index is one -/

/-- **`subsec:charged-sum`, least active index one**, with a second active index in
`[2, M - 2]`. -/
theorem eq_zero_of_interior (h1 : A 1 ≠ 0) (hint : ∃ i, 2 ≤ i ∧ i ≤ M - 2 ∧ A i ≠ 0) :
    (∀ i ≤ M - 1, W i = 0) ∧ ∀ i ≤ M - 1, V i = 0 := by
  obtain ⟨i0, hi0, hi0M, hAi0⟩ := hint
  have h3 := h.three_le
  have hM : 4 ≤ M := by omega
  have AM2 : A (M - 2) = -A 2 := h.odd 2 (by omega)
  have W1 : W 1 = 0 := h.active_zero (by omega) h1
  have low : ∀ j ≤ M - 3, W j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_contra hw
      have hAj : A j = 0 := h.inactive_of_ne hj hw
      have hj0 : j ≠ 0 := fun c => hw (by rw [c, h.W_zero])
      have hj1 : j ≠ 1 := fun c => hw (by rw [c, W1])
      have split0 : ∀ t, 0 < t → t < j → (A t + A (j - t)) = 0 := by
        intro t ht htj
        have e := h.split (i := t) (j := j - t) (n := j) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        rw [ih (j - t) (by omega) (by omega), ih t htj (by omega), mul_zero, mul_zero,
          add_zero] at e
        exact (mul_eq_zero.mp e).resolve_right hw
      have hj2 : j ≠ 2 := by
        intro c
        have := split0 1 one_pos (by omega)
        rw [show j - 1 = 1 by omega, ← two_mul] at this
        exact mul_ne_zero two_ne_zero h1 this
      have hj3 : 3 ≤ j := by omega
      rcases lt_or_eq_of_le hj with c | c
      · have e1 : W (j + 1) = W j :=
          h.step (a := 1) (i := j) rfl h1 hAj (by omega) (by omega) (by omega) (by omega)
        have shift : ∀ t, 2 ≤ t → t < j → A t = A (t - 1) := by
          intro t ht htj
          have e := h.split (i := t) (j := j + 1 - t) (n := j + 1) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          rw [ih (j + 1 - t) (by omega) (by omega), ih t htj (by omega), mul_zero, mul_zero,
            add_zero, e1] at e
          have p := (mul_eq_zero.mp e).resolve_right hw
          have q := split0 (t - 1) (by omega) (by omega)
          rw [show j - (t - 1) = j + 1 - t by omega] at q
          linear_combination p - q
        have all : ∀ t, 1 ≤ t → t < j → A t = A 1 := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => intro _; rfl
          | succ t ht iht =>
            intro htj
            rw [shift (t + 1) (by omega) htj, Nat.add_sub_cancel]
            exact iht (by omega)
        have := split0 1 one_pos (by omega)
        rw [all (j - 1) (by omega) (by omega), ← two_mul] at this
        exact mul_ne_zero two_ne_zero h1 this
      · have hM6 : 6 ≤ M := by omega
        have A3 : A 3 = 0 := by
          have := h.odd 3 (by omega)
          rw [show M - 3 = j by omega, hAj] at this
          exact neg_eq_zero.mp this.symm
        have per : ∀ t, 1 ≤ t → t < j → A (t + 3) = A t := by
          intro t ht htj
          have q := split0 t (by omega) htj
          have e := h.odd (t + 3) (by omega)
          rw [show M - (t + 3) = j - t by omega] at e
          linear_combination e - q
        have mod3 : ∀ t, 1 ≤ t → t ≤ M - 1 → A t = A ((t - 1) % 3 + 1) := by
          intro t
          induction t using Nat.strong_induction_on with
          | _ t iht =>
            intro ht htM
            rcases Nat.lt_or_ge t 4 with c4 | c4
            · rw [show (t - 1) % 3 + 1 = t by omega]
            have e := per (t - 3) (by omega) (by omega)
            rw [Nat.sub_add_cancel (by omega)] at e
            rw [e, iht (t - 3) (by omega) (by omega) (by omega)]
            congr 1
            omega
        have last := mod3 (M - 1) (by omega) le_rfl
        rw [h.odd 1 (by omega)] at last
        have A2 : A 2 = -A 1 := by
          rcases (show (M - 1 - 1) % 3 = 0 ∨ (M - 1 - 1) % 3 = 1 ∨ (M - 1 - 1) % 3 = 2 by omega)
            with r | r | r <;> rw [r] at last
          · exact absurd (CharZero.neg_eq_self_iff.mp last) h1
          · exact last.symm
          · change -A 1 = A 3 at last
            rw [A3, neg_eq_zero] at last
            exact absurd last h1
        have V0 : V 0 = 0 := by
          have e := h.partner 1 le_rfl (by omega)
          change A 1 * (V 0 - V 1) = A 2 * (V 0 + V 1) at e
          rw [A2] at e
          have : (2 : K) * A 1 * V 0 = 0 := by linear_combination e
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero h1)
        have V2 : V 2 = 0 := by
          have e := h.partner 2 (by omega) (by omega)
          change A 2 * (V 0 - V 2) = A 3 * (V 0 + V 2) at e
          rw [A3, zero_mul, V0, zero_sub, A2] at e
          exact neg_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr h1))
        -- the four splits at `M - 1` and `M - 2`
        have s1 : (A 1 + A (M - 2)) * W (M - 1) = A 1 * W (M - 2) + A (M - 2) * W 1 :=
          h.split (i := 1) (j := M - 2) (n := M - 1) (by omega) (by omega) (by omega) le_rfl
            (by omega)
        have s2 : (A 2 + A (M - 3)) * W (M - 1) = A 2 * W (M - 3) + A (M - 3) * W 2 :=
          h.split (i := 2) (j := M - 3) (n := M - 1) (by omega) (by omega) (by omega) le_rfl
            (by omega)
        have AM3 : A (M - 3) = 0 := by rw [h.odd 3 (by omega), A3, neg_zero]
        rw [AM2, A2, neg_neg, W1, mul_zero, add_zero] at s1
        rw [AM3, A2, add_zero, zero_mul, add_zero] at s2
        have s3 := h.charged (i := 0) (j := M - 2) (Nat.zero_add _)
        have s4 := h.charged (i := 1) (j := M - 3) (by omega)
        have V1' : V (M - 2) = -V 1 := by
          rw [show M - 2 = M - 1 - 1 by omega, h.V_odd _ (by omega)]
        have V3' : V (M - 3) = 0 := by
          rw [show M - 3 = M - 1 - 2 by omega, h.V_odd _ (by omega), V2, neg_zero]
        rw [h.zero, zero_add, zero_mul, zero_add, h.W_zero, mul_zero, AM2, A2, neg_neg, V0, V1',
          zero_add, zero_sub, neg_neg] at s3
        rw [AM3, add_zero, zero_mul, add_zero, V3', add_zero] at s4
        have x : W (M - 1) * 2 = W (M - 2) := by
          have : A 1 * (W (M - 1) * 2 - W (M - 2)) = 0 := by linear_combination s1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h1)
        have y : W (M - 1) = W (M - 3) := by
          have : A 1 * (W (M - 1) - W (M - 3)) = 0 := by linear_combination -s2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h1)
        have z : W (M - 2) * 2 = W (M - 3) := by
          have : A 1 * (W (M - 2) * 2 - W (M - 3)) = 0 := by linear_combination s4 + s3
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h1)
        have : W (M - 3) = 0 := by
          have : (3 : K) * W (M - 3) = 0 := by linear_combination z + (2 : K) * x - (4 : K) * y
          exact (mul_eq_zero.mp this).resolve_left three_ne_zero
        exact hw (by rw [c, this])
  -- the value at `M - 1`
  have s1 : (A 1 + A (M - 2)) * W (M - 1) = A 1 * W (M - 2) + A (M - 2) * W 1 :=
    h.split (i := 1) (j := M - 2) (n := M - 1) (by omega) (by omega) (by omega) le_rfl (by omega)
  rw [W1, mul_zero, add_zero, AM2] at s1
  have WL : W (M - 1) = 0 := by
    by_contra hw
    have eqs : ∀ t, 2 ≤ t → t ≤ M - 3 → A t = A (t + 1) := by
      intro t ht htM
      have e := h.split (i := t) (j := M - 1 - t) (n := M - 1) (by omega) (by omega) (by omega)
        le_rfl (by omega)
      rw [low (M - 1 - t) (by omega), low t htM, mul_zero, mul_zero, add_zero] at e
      have p := (mul_eq_zero.mp e).resolve_right hw
      have q : A (M - 1 - t) = -A (t + 1) := by
        rw [show M - 1 - t = M - (t + 1) by omega, h.odd _ (by omega)]
      linear_combination p - q
    have all : ∀ t, 2 ≤ t → t ≤ M - 2 → A t = A 2 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; rfl
      | succ t ht iht =>
        intro htM
        rw [← eqs t ht (by omega)]
        exact iht (by omega)
    have A2 : A 2 = 0 := by
      have e := all (M - 2) (by omega) le_rfl
      rw [AM2] at e
      exact CharZero.neg_eq_self_iff.mp e
    exact hAi0 (by rw [all i0 hi0 hi0M, A2])
  have Wtop : W (M - 2) = 0 := by
    rw [WL, mul_zero] at s1
    exact (mul_eq_zero.mp s1.symm).resolve_left h1
  have Wz : ∀ i ≤ M - 1, W i = 0 := by
    intro i hi
    rcases (show i ≤ M - 3 ∨ i = M - 2 ∨ i = M - 1 by omega) with c | c | c
    · exact low i c
    · rw [c, Wtop]
    · rw [c, WL]
  refine ⟨Wz, ?_⟩
  have step : ∀ i, i < M - 1 → V (i + 1) = V i := by
    intro i hi
    have e := h.charged (i := i) (j := M - 2 - i) (by omega)
    have hv : V (M - 2 - i) = -V (i + 1) := by
      rw [show M - 2 - i = M - 1 - (i + 1) by omega, h.V_odd _ (by omega)]
    rw [Wtop, Wz _ (show M - 2 - i ≤ M - 1 by omega), Wz i (by omega), hv, mul_zero, mul_zero,
      mul_zero, add_zero, zero_sub, neg_add, neg_neg] at e
    linear_combination -e
  have const : ∀ i ≤ M - 1, V i = V 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [step i (by omega)]
      exact ih (by omega)
  have V0 : V 0 = 0 := by
    have e := h.V_odd 0 (by omega)
    rw [Nat.sub_zero, const (M - 1) le_rfl] at e
    exact CharZero.eq_neg_self_iff.mp e
  intro i hi
  rw [const i hi, V0]

end ChargedData

end SkewExistenceAyb.Coefficient
