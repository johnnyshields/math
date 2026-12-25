/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Changes.Selection

/-!
# Strict decrease

The paragraph "Strict decrease" of `subsec:lower-exchange`, on the cycle of length `g`.  The list
`P` is odd about `-b` with least period `g`, the list `Q` is nonzero and odd about `-a`, and the
two satisfy the coefficient equation on the triples of total `-(a+b)`.  Each vanishes on the arc
`[1, E - c]` of its center `-c`, the reflection of the end blank `[-E, -c-1]`.
-/

namespace SkewExistenceAyb.Changes

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- **`sec:changes`, strict decrease.**  There is a proper nonunit divisor `h` of `g` and `b`
which is the least period of `Q`, and off whose multiples `P` agrees with its average over the
lifts.  Then:

* at zero average, `P` is on the `h`-axes and `Q` is the new private list;
* at nonzero average and `h ∤ a`, one has `a < b` and the two roles are interchanged on the
  reduced cycle: a proper nonunit divisor `l` of `h` and `a` is the least period of the average,
  and `Q` is on the `l`-axes;
* at nonzero average and `h ∣ a`, one has `a = b`. -/
theorem strict_decrease {g : ℕ} [NeZero g] (P Q : ZMod g → K) (a b E : ℤ) (aE : a ≤ E)
    (bE : b ≤ E) (hP : ∀ x, P (-(b : ZMod g) - x) = -P x)
    (hQ : ∀ x, Q (-(a : ZMod g) - x) = -Q x)
    (cyc : ∀ i j l : ZMod g, i + j + l = -(a : ZMod g) + -(b : ZMod g) →
      Q i * (P j + P l) + Q j * (P l + P i) + Q l * (P i + P j) = 0)
    (Pper : ∀ p, Function.Periodic P p → p = 0) (Q0 : Q ≠ 0)
    (Pblank : Blank P 1 (E - b)) (Qblank : Blank Q 1 (E - a)) :
    ∃ h : ℕ, 1 < h ∧ h < g ∧ h ∣ g ∧ (h : ℤ) ∣ b ∧
      (∀ p, Function.Periodic Q p ↔ (h : ZMod g) ∣ p) ∧
      (∀ x, ¬(h : ZMod g) ∣ x → ((g / h : ℕ) : K) * P x = liftSum h P x) ∧
      (liftSum h P = 0 → ∀ x, ¬(h : ZMod g) ∣ x → P x = 0) ∧
      (liftSum h P ≠ 0 → ¬(h : ℤ) ∣ a → a < b ∧
        ∃ l : ℕ, 1 < l ∧ l < h ∧ l ∣ h ∧ (l : ℤ) ∣ a ∧
          (∀ p, Function.Periodic (liftSum h P) p ↔ (l : ZMod g) ∣ p) ∧
          ∀ x, ¬(l : ZMod g) ∣ x → Q x = 0) ∧
      (liftSum h P ≠ 0 → (h : ℤ) ∣ a → a = b) := by
  obtain ⟨h, h1, hlt, hg, hq, per, avg⟩ := cyclic_separation Q P (-(a : ZMod g))
    (-(b : ZMod g)) hQ hP Q0 cyc Pper
  have h0 : 0 < h := by omega
  have : NeZero h := ⟨h0.ne'⟩
  have hb : (h : ℤ) ∣ b := (dvd_intCast_iff hg b).1 (by rwa [dvd_neg] at hq)
  have m0 : ((g / h : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.div_pos (Nat.le_of_dvd (NeZero.pos g) hg) h0).ne'
  refine ⟨h, h1, hlt, hg, hb, per, avg, fun z x hx => ?_, ?_⟩
  · have := avg x hx
    change ((g / h : ℕ) : K) * P x = liftSum h P x at this
    rw [z, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left m0
  set S : ZMod g → K := liftSum h P with hS
  have Sper : Function.Periodic S (h : ZMod g) := liftSum_periodic hg P
  -- the average is odd about `0`
  have Sodd : ∀ x, S (-x) = -S x := by
    intro x
    have e := liftSum_odd hg P hP x
    obtain ⟨t, ht⟩ := hb
    have s : (-(b : ZMod g) - x) = -x + ((-t : ℤ) : ZMod g) * (h : ZMod g) := by
      rw [ht]
      push_cast
      ring
    rw [s] at e
    rwa [← hS, Sper.int_mul _ _] at e
  have S0 : S 0 = 0 :=
    odd_self (c := 0) (fun x => by rw [zero_sub]; exact Sodd x) (by simp)
  have Sh : ∀ x, (h : ZMod g) ∣ x → S x = 0 := by
    rintro x ⟨t, rfl⟩
    have := Sper.int_mul (t.val : ℤ) 0
    rw [zero_add, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm] at this
    rw [this, S0]
  have Sblank : Blank S 1 (E - b) := by
    intro x x0 x1
    by_cases hx : (h : ZMod g) ∣ (x : ZMod g)
    · exact Sh _ hx
    · have e : ((g / h : ℕ) : K) * P x = S x := avg _ hx
      rw [← e, Pblank x x0 x1, mul_zero]
  have far : (h : ℤ) ≤ a - b → S = 0 := fun d =>
    eq_zero_of_blank h0 Sper (a := 1) (b := E - b) (by omega) Sblank
  refine ⟨fun Sne na => ?_, fun Sne ha => ?_⟩
  swap
  · -- equal centers
    rcases lt_trichotomy a b with s | s | s
    · have := Int.le_of_dvd (by omega) (dvd_sub hb ha)
      exact absurd (eq_zero_of_blank h0 ((per _).2 dvd_rfl) (a := 1) (b := E - a) (by omega)
        Qblank) Q0
    · exact s
    · exact absurd (far (Int.le_of_dvd (by omega) (dvd_sub ha hb))) Sne
  -- interchange on the reduced cycle
  obtain ⟨Ph, Qh, phc, qhc, cych⟩ :=
    descend_average hg P Q ((per _).2 dvd_rfl) (-(a : ZMod g) + -(b : ZMod g)) cyc
  set c := ZMod.castHom hg (ZMod h) with hc
  have ci : ∀ z : ℤ, c (z : ZMod g) = (z : ZMod h) := fun z => map_intCast c z
  have csurj : ∀ y : ZMod h, c ((y.val : ℕ) : ZMod g) = y := fun y => by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have bz : (b : ZMod h) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b h).2 hb
  have Phodd : ∀ y : ZMod h, Ph (-y) = -Ph y := by
    intro y
    rw [← csurj y, ← map_neg, phc, phc, ← hS, Sodd]
  have Qhodd : ∀ y : ZMod h, Qh (-(a : ZMod h) - y) = -Qh y := by
    intro y
    rw [← csurj y, ← ci, ← map_neg, ← map_sub, qhc, qhc, hQ]
  have Ph0 : Ph ≠ 0 := fun z => Sne (funext fun x => by
    rw [hS] at *
    rw [← phc x, z]
    rfl)
  have cyc' : ∀ i j l : ZMod h, i + j + l = 0 + -(a : ZMod h) →
      Ph i * (Qh j + Qh l) + Ph j * (Qh l + Qh i) + Ph l * (Qh i + Qh j) = 0 := by
    intro i j l s
    have := cych i j l (by rw [s, map_add, map_neg, map_neg, ci, ci, bz, neg_zero, add_zero,
      zero_add])
    linear_combination this
  have Qhper : ∀ p, Function.Periodic Qh p → p = 0 := by
    intro p hp
    have q : Function.Periodic Q ((p.val : ℕ) : ZMod g) := by
      intro y
      rw [← qhc, ← qhc, map_add, csurj]
      exact hp (c y)
    have := (per _).1 q
    rw [show ((p.val : ℕ) : ZMod g) = ((p.val : ℤ) : ZMod g) by push_cast; rfl,
      dvd_intCast_iff hg] at this
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ h).2 this
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at this
  obtain ⟨l, l1, llt, lh, lq, lper, lavg⟩ := cyclic_separation Ph Qh 0 (-(a : ZMod h))
    (fun y => by rw [zero_sub]; exact Phodd y) Qhodd Ph0 cyc' Qhper
  have l0 : 0 < l := by omega
  have : NeZero l := ⟨l0.ne'⟩
  have lg : l ∣ g := lh.trans hg
  have la : (l : ℤ) ∣ a := (dvd_intCast_iff lh a).1 (by rwa [dvd_neg] at lq)
  have lb : (l : ℤ) ∣ b := (Int.natCast_dvd_natCast.2 lh).trans hb
  have cl : c (l : ZMod g) = (l : ZMod h) := map_natCast c l
  have PhperL : Function.Periodic Ph (l : ZMod h) := (lper _).2 dvd_rfl
  have SperL : Function.Periodic S (l : ZMod g) := by
    intro x
    rw [hS, ← phc, ← phc, map_add, cl]
    exact PhperL (c x)
  have ab : a < b := by
    rcases lt_trichotomy a b with s | s | s
    · exact s
    · exact absurd (s ▸ hb) na
    · have := Int.le_of_dvd (by omega) (dvd_sub la lb)
      exact absurd (eq_zero_of_blank l0 SperL (a := 1) (b := E - b) (by omega) Sblank) Sne
  -- off `l` the list `Q` has the step `l` and vanishes on its blank
  have lm : ((h / l : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.div_pos (Nat.le_of_dvd h0 lh) l0).ne'
  have step : ∀ y : ZMod h, ¬(l : ZMod h) ∣ y → Qh (y + l) = Qh y := by
    intro y hy
    have hy' : ¬(l : ZMod h) ∣ y + l := fun d => hy ((dvd_add_left dvd_rfl).1 d)
    refine mul_left_cancel₀ lm ?_
    rw [lavg _ hy', lavg _ hy]
    exact liftSum_periodic lh Qh y
  have Qhblank : Blank Qh 1 (E - a) := by
    intro x x0 x1
    rw [← ci, qhc]
    exact Qblank x x0 x1
  have Qhz : ∀ y : ZMod h, ¬(l : ZMod h) ∣ y → Qh y = 0 := by
    have := Int.le_of_dvd (by omega : 0 < b - a) (dvd_sub lb la)
    exact eq_zero_off_of_blank l0 step (a := 1) (b := E - a) (by omega) Qhblank
  refine ⟨ab, l, l1, llt, lh, la, fun p => ?_, fun x hx => ?_⟩
  · have key : Function.Periodic S p ↔ Function.Periodic Ph (c p) := by
      constructor
      · intro sp y
        rw [← csurj y, ← map_add, phc, phc, ← hS]
        exact sp _
      · intro pp x
        rw [hS, ← phc, ← phc, map_add]
        exact pp (c x)
    have dv : (l : ZMod h) ∣ c p ↔ (l : ZMod g) ∣ p := by
      have e : p = ((p.val : ℤ) : ZMod g) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [e, ci, dvd_intCast_iff lh, dvd_intCast_iff lg]
    rw [key, lper, dv]
  · rw [← qhc]
    refine Qhz _ fun d => hx ?_
    have e : x = ((x.val : ℤ) : ZMod g) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [e, ci, dvd_intCast_iff lh] at d
    rw [e, dvd_intCast_iff lg]
    exact d

end SkewExistenceAyb.Changes
