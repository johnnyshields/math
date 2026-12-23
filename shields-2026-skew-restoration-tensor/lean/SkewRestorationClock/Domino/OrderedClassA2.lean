/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedClassA2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedClassA1

/-!
# The one-ended class of `lem:ordered-step`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`, `eq:one-ended`, `eq:persistence`): for the inputs `j ≡ w (mod q)` with
`T ≢ w` the leading equation reads, in the list `f(x) = c(h + x)` of multiples `x` of `q` and
`a = Θ(2h - T)`,
`(θ_n - a) f(x) - (θ_n + θ_x) f(x + n) + (θ_x + a) f(n) = A_n`
with `A_n` independent of `x`.  Subtracting at `x = 0` gives the relations of `PersistEnv`.

* `LeadData.classA_diff`: the relation `(θ_n - a)(f(x) - f(0)) = (θ_n + θ_x)(f(x + n) - f(n))`.
* `LeadData.classA`: for `T ≢ w` the list `c` repeats under `j ↦ j + q` on the class
  `j ≡ w` (`PersistEnv.d_eq_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {K : Type*} [Field K] {p q w h T nmax : ℕ} {Θ z bl c : ℤ → K}

namespace LeadData

variable (D : LeadData K p q w h T nmax Θ z bl c)
include D

theorem hhwz : (h : ZMod q) = (w : ZMod q) := by
  have := (zmod_cast_eq (q := q) (h : ℤ) (w : ℤ)).mpr D.hhw
  simpa using this

theorem two_h_sub_T_ne (hTw : ¬ ((T : ZMod q) = w)) :
    ¬ (((2 * h - T : ℤ) : ZMod q) = (w : ZMod q)) := by
  intro heq
  apply hTw
  have e := D.hhwz
  push_cast at heq
  linear_combination (-1 : ZMod q) * heq + 2 * e

theorem classA_diff (hTw : ¬ ((T : ZMod q) = w))
    {n : ℕ} (hn : n ≤ nmax) (hnq : (q : ℤ) ∣ (n : ℤ)) (hnp : h + n < p) (x : ℤ)
    (hx : (q : ℤ) ∣ x) :
    (Θ ((h : ℤ) + n) - Θ (2 * h - T)) * (c ((h : ℤ) + x) - c h) =
      (Θ ((h : ℤ) + n) + Θ ((h : ℤ) + x)) *
        (c ((h : ℤ) + (x + n)) - c ((h : ℤ) + n)) := by
  obtain ⟨G, hGp, hE, hG⟩ := D.eq_int hn hnp
  have e := D.hhwz
  have hna := D.two_h_sub_T_ne hTw
  -- constancy on the classes
  have hΘa : ∀ u : ℤ, (q : ℤ) ∣ u → Θ (2 * h - T + u) = Θ (2 * h - T) := by
    intro u hu
    apply cls_eq (y0 := 2 * h - T)
    · intro y hy
      apply D.hΘreg
      intro hyw
      exact hna (hy.symm.trans ((zmod_cast_eq_w y).mpr hyw))
    · rw [Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd u q).mpr hu, add_zero]
  have hz0 : ∀ u : ℤ, (q : ℤ) ∣ u → z (h + u) = z h := by
    intro u hu
    apply cls_eq (y0 := (h : ℤ))
    · intro y hy
      apply D.hzreg
      rintro ⟨h1, h2⟩
      apply hTw
      have a1 := (zmod_cast_eq y (T : ℤ)).mpr h2
      have a2 := (zmod_cast_eq y (w : ℤ)).mpr h1
      simpa using a1.symm.trans a2
    · rw [Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd u q).mpr hu, add_zero]
  have hbl0 : ∀ u : ℤ, (q : ℤ) ∣ u → bl (h + u) = bl h := by
    intro u hu
    apply cls_eq (y0 := (h : ℤ))
    · intro y hy
      apply D.hblreg
      rintro ⟨h1, h2⟩
      apply hTw
      have a1 := (zmod_cast_eq y (T : ℤ)).mpr h2
      have a2 := (zmod_cast_eq y (w : ℤ)).mpr h1
      simpa using a1.symm.trans a2
    · rw [Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd u q).mpr hu, add_zero]
  have hcomp : ∀ x : ℤ, (q : ℤ) ∣ x →
      leadExpr Θ z bl c (h : ℤ) (T : ℤ) ((h : ℤ) + n) ((h : ℤ) + x) =
        (Θ ((h : ℤ) + n) - Θ (2 * h - T)) * c ((h : ℤ) + x)
          - (Θ ((h : ℤ) + n) + Θ ((h : ℤ) + x)) * c ((h : ℤ) + (x + n))
          + (Θ ((h : ℤ) + x) + Θ (2 * h - T)) * c ((h : ℤ) + n)
          + (Θ ((h : ℤ) + n) * z h - Θ (2 * h - T) * (z h + bl h)) := by
    intro x hx
    have e1 : (h : ℤ) + x + ((h : ℤ) + n) - h = h + (x + n) := by ring
    have e2 : (h : ℤ) + x + ((h : ℤ) + n) - T = (2 * h - T) + (x + n) := by ring
    have hxn : (q : ℤ) ∣ x + n := dvd_add hx hnq
    unfold leadExpr
    rw [e1, e2, hΘa _ hxn, hz0 _ hxn, hz0 _ hnq, hbl0 _ hnq]
    ring
  have hGx : ∀ x : ℤ, (q : ℤ) ∣ x → G ((h : ℤ) + x) = G h := by
    intro x hx
    apply cls_eq (y0 := (h : ℤ))
    · intro y hy
      apply hG
      · rintro ⟨-, h2⟩; exact hTw h2
      · rintro ⟨-, h2⟩
        apply hTw
        have hn0 : (n : ZMod q) = 0 := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) q).mpr hnq
          simpa using this
        push_cast at h2 hy
        rw [hn0, hy, e] at h2
        linear_combination -h2
    · rw [Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mpr hx, add_zero]
  have h1 := hcomp x hx
  have h0 := hcomp 0 (dvd_zero _)
  rw [hE] at h1 h0
  have g1 := hGx x hx
  simp only [add_zero, zero_add] at h0
  linear_combination (-1 : K) * h1 + h0 + g1


/-- **The one-ended class**: for `T ≢ w (mod q)` the list `c` is constant on the class
`j ≡ w (mod q)`. -/
theorem classA [CharZero K] (hTw : ¬ ((T : ZMod q) = w)) :
    ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD q] → c (y + q) = c y := by
  classical
  have hq0 : 0 < q := by have := D.hq2; omega
  have hpZ : (0 : ℤ) < p := by exact_mod_cast D.hp
  have hhp0 := D.hh
  let E : PersistEnv K p q :=
    { d := fun x => c ((h : ℤ) + x) - c h
      θ := fun x => Θ ((h : ℤ) + x)
      a := Θ (2 * h - T)
      Av := fun n => 0 < n ∧ n < p ∧ (q : ℤ) ∣ n ∧ Θ ((h : ℤ) + n) ≠ 0 ∧ n ≤ nmax
      hq := hq0
      hqp := D.hqp
      hqlt := D.hqlt
      hdp := fun x => by
        show c ((h : ℤ) + (x + p)) - c h = c ((h : ℤ) + x) - c h
        rw [← add_assoc, D.hcp]
      hθp := fun x => by
        show Θ ((h : ℤ) + (x + p)) = Θ ((h : ℤ) + x)
        rw [← add_assoc, D.hΘp]
      hAv := fun n hn => ⟨hn.2.2.1, hn.1, hn.2.1, hn.2.2.2.1⟩
      hunav := by
        intro n hqn hn0 hnp hθn hnAv
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
        have hm := D.unav m (by exact_mod_cast hn0) (by exact_mod_cast hnp)
          (by exact_mod_cast hqn) hθn
        rcases hm with hm | hm
        · exact absurd ⟨hn0, hnp, hqn, hθn, by exact_mod_cast hm⟩ hnAv
        · omega
      hgen := by
        have hS := closure_of_gcd _ D.gen (m := q) (by
          intro s hs
          rw [Finset.mem_insert] at hs
          rcases hs with rfl | hs
          · exact D.hqp
          · rw [Finset.mem_filter] at hs; exact hs.2.2.1) 
        intro y hy
        refine AddSubgroup.closure_mono ?_ (hS y hy)
        rintro z ⟨m, hm, rfl⟩
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_Ioo] at hm
        rcases hm with rfl | ⟨⟨hm0, hmp⟩, hmn, hmq, hmθ⟩
        · exact Or.inl rfl
        · right
          exact ⟨by exact_mod_cast hm0, by exact_mod_cast hmp, by exact_mod_cast hmq, hmθ,
            by exact_mod_cast hmn⟩
      h0 := by simp
      P1 := fun x hx => by
        have := D.classA_diff hTw (n := 0) (Nat.zero_le _) (by simp) (by omega) x hx
        simp only [Nat.cast_zero, add_zero] at this
        show (Θ (2 * h - T) + Θ ((h : ℤ) + x)) * (c ((h : ℤ) + x) - c h) = 0
        linear_combination (-1 : K) * this
      P2 := fun n hn x hx => by
        obtain ⟨hn0, hnp, hqn, hθn, hnm⟩ := hn
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
        have hhp := D.shift m (by exact_mod_cast hn0) (by exact_mod_cast hnp)
          (by exact_mod_cast hqn) hθn
        have := D.classA_diff hTw (n := m) (by exact_mod_cast hnm) hqn (by omega) x hx
        show (Θ ((h : ℤ) + m) - Θ (2 * h - T)) * (c ((h : ℤ) + x) - c h) =
          (Θ ((h : ℤ) + m) + Θ ((h : ℤ) + x)) *
            ((c ((h : ℤ) + (x + m)) - c h) - (c ((h : ℤ) + m) - c h))
        linear_combination this }
  have hE := E.d_eq_zero
  intro y hy
  have hd : (q : ℤ) ∣ y - h := by
    have := Int.ModEq.trans hy D.hhw.symm
    exact Int.modEq_iff_dvd.mp this.symm
  have h1 := hE (y - h) hd
  have h2 := hE (y - h + q) (dvd_add hd (dvd_refl _))
  have e1 : c ((h : ℤ) + (y - h)) = c h := by
    have : c ((h : ℤ) + (y - h)) - c h = 0 := h1
    exact sub_eq_zero.mp this
  have e2 : c ((h : ℤ) + (y - h + q)) = c h := by
    have : c ((h : ℤ) + (y - h + q)) - c h = 0 := h2
    exact sub_eq_zero.mp this
  rw [show (h : ℤ) + (y - h) = y by ring] at e1
  rw [show (h : ℤ) + (y - h + q) = y + q by ring] at e2
  rw [e1, e2]

end LeadData

end SkewRestorationClock.Domino
