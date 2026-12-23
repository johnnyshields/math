/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/MidPriv0.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.MidBase
import SkewRestorationClock.Joint.BluePriv
import SkewRestorationClock.Domino.JointMidZero

/-!
# `lem:joint-transfer`: the private first argument for the `S` test

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`), as in `BluePriv`, for the midpoint identity `eq:midpoint`.

The low pulses of the `S` test are `1 ≤ i ≤ L + T`.  Every residue class modulo `g` then has two
consecutive low lifts `i_0, i_0 + g ∈ [1, 2g]`, provided `2g ≤ L + T` and `2g < p` (the class `0`
uses `g, 2g`); both are hypotheses of the theorems below.

`JointMid0.priv_first_arg`: for private `y` and partners `u, v` of arbitrary residues with
`u + v + y ≡ w + h + T (mod g)`: `∑_a (F̄_a(u) + F̄_a(v))(A_a(y + g) - A_a(y)) = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}
  {Rhs : ℤ → ℤ → LambdaField}

/-- The difference of the midpoint identity at `(P, j + g, k - g)` and `(P, j, k)` at a low pulse
`P` with private `j, k`. -/
theorem JointMid0.C1 (d : JointMid0 p q g D w h x T L U F A Rhs) (hg : 0 < g) {P j k : ℤ}
    (hP1 : 0 ≤ P) (hPL : P ≤ L + T) (hPp : P < p) (hj : ¬ j ≡ (w : ℤ) [ZMOD g])
    (hk : ¬ k ≡ (w : ℤ) [ZMOD g]) (hGP : ¬ P ≡ (w : ℤ) [ZMOD g])
    (hs : P + j + k = (w : ℤ) + h + T) :
    ∑ a ∈ Finset.range (L + 1), ((F a P + F a k) * (A a (j + g) - A a j) +
      (F a P + F a j) * (A a k - A a (k - g))) = 0 := by
  have b := d.base
  have hgS : ∀ z : ℤ, ¬ z ≡ (w : ℤ) [ZMOD g] → ¬ (z + g) ≡ (w : ℤ) [ZMOD g] := by
    intro z hz h1
    apply hz
    have : z + g ≡ z [ZMOD g] := by simpa using Int.modEq_add_self z g
    exact this.symm.trans h1
  have hgS' : ∀ z : ℤ, ¬ z ≡ (w : ℤ) [ZMOD g] → ¬ (z - g) ≡ (w : ℤ) [ZMOD g] := by
    intro z hz h1
    apply hz
    have : z - g ≡ z [ZMOD g] := by
      refine Int.modEq_iff_dvd.2 ?_
      simpa using dvd_refl (g : ℤ)
    exact this.symm.trans h1
  have m1 := d.Aeq P j k hP1 hPL hPp (by rw [hs])
  have m2 := d.Aeq P (j + g) (k - g) hP1 hPL hPp (by
    rw [show P + (j + g) + (k - g) = (w : ℤ) + h + T by rw [← hs]; ring])
  have hR := d.Rreg P j hP1 hPL (fun h => hj h.1) (fun h => hj h.1)
  have hdiff : ∑ a ∈ Finset.range (L + 1),
      (F a P * (A a (j + g) - A a (k - g)) + F a (j + g) * (A a P - A a (k - g)) -
        F a (k - g) * (A a P - A a (j + g))) -
      ∑ a ∈ Finset.range (L + 1),
      (F a P * (A a j - A a k) + F a j * (A a P - A a k) - F a k * (A a P - A a j)) = 0 := by
    rw [m1, m2, hR, sub_self]
  rw [← Finset.sum_sub_distrib] at hdiff
  rw [← hdiff]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
  have f1 : F a (j + g) = F a j := b.Freg a haL j (fun hs' => hj hs'.1)
  have f2 : F a (k - g) = F a k := by
    have := b.Freg a haL (k - g) (fun hs' => hgS' k hk hs'.1)
    rw [sub_add_cancel] at this; exact this.symm
  rw [f1, f2]
  ring

theorem two_g_le_p {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F : ℕ → ℤ → LambdaField}
    (b : JointBase p q g D w h x T L U F) : 2 * g ≤ p := by
  obtain ⟨N, hN⟩ := b.hgD.trans b.hDp
  have hDx : D ∣ x := dvd_x_base b
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos b.hDp b.hp
  have hxD : D ≤ x := Nat.le_of_dvd b.hx hDx
  have hgD : g ≤ D := Nat.le_of_dvd hD0 b.hgD
  have hxp : x < p := by have := b.hxh; omega
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos b.hgD hD0
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have : N ≤ 1 := by omega
    have : p ≤ g := by rw [hN]; nlinarith
    omega
  rw [hN]; nlinarith

/-- **The private first argument for the `S` test.** -/
theorem JointMid0.priv_first_arg [CharZero LambdaField] (d : JointMid0 p q g D w h x T L U F A Rhs)
    (hg : 0 < g) {y u v : ℤ}
    (hy : ¬ y ≡ (w : ℤ) [ZMOD g]) (hs : u + v + y ≡ (w : ℤ) + h + T [ZMOD g]) :
    ∑ a ∈ Finset.range (L + 1),
      (mbar p g (F a) u + mbar p g (F a) v) * (A a (y + g) - A a y) = 0 := by
  have b := d.base
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hp := b.hp
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  have h2p : 2 * g ≤ p := two_g_le_p b
  have h2L : 2 * (g : ℤ) - 1 ≤ L + T := b.hLg
  set σ : ℤ := (w : ℤ) + h + T - y with hσ
  set c : ℤ → LambdaField := fun r => ∑ a ∈ Finset.range (L + 1),
    (mbar p g (F a) r + mbar p g (F a) (σ - r)) * (A a (y + g) - A a y) with hc
  have hmb : ∀ a, ∀ x : ℤ, mbar p g (F a) (x + g) = mbar p g (F a) x := fun a x =>
    mbar_periodic hg hgp (b.Fper a) x
  have hmbm : ∀ a, ∀ x y : ℤ, x ≡ y [ZMOD g] → mbar p g (F a) x = mbar p g (F a) y := fun a x y h =>
    per_eq_of_modEq (hmb a) h
  have hper : ∀ r, c (r + g) = c r := by
    intro r
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmb a r, hmbm a (σ - (r + g)) (σ - r) (by
      refine Int.modEq_iff_dvd.2 ⟨1, ?_⟩; ring)]
  have hsym : ∀ r, c (σ - r) = c r := by
    intro r
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show σ - (σ - r) = r by ring, add_comm]
  have hsum : ∑ r ∈ Finset.range g, c (r : ℤ) = 0 := by
    simp only [hc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    have hsk : ∀ y : ℤ, F a (((w : ℤ) + h - a) - y) = - F a y := fun y =>
      b.Fskew a haL _ _ (by rw [show (w : ℤ) + h - a - y + y = (w : ℤ) + ((h : ℤ) - a) by ring])
    have z1 := sum_mbar_eq_zero hg hgp (b.Fper a) hsk
    have z2 : ∑ r ∈ Finset.range g, mbar p g (F a) (σ - (r : ℤ)) =
        ∑ r ∈ Finset.range g, mbar p g (F a) (r : ℤ) :=
      sum_reflect hg (hmb a) σ
    simp only [← Finset.sum_mul, Finset.sum_add_distrib, z1, z2, add_zero, zero_mul]
  have hpriv : ∀ r : ℤ, ¬ r ≡ (w : ℤ) [ZMOD g] → ¬ σ - r ≡ (w : ℤ) [ZMOD g] → c r = 0 := by
    intro r hr1 hr2
    have hGood : ∀ z : ℤ, ¬ (z + g) ≡ (w : ℤ) [ZMOD g] ↔ ¬ z ≡ (w : ℤ) [ZMOD g] := by
      intro z
      have : z + g ≡ z [ZMOD g] := by simpa using Int.modEq_add_self z g
      exact ⟨fun h1 h2 => h1 (this.trans h2), fun h1 h2 => h1 (this.symm.trans h2)⟩
    -- the pulse representative of the class of `r`
    set i0 : ℤ := r % (g : ℤ) with hi0
    have hi0a : 0 ≤ i0 := Int.emod_nonneg r hgZ.ne'
    have hi0b : i0 < g := Int.emod_lt_of_pos r hgZ
    have hi0c : i0 ≡ r [ZMOD g] := Int.mod_modEq r g
    have hGi0 : ¬ i0 ≡ (w : ℤ) [ZMOD g] := fun h1 => hr1 (hi0c.symm.trans h1)
    have hFi0 : ∀ a, a ≤ L → F a i0 = F a r := fun a ha => by
      have hS : ∀ z : ℤ, ¬ z ≡ (w : ℤ) [ZMOD g] ↔ ¬ (z + g) ≡ (w : ℤ) [ZMOD g] := fun z =>
        (hGood z).symm
      obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 hi0c.symm
      rw [show r = i0 + (-m) * g by linarith]
      exact (per_int_mul (S := fun z => ¬ z ≡ (w : ℤ) [ZMOD g]) hS
        (fun z hz => b.Freg a ha z (fun hs' => hz hs'.1)) hGi0 (-m)).symm
    have hP : ∀ e : ℕ, e ≤ 1 → 0 ≤ i0 + e * g ∧ i0 + e * g ≤ (L : ℤ) + T ∧ i0 + e * g < p ∧
        ¬ (i0 + e * g) ≡ (w : ℤ) [ZMOD g] := by
      intro e he
      have he1 : (e : ℤ) ≤ 1 := by exact_mod_cast he
      have h0 : (0 : ℤ) ≤ (e : ℤ) * g := by positivity
      have h00 : (e : ℤ) * g ≤ 1 * g := mul_le_mul_of_nonneg_right he1 hgZ.le
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · have : (i0 + e * g : ℤ) < p := by linarith [(show (2 * g : ℤ) ≤ p by exact_mod_cast h2p)]
        exact_mod_cast this
      · intro h1
        apply hGi0
        have : i0 + e * g ≡ i0 [ZMOD g] := Int.modEq_iff_dvd.2 ⟨-e, by ring⟩
        exact this.symm.trans h1
    have hL1 := lift_indep_mid (K := LambdaField) (p := p) (g := g) (s := (w : ℤ) + h + T)
      (L := L + 1) (F := F) (A := A) (Good := fun z => ¬ z ≡ (w : ℤ) [ZMOD g]) hp hg hgp hGood
      (fun a ha z hz => b.Freg a (by omega) z (fun hs' => hz hs'.1)) d.Aper (i0 := i0)
      (by
        intro e he j' k' hj' hk' hsum
        obtain ⟨p1, p2, p3, p4⟩ := hP e he
        have := JointMid0.C1 d hg p1 p2 p3 hj' hk' p4 (by rw [← hsum])
        refine Eq.trans (Finset.sum_congr rfl fun a ha => ?_) this
        have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
        have : F a (i0 + e * g) = F a i0 := by
          obtain ⟨_, _, _, _⟩ := hP e he
          exact per_int_mul (S := fun z => ¬ z ≡ (w : ℤ) [ZMOD g]) (fun z => (hGood z).symm)
            (fun z hz => b.Freg a haL z (fun hs' => hz hs'.1)) hGi0 e
        rw [this])
      (j := σ - r) (y := y) (by
        refine Int.modEq_iff_dvd.2 ?_
        have h6 := Int.modEq_iff_dvd.1 hi0c
        have : (w : ℤ) + h + T - (i0 + (σ - r) + y) = (r - i0) := by rw [hσ]; ring
        rw [this]; exact h6) hr2 hy
    refine (Finset.sum_congr rfl fun a ha => ?_).trans hL1
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    rw [mbar_eq_good b hg haL hr1, mbar_eq_good b hg haL hr2, hFi0 a haL]
  have hall := zero_of_sum_sym (w := (w : ℤ)) hg σ c hper hsym hsum hpriv
  have := hall u
  simp only [hc] at this
  have hk : v ≡ σ - u [ZMOD g] := by
    refine Int.modEq_iff_dvd.2 ?_
    have h6 := Int.modEq_iff_dvd.1 hs
    have h7 : (σ - u) - v = (w : ℤ) + h + T - (u + v + y) := by rw [hσ]; ring
    rw [h7]; exact h6
  rw [← this]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmbm a v (σ - u) hk]

end SkewRestorationClock.Joint
