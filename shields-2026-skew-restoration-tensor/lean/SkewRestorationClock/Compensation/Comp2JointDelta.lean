/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2JointDelta.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.IncHighMain
import SkewRestorationClock.Joint.FirstArg
import SkewRestorationClock.Joint.BluePriv
import SkewRestorationClock.Joint.XBlue
import SkewRestorationClock.Compensation.Comp2JointHigh

/-!
# `lem:joint-transfer`: lift independence at every gridded lift, `B₀` test

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:joint-increment`, `eq:joint-pair`): "For arbitrary gridded \(i\) take the
private argument \(j\) as the low pulse.  Compare \(i\) with a low gridded \(i_0\), adjusting
\(k\)."

* `JointBlue.delta_low`: for two gridded arguments `i`, `i'` and a low pulse `j'` private at both
  ends, `∑_a (F̄_a(j') + F̄_a(k)) (A_a(i) - A_a(i')) = 0`, `k = w + h + T - i - j'`.  The two rows
  with the pulse `j'` differ by the gridded increments, which vanish (`JointBlue.increment_high`),
  and by the private combination at `k`, which is independent of its lift
  (`JointBlue.priv_first_arg_mul`).
* `JointBlue.delta_private`: the same for every private `j` (the means depend on `j` modulo `g`;
  the residue `j % g` is a low pulse since `2 g - 1 ≤ L + T`).
* `JointBlue.griddedLift_all`: `GriddedLift` at every gridded lift, with no case on the lift and no
  hypothesis on `T`.  The combination
  `c(r) = ∑_a (F̄_a(r) + F̄_a(σ - r)) (A_a(y + g) - A_a(y))` is symmetric and `g`-periodic, has zero
  sum over `r` modulo `g` (skewness of the class means) and vanishes at every `r` private at both
  ends; `Joint.zero_of_sum_sym` gives `c = 0`, in particular at the class of `w`.
* `jointBlueGriddedHard_proved`, `jointBlueGriddedHigh_proved`: `JointBlueGriddedHard` and
  `JointBlueGriddedHigh`.  `lemJointTransfer_of_midHard`: `LemJointTransfer` from `ThmPitch` and
  the `S` pair shift of the hard cases.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

/-- **The combination at a low private pulse is independent of the gridded lift.** -/
theorem JointBlue.delta_low [CharZero LambdaField] (d : JointBlue p q g D w h x T L U F A)
    (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g]) {i i' j' : ℤ} (hi : i ≡ (w : ℤ) [ZMOD g])
    (hi' : i' ≡ (w : ℤ) [ZMOD g]) (hj'0 : 0 ≤ j') (hj'L : j' ≤ (L : ℤ) + T) (hj'p : j' < p)
    (hj1 : ¬ j' ≡ (w : ℤ) [ZMOD g]) (hj2 : ¬ j' ≡ T [ZMOD g]) :
    ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) j' + mbar p g (F a) ((w : ℤ) + h + T - i - j')) *
      (A a i - A a i') = 0 := by
  have b := d.base
  have hgp : g ∣ p := b.hgD.trans b.hDp
  set s : ℤ := (w : ℤ) + h + T with hs
  set k : ℤ := s - i - j' with hk
  set k0 : ℤ := s - i' - j' with hk0
  have hmb : ∀ a, ∀ x : ℤ, mbar p g (F a) (x + g) = mbar p g (F a) x := fun a x =>
    mbar_periodic hg hgp (b.Fper a) x
  have hmbm : ∀ a, ∀ x y : ℤ, x ≡ y [ZMOD g] → mbar p g (F a) x = mbar p g (F a) y :=
    fun a x y h => per_eq_of_modEq (hmb a) h
  have hkp : ¬ k ≡ (w : ℤ) [ZMOD g] := not_w_of_not_T hhwg hi hj2
  have hk0p : ¬ k0 ≡ (w : ℤ) [ZMOD g] := not_w_of_not_T hhwg hi' hj2
  have rowA := d.Aeq j' i k hj'0 hj'L hj'p (by rw [hk, hs]; ring_nf; exact Int.ModEq.refl _)
  have rowB := d.Aeq j' i' k0 hj'0 hj'L hj'p (by rw [hk0, hs]; ring_nf; exact Int.ModEq.refl _)
  have rowA' : ∑ a ∈ Finset.range (L + 1), ysymZ (F a) (A a) i j' k = 0 := by
    rw [← rowA]; refine Finset.sum_congr rfl fun a _ => ?_; unfold ysymZ; ring
  have rowB' : ∑ a ∈ Finset.range (L + 1), ysymZ (F a) (A a) i' j' k0 = 0 := by
    rw [← rowB]; refine Finset.sum_congr rfl fun a _ => ?_; unfold ysymZ; ring
  have E1 := row_expand b hg hj1 hkp rowA'
  have E2 := row_expand b hg hj1 hk0p rowB'
  have hmi : ∀ a, mbar p g (F a) i' = mbar p g (F a) i := fun a => hmbm a i' i (hi'.trans hi.symm)
  obtain ⟨m, hm⟩ : (g : ℤ) ∣ i' - i := by
    have e1 := Int.modEq_iff_dvd.1 hi
    have e2 := Int.modEq_iff_dvd.1 hi'
    have h5 := dvd_sub e1 e2
    convert h5 using 1; ring
  have hkk : k0 + m * g = k := by rw [hk, hk0]; linarith
  have hmk : ∀ a, mbar p g (F a) k0 = mbar p g (F a) k := fun a =>
    hmbm a k0 k (Int.modEq_iff_dvd.2 ⟨m, by rw [← hkk]; ring⟩)
  have T3 := JointBlue.priv_first_arg_mul d hg (i := i) (j := j') (k := k0) hk0p
    (by
      refine Int.modEq_iff_dvd.2 ⟨m, ?_⟩
      rw [hk0, hs]; linarith) m
  rw [hkk] at T3
  have Ep1 : ∑ a ∈ Finset.range (L + 1), (F a i - mbar p g (F a) i) * (A a j' + A a k) =
      incE p g h L F A i j' := Ep_eq_incE d hg hhwg hi j'
  have Ep2 : ∑ a ∈ Finset.range (L + 1), (F a i' - mbar p g (F a) i') * (A a j' + A a k0) =
      incE p g h L F A i' j' := Ep_eq_incE d hg hhwg hi' j'
  have z1 : incE p g h L F A i j' = 0 := JointBlue.increment_high d hg hhwg hi hj1 hj2
  have z2 : incE p g h L F A i' j' = 0 := JointBlue.increment_high d hg hhwg hi' hj1 hj2
  have key : ∑ a ∈ Finset.range (L + 1), (
      ((F a i - mbar p g (F a) i) * (A a j' + A a k) +
        (mbar p g (F a) j' + mbar p g (F a) k) * A a i +
        (mbar p g (F a) i + mbar p g (F a) k) * A a j' +
        (mbar p g (F a) i + mbar p g (F a) j') * A a k) -
      ((F a i' - mbar p g (F a) i') * (A a j' + A a k0) +
        (mbar p g (F a) j' + mbar p g (F a) k0) * A a i' +
        (mbar p g (F a) i' + mbar p g (F a) k0) * A a j' +
        (mbar p g (F a) i' + mbar p g (F a) j') * A a k0)) =
      (∑ a ∈ Finset.range (L + 1), (F a i - mbar p g (F a) i) * (A a j' + A a k)) -
      (∑ a ∈ Finset.range (L + 1), (F a i' - mbar p g (F a) i') * (A a j' + A a k0)) +
      (∑ a ∈ Finset.range (L + 1),
        (mbar p g (F a) j' + mbar p g (F a) k) * (A a i - A a i')) +
      ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) i + mbar p g (F a) j') * (A a k - A a k0) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmi a, hmk a]; ring
  rw [Finset.sum_sub_distrib, E1, E2, sub_self] at key
  have T3' : ∑ a ∈ Finset.range (L + 1),
      (mbar p g (F a) i + mbar p g (F a) j') * (A a k - A a k0) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib] at T3 ⊢
    linear_combination T3
  have hΔ : ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) j' + mbar p g (F a) k) *
      (A a i - A a i') = 0 := by
    linear_combination (-1 : LambdaField) * key - Ep1 - z1 + Ep2 + z2 - T3'
  exact hΔ

/-- **The same for every private `j`.** -/
theorem JointBlue.delta_private [CharZero LambdaField] (d : JointBlue p q g D w h x T L U F A)
    (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g]) {i i' j : ℤ} (hi : i ≡ (w : ℤ) [ZMOD g])
    (hi' : i' ≡ (w : ℤ) [ZMOD g]) (hj1 : ¬ j ≡ (w : ℤ) [ZMOD g]) (hj2 : ¬ j ≡ T [ZMOD g]) :
    ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) j + mbar p g (F a) ((w : ℤ) + h + T - i - j)) *
      (A a i - A a i') = 0 := by
  have b := d.base
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  have hmb : ∀ a, ∀ x : ℤ, mbar p g (F a) (x + g) = mbar p g (F a) x := fun a x =>
    mbar_periodic hg hgp (b.Fper a) x
  have hmbm : ∀ a, ∀ x y : ℤ, x ≡ y [ZMOD g] → mbar p g (F a) x = mbar p g (F a) y :=
    fun a x y h => per_eq_of_modEq (hmb a) h
  set j' : ℤ := j % (g : ℤ) with hj'
  have hj'0 : 0 ≤ j' := Int.emod_nonneg _ hgZ.ne'
  have hj'g : j' < g := Int.emod_lt_of_pos _ hgZ
  have hcl : j' ≡ j [ZMOD g] := Int.mod_modEq j g
  have hgle : g ≤ p := Nat.le_of_dvd b.hp hgp
  have hLg := b.hLg
  have hj'L : j' ≤ (L : ℤ) + T := by linarith
  have hj'p : j' < p := by
    have : (g : ℤ) ≤ p := by exact_mod_cast hgle
    linarith
  have h1 : ¬ j' ≡ (w : ℤ) [ZMOD g] := fun h => hj1 (hcl.symm.trans h)
  have h2 : ¬ j' ≡ T [ZMOD g] := fun h => hj2 (hcl.symm.trans h)
  have := JointBlue.delta_low d hg hhwg hi hi' hj'0 hj'L hj'p h1 h2
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) this
  rw [hmbm a j j' hcl.symm, hmbm a ((w : ℤ) + h + T - i - j) ((w : ℤ) + h + T - i - j')
    ((Int.ModEq.refl _).sub hcl.symm)]

/-- **`GriddedLift` at every gridded lift** (`B₀` test). -/
theorem JointBlue.griddedLift_all [CharZero LambdaField] (d : JointBlue p q g D w h x T L U F A)
    (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g]) : GriddedLift p g w T L F A := by
  intro y u v hy hu hv
  have b := d.base
  have hgp : g ∣ p := b.hgD.trans b.hDp
  set σ : ℤ := (w : ℤ) + h + T - y with hσ
  set c : ℤ → LambdaField := fun r => ∑ a ∈ Finset.range (L + 1),
    (mbar p g (F a) r + mbar p g (F a) (σ - r)) * (A a (y + g) - A a y) with hc
  have hmb : ∀ a, ∀ x : ℤ, mbar p g (F a) (x + g) = mbar p g (F a) x := fun a x =>
    mbar_periodic hg hgp (b.Fper a) x
  have hmbm : ∀ a, ∀ x y : ℤ, x ≡ y [ZMOD g] → mbar p g (F a) x = mbar p g (F a) y :=
    fun a x y h => per_eq_of_modEq (hmb a) h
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
  have hyg : y + g ≡ (w : ℤ) [ZMOD g] := by
    have : y + g ≡ y [ZMOD g] := by simp
    exact this.trans hy
  have hpriv : ∀ r : ℤ, ¬ r ≡ (w : ℤ) [ZMOD g] → ¬ σ - r ≡ (w : ℤ) [ZMOD g] → c r = 0 := by
    intro r hr1 hr2
    have hrT : ¬ r ≡ T [ZMOD g] := by
      intro h1
      apply hr2
      have e1 := Int.modEq_iff_dvd.1 hhwg
      have e2 := Int.modEq_iff_dvd.1 hy
      have e3 := Int.modEq_iff_dvd.1 h1
      refine Int.modEq_iff_dvd.2 ?_
      have h5 := dvd_sub (dvd_sub e1 e2) e3
      convert h5 using 1; rw [hσ]; ring
    have := JointBlue.delta_private d hg hhwg hyg hy hr1 hrT
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) this
    have : mbar p g (F a) (σ - r) =
        mbar p g (F a) ((w : ℤ) + h + T - (y + g) - r) := by
      refine hmbm a _ _ (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)
      rw [hσ]; ring
    rw [this]
  have hall := zero_of_sum_sym (w := (w : ℤ)) hg σ c hper hsym hsum hpriv
  have hcu := hall u
  have hσu : σ - u ≡ v [ZMOD g] := by
    refine Int.modEq_iff_dvd.2 ?_
    have e1 := Int.modEq_iff_dvd.1 hhwg
    have e2 := Int.modEq_iff_dvd.1 hy
    have e3 := Int.modEq_iff_dvd.1 hu
    have e4 := Int.modEq_iff_dvd.1 hv
    have h5 := dvd_add (dvd_add (dvd_add (dvd_neg.2 e4) (dvd_neg.2 e2)) (dvd_neg.2 e3)) e1
    convert h5 using 1; rw [hσ]; ring
  simp only [hc] at hcu
  rw [← hcu]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmbm a (σ - u) v hσu]

/-- **`JointBlueGriddedHard` is a theorem.** -/
theorem jointBlueGriddedHard_proved [CharZero LambdaField] : JointBlueGriddedHard := by
  intro p q g D w h x T L U F A d _ _ _
  have b := d.base
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD (Nat.pos_of_dvd_of_pos b.hDp b.hp)
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  exact JointBlue.griddedLift_all d hg hhwg

/-- **`JointBlueGriddedHigh` is a theorem.** -/
theorem jointBlueGriddedHigh_proved [CharZero LambdaField] : JointBlueGriddedHigh := by
  intro p q g D w h x T L U F A d _ _ _ y u v hy hu hv _
  have b := d.base
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD (Nat.pos_of_dvd_of_pos b.hDp b.hp)
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  exact JointBlue.griddedLift_all d hg hhwg y u v hy hu hv

/-- **`lem:joint-transfer` from `ThmPitch` and the `S` pair shift of the hard cases.** -/
theorem lemJointTransfer_of_midHard [CharZero LambdaField] (hThm : ThmPitch)
    (hM : JointMid0PairHard) : LemJointTransfer :=
  lemJointTransfer_of_high hThm jointBlueGriddedHigh_proved hM

end SkewRestorationClock.Joint
