/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2JointDeltaMid.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.MidIncHighMain0
import SkewRestorationClock.Joint.XMidGridded
import SkewRestorationClock.Compensation.Comp2JointDelta

/-!
# `lem:joint-transfer`: lift independence at every gridded lift, `S` test

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:midpoint`, `eq:joint-increment`, `eq:joint-pair`): "For arbitrary
gridded \(i\) take the private argument \(j\) as the low pulse.  Compare \(i\) with a low gridded
\(i_0\), adjusting \(k\).  The term at the pulse involving only the red means is unchanged,
including its difference sign for the midpoint."

* `JointMid0.delta_low`: for two gridded arguments `i`, `i'` and a low pulse `j'` private at both
  ends, `∑_a (F̄_a(j') + F̄_a(k)) (A_a(i) - A_a(i')) = 0`, `k = w + h + T - i - j'`.  The right
  sides `Rhs j' i` and `Rhs j' i'` agree (antisymmetry of the row in its last two arguments and
  `Rreg` at the private pulse), the gridded increments vanish (`JointMid0.increment_high`), and the
  private combination at `k` is independent of its lift (`JointMid0.priv_first_arg_mul`).
* `JointMid0.delta_private`: the same for every private `j`.
* `JointMid0.griddedLift_all`: `GriddedLift` at every gridded lift for the `S` data, with no
  hypothesis on `T`, by the symmetric class argument of `JointBlue.griddedLift_all`.
* `jointMid0GriddedHard_proved`, `jointMid0PairHard_proved`: `JointMid0GriddedHard` and
  `JointMid0PairHard`.  `lemJointTransfer_of_pitch`: `LemJointTransfer` from `ThmPitch` alone.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}
  {Rhs : ℤ → ℤ → LambdaField}

/-- **The combination at a low private pulse is independent of the gridded lift** (`S` test). -/
theorem JointMid0.delta_low [CharZero LambdaField] (d : JointMid0 p q g D w h x T L U F A Rhs)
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
  have hRhsper : ∀ P : ℤ, 0 ≤ P → P ≤ (L : ℤ) + T → ∀ z : ℤ, ¬ z ≡ (w : ℤ) [ZMOD g] →
      ∀ t : ℤ, Rhs P (z + t * g) = Rhs P z := by
    intro P hP1 hPL z hz t
    refine per_int_mul (S := fun y => ¬ y ≡ (w : ℤ) [ZMOD g]) (fun y => ?_)
      (fun y hy => d.Rreg P y hP1 hPL (fun h => hy h.1) (fun h => hy h.1)) hz t
    have e : y + g ≡ y [ZMOD g] := by simp
    constructor
    · rintro h1 h2; exact h1 (e.symm.trans h2) |> fun h => h
    · rintro h1 h2; exact h1 (e.trans h2)
  have hkp : ¬ k ≡ (w : ℤ) [ZMOD g] := not_w_of_not_T hhwg hi hj2
  have hk0p : ¬ k0 ≡ (w : ℤ) [ZMOD g] := not_w_of_not_T hhwg hi' hj2
  have rowA := d.Aeq j' i k hj'0 hj'L hj'p (by rw [hk, hs]; ring_nf; exact Int.ModEq.refl _)
  have rowB := d.Aeq j' i' k0 hj'0 hj'L hj'p (by rw [hk0, hs]; ring_nf; exact Int.ModEq.refl _)
  have rowC := d.Aeq j' k i hj'0 hj'L hj'p (by rw [hk, hs]; ring_nf; exact Int.ModEq.refl _)
  have rowD := d.Aeq j' k0 i' hj'0 hj'L hj'p (by rw [hk0, hs]; ring_nf; exact Int.ModEq.refl _)
  have anti1 : Rhs j' i = - Rhs j' k := by
    rw [← rowA, ← rowC, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_; ring
  have anti2 : Rhs j' i' = - Rhs j' k0 := by
    rw [← rowB, ← rowD, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_; ring
  obtain ⟨m, hm⟩ : (g : ℤ) ∣ i' - i := by
    have e1 := Int.modEq_iff_dvd.1 hi
    have e2 := Int.modEq_iff_dvd.1 hi'
    have h5 := dvd_sub e1 e2
    convert h5 using 1; ring
  have hkk : k0 + m * g = k := by rw [hk, hk0]; linarith
  have hRk : Rhs j' k = Rhs j' k0 := by
    have := hRhsper j' hj'0 hj'L k0 hk0p m
    rw [hkk] at this; exact this
  have hRii : Rhs j' i = Rhs j' i' := by rw [anti1, anti2, hRk]
  have E1 := row_expand_mid0 b hg hj1 hkp rowA
  have E2 := row_expand_mid0 b hg hj1 hk0p rowB
  have hmi : ∀ a, mbar p g (F a) i' = mbar p g (F a) i := fun a => hmbm a i' i (hi'.trans hi.symm)
  have hmk : ∀ a, mbar p g (F a) k0 = mbar p g (F a) k := fun a =>
    hmbm a k0 k (Int.modEq_iff_dvd.2 ⟨m, by rw [← hkk]; ring⟩)
  have T3 := JointMid0.priv_first_arg_mul d hg (y := k0) (u := i) (v := j') hk0p
    (by
      refine Int.modEq_iff_dvd.2 ⟨m, ?_⟩
      rw [hk0, hs]; linarith) m
  rw [hkk] at T3
  have Ep1 : ∑ a ∈ Finset.range (L + 1), (F a i - mbar p g (F a) i) * (A a j' - A a k) =
      incE p g h L F A i j' := Ep_eq_incE_mid0 d hg hhwg hi j'
  have Ep2 : ∑ a ∈ Finset.range (L + 1), (F a i' - mbar p g (F a) i') * (A a j' - A a k0) =
      incE p g h L F A i' j' := Ep_eq_incE_mid0 d hg hhwg hi' j'
  have z1 : incE p g h L F A i j' = 0 := JointMid0.increment_high d hg hhwg hi hj1 hj2
  have z2 : incE p g h L F A i' j' = 0 := JointMid0.increment_high d hg hhwg hi' hj1 hj2
  have key : ∑ a ∈ Finset.range (L + 1), (
      ((F a i - mbar p g (F a) i) * (A a j' - A a k) +
        (mbar p g (F a) j' + mbar p g (F a) k) * A a i +
        (mbar p g (F a) i - mbar p g (F a) k) * A a j' -
        (mbar p g (F a) j' + mbar p g (F a) i) * A a k) -
      ((F a i' - mbar p g (F a) i') * (A a j' - A a k0) +
        (mbar p g (F a) j' + mbar p g (F a) k0) * A a i' +
        (mbar p g (F a) i' - mbar p g (F a) k0) * A a j' -
        (mbar p g (F a) j' + mbar p g (F a) i') * A a k0)) =
      (∑ a ∈ Finset.range (L + 1), (F a i - mbar p g (F a) i) * (A a j' - A a k)) -
      (∑ a ∈ Finset.range (L + 1), (F a i' - mbar p g (F a) i') * (A a j' - A a k0)) +
      (∑ a ∈ Finset.range (L + 1),
        (mbar p g (F a) j' + mbar p g (F a) k) * (A a i - A a i')) -
      ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) i + mbar p g (F a) j') * (A a k - A a k0) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmi a, hmk a]; ring
  rw [Finset.sum_sub_distrib, E1, E2, hRii, sub_self] at key
  have T3' : ∑ a ∈ Finset.range (L + 1),
      (mbar p g (F a) i + mbar p g (F a) j') * (A a k - A a k0) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib] at T3 ⊢
    linear_combination T3
  have hΔ : ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) j' + mbar p g (F a) k) *
      (A a i - A a i') = 0 := by
    linear_combination (-1 : LambdaField) * key - Ep1 - z1 + Ep2 + z2 + T3'
  exact hΔ

/-- **The same for every private `j`** (`S` test). -/
theorem JointMid0.delta_private [CharZero LambdaField] (d : JointMid0 p q g D w h x T L U F A Rhs)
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
  have := JointMid0.delta_low d hg hhwg hi hi' hj'0 hj'L hj'p h1 h2
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) this
  rw [hmbm a j j' hcl.symm, hmbm a ((w : ℤ) + h + T - i - j) ((w : ℤ) + h + T - i - j')
    ((Int.ModEq.refl _).sub hcl.symm)]

/-- **`GriddedLift` at every gridded lift** (`S` test). -/
theorem JointMid0.griddedLift_all [CharZero LambdaField]
    (d : JointMid0 p q g D w h x T L U F A Rhs) (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g]) :
    GriddedLift p g w T L F A := by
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
    have := JointMid0.delta_private d hg hhwg hyg hy hr1 hrT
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

/-- **`JointMid0GriddedHard` is a theorem.** -/
theorem jointMid0GriddedHard_proved [CharZero LambdaField] : JointMid0GriddedHard := by
  intro p q g D w h x T L U F A Rhs d _ _ _
  have b := d.base
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD (Nat.pos_of_dvd_of_pos b.hDp b.hp)
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  exact JointMid0.griddedLift_all d hg hhwg

/-- **`JointMid0PairHard` is a theorem.** -/
theorem jointMid0PairHard_proved [CharZero LambdaField] : JointMid0PairHard :=
  jointMid0PairHard_of_gridded jointMid0GriddedHard_proved

/-- **`lem:joint-transfer` from `ThmPitch` alone.** -/
theorem lemJointTransfer_of_pitch [CharZero LambdaField] (hThm : ThmPitch) : LemJointTransfer :=
  lemJointTransfer_of_gridded_both hThm jointBlueGriddedHard_proved jointMid0GriddedHard_proved

end SkewRestorationClock.Joint
