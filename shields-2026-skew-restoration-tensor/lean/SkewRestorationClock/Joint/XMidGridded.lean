/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/XMidGridded.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.XMidShift0
import SkewRestorationClock.Joint.XBlue
import SkewRestorationClock.Compensation.Comp2JointGridded

/-!
# `lem:joint-transfer`: `pairShift` of the `S` test from `GriddedLift`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:joint-pair`).

`JointMid0.pairShift_of_kappa` uses `κ_0 = 0` only for the shift of the combination at the pulse `h`
(`shift_zero`): `∑_a (F̄_a(u) + F̄_a(v)) (A_a(h + m) - A_a(h)) = 0`, `u ≡ w`, `v ≡ T`, `D ∣ m`.
`GriddedLift` (`Joint/XBlue`) states this combination for every lift `y ≡ w` and every shift in
`gℤ`, so it gives the same shift with `κ_0` unrestricted.

* `JointMid0.same_pulse_of_gridded`: a receiver in `V_*` against `0` at a fixed low pulse.
* `JointMid0.pairShift_of_gridded`: `pairShift 0` for `T ≢ w`.
* `JointMid0GriddedHard`: `GriddedLift` for the `S` data with `h < g`, `T ≢ w` and `κ_0 ≠ 0` on the
  class of `T`.  `jointMid0PairHard_of_gridded`: it gives `JointMid0PairHard`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}
  {Rhs : ℤ → ℤ → LambdaField}

/-- **A receiver in `V_*` against `0` at a fixed low pulse, from `GriddedLift`** (the `S`-test
analogue of `JointMid0.same_pulse` with `κ_0` unrestricted). -/
theorem JointMid0.same_pulse_of_gridded [CharZero LambdaField]
    (d : JointMid0 p q g D w h x T L U F A Rhs)
    (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) (hX : GriddedLift p g w T L F A)
    {a1 m : ℤ} (ha : (g : ℤ) ∣ a1) (hm : (D : ℤ) ∣ m) (hP1 : 0 ≤ (h : ℤ) + a1)
    (hPL : (h : ℤ) + a1 ≤ L + T) (hPp : (h : ℤ) + a1 < p) :
    pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) a1 m =
      pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) a1 0 := by
  have b := d.base
  have hgm : (g : ℤ) ∣ m := (Int.natCast_dvd_natCast.2 b.hgD).trans hm
  obtain ⟨t0, ht0⟩ := id hgm
  have r1 := JointMid0.pair_row d hg hhwg hT ha hgm hP1 hPL hPp
  have r2 := JointMid0.pair_row d hg hhwg hT ha (dvd_zero (g : ℤ)) hP1 hPL hPp
  set P : ℤ := (h : ℤ) + a1 with hPdef
  set s : ℤ := (w : ℤ) + h + T with hs
  have hPw : P ≡ (w : ℤ) [ZMOD g] := by
    have := hhwg.add (Int.modEq_zero_iff_dvd.2 ha); rwa [add_zero] at this
  have hiw : (h : ℤ) + 0 ≡ (w : ℤ) [ZMOD g] := by rw [add_zero]; exact hhwg
  have hkc : (s - P - ((h : ℤ) + m)) ≡ (s - P - ((h : ℤ) + 0)) [ZMOD g] :=
    Int.modEq_iff_dvd.2 ⟨t0, by rw [ht0]; ring⟩
  have hk0T : (s - P - ((h : ℤ) + 0)) ≡ T [ZMOD g] := by
    refine Int.modEq_iff_dvd.2 ?_
    have e2 := Int.modEq_iff_dvd.1 hPw
    convert dvd_neg.2 e2 using 1; rw [hs]; ring
  have hk0p : ¬ (s - P - ((h : ℤ) + 0)) ≡ (w : ℤ) [ZMOD g] := fun h1 => hT (hk0T.symm.trans h1)
  have hRh : Rhs P ((h : ℤ) + m) = Rhs P ((h : ℤ) + 0) := by
    have := JointMid0.Rhs_lift d hhwg hT hP1 hPL hPw hiw t0
    rw [show (h : ℤ) + 0 + t0 * g = (h : ℤ) + m by rw [ht0]; ring] at this; exact this
  have hmC : ∀ a, mbar p g (F a) ((h : ℤ) + m) = mbar p g (F a) ((h : ℤ) + 0) := fun a =>
    mbar_cls b hg a (Int.modEq_iff_dvd.2 ⟨-t0, by rw [ht0]; ring⟩)
  have hkC : ∀ a, mbar p g (F a) (s - P - ((h : ℤ) + m)) = mbar p g (F a) (s - P - ((h : ℤ) + 0)) :=
    fun a => mbar_cls b hg a hkc
  have S1 : ∑ a ∈ Finset.range (L + 1),
        (mbar p g (F a) P + mbar p g (F a) (s - P - ((h : ℤ) + m))) *
        A a ((h : ℤ) + m) =
      ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) P + mbar p g (F a) (s - P - ((h : ℤ) + 0))) *
        A a ((h : ℤ) + 0) := by
    have := hX.mul (y := (h : ℤ) + 0) (u := P) (v := s - P - ((h : ℤ) + 0)) hiw hPw hk0T t0
    rw [show (h : ℤ) + 0 + t0 * g = (h : ℤ) + m by rw [ht0]; ring] at this
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    refine (Finset.sum_congr rfl fun a _ => by rw [hkC a]).trans ?_
    exact sub_eq_zero.1 this
  have S2 : ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + m) -
        mbar p g (F a) (s - P - ((h : ℤ) + m))) * A a P =
      ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + 0) -
        mbar p g (F a) (s - P - ((h : ℤ) + 0))) * A a P :=
    Finset.sum_congr rfl fun a _ => by rw [hmC a, hkC a]
  have S3 : ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) P + mbar p g (F a) ((h : ℤ) + m)) *
        A a (s - P - ((h : ℤ) + m)) =
      ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) P + mbar p g (F a) ((h : ℤ) + 0)) *
        A a (s - P - ((h : ℤ) + 0)) := by
    have := JointMid0.priv_first_arg_mul d hg (y := s - P - ((h : ℤ) + 0)) (u := P)
      (v := (h : ℤ) + 0) hk0p (by
        have : P + ((h : ℤ) + 0) + (s - P - ((h : ℤ) + 0)) = (w : ℤ) + h + T := by rw [hs]; ring
        rw [this]) (-t0)
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    rw [show s - P - ((h : ℤ) + 0) + -t0 * g = s - P - ((h : ℤ) + m) by rw [ht0]; ring] at this
    refine (Finset.sum_congr rfl fun a _ => by rw [hmC a]).trans ?_
    exact sub_eq_zero.1 this
  rw [r1, r2, hRh, S1, S2, S3]

/-- **`pairShift` of the `S` test from `GriddedLift`**, for `T ≢ w`. -/
theorem JointMid0.pairShift_of_gridded [CharZero LambdaField]
    (d : JointMid0 p q g D w h x T L U F A Rhs)
    (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) (hX : GriddedLift p g w T L F A) :
    pairShift 0 p g D h T L F A := by
  have b := d.base
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hpZ : (0 : ℤ) < p := by exact_mod_cast b.hp
  have hhp : (h : ℤ) + 0 < p := by have := b.hxh; rw [add_zero]; exact_mod_cast (by omega : h < p)
  have hhL : (h : ℤ) + 0 ≤ L + T := by
    have := b.hLℓ; push_cast at this; rw [add_zero]
    have : (0 : ℤ) ≤ x := by positivity
    linarith
  have hh1 : (0 : ℤ) ≤ (h : ℤ) + 0 := by positivity
  set PS : ℤ → ℤ → LambdaField := fun a1 b1 =>
    pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) a1 b1 with hPS
  have hρ : ∀ a y, remList p g h F a (y + p) = remList p g h F a y := by
    intro a y
    unfold remList
    rw [show (h : ℤ) + (y + p) = ((h : ℤ) + y) + p by ring, b.Fper,
      Domino.per_of_dvd (c := (g : ℤ)) (d := (p : ℤ)) (by exact_mod_cast hgp)
        (fun z => mbar_periodic hg hgp (b.Fper a) z)]
  have hc : ∀ a y, (fun a n => A a ((h : ℤ) + n)) a (y + p) =
      (fun a n => A a ((h : ℤ) + n)) a y := by
    intro a y
    simp only
    rw [show (h : ℤ) + (y + p) = ((h : ℤ) + y) + p by ring, d.Aper]
  have hper : ∀ a1 b1 (k : ℤ), PS (a1 + k * p) b1 = PS a1 b1 := fun a1 b1 k =>
    Domino.per_add_mul (F := fun m => PS m b1) (c := (p : ℤ))
      (fun m => pairSum_per_add hρ hc m b1) a1 k
  have hcomm : ∀ a1 b1, PS a1 b1 = PS b1 a1 := fun a1 b1 => pairSum_comm a1 b1
  -- a low pulse residue
  have hlowrep : ∀ m : ℤ, (g : ℤ) ∣ m → 0 ≤ ((h : ℤ) + m) % (p : ℤ) →
      ((h : ℤ) + m) % (p : ℤ) ≤ (L : ℤ) + T →
      ∃ a1 : ℤ, (g : ℤ) ∣ a1 ∧ 0 ≤ (h : ℤ) + a1 ∧ (h : ℤ) + a1 ≤ L + T ∧ (h : ℤ) + a1 < p ∧
        ∃ k : ℤ, m = a1 + k * p ∧ ((D : ℤ) ∣ m → (D : ℤ) ∣ a1) := by
    intro m hm hr1 hr2
    have hdec := Int.emod_add_mul_ediv ((h : ℤ) + m) p
    have hlt := Int.emod_lt_of_pos ((h : ℤ) + m) hpZ
    refine ⟨((h : ℤ) + m) % (p : ℤ) - h, ?_, by linarith, by linarith, by linarith,
      ((h : ℤ) + m) / (p : ℤ), by linarith, fun hDm => ?_⟩
    · have : ((h : ℤ) + m) % (p : ℤ) - h = m - ((h : ℤ) + m) / (p : ℤ) * p := by linarith
      rw [this]
      exact dvd_sub hm (dvd_mul_of_dvd_right (by exact_mod_cast hgp) _)
    · have : ((h : ℤ) + m) % (p : ℤ) - h = m - ((h : ℤ) + m) / (p : ℤ) * p := by linarith
      rw [this]
      exact dvd_sub hDm (dvd_mul_of_dvd_right (by exact_mod_cast b.hDp) _)
  intro m n hm hn hfit
  have hgm : (g : ℤ) ∣ m := (Int.natCast_dvd_natCast.2 b.hgD).trans hm
  show PS m n = PS 0 n
  rcases hfit with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · obtain ⟨a1, ha, hP1, hPL, hPp, k, hk, hDa⟩ := hlowrep m hgm f1 f2
    have hDa1 := hDa hm
    have e1 : PS m n = PS a1 n := by rw [hk]; exact hper a1 n k
    have hd := JointMid0.delta_pulse d hg hhwg hT ha hn (dvd_zero (g : ℤ)) hP1 hPL hPp hh1
      hhL hhp
    have hz : PS a1 0 = PS 0 0 := by
      rw [hcomm]
      exact JointMid0.same_pulse_of_gridded d hg hhwg hT hX (dvd_zero (g : ℤ)) hDa1 hh1 hhL hhp
    rw [e1]
    show PS a1 n = PS 0 n
    have : PS a1 n - PS 0 n = PS a1 0 - PS 0 0 := hd
    rw [hz] at this
    linear_combination this
  · obtain ⟨b1, hb1, hP1, hPL, hPp, k, hk, hDb⟩ := hlowrep n hn f1 f2
    have e1 : PS n m = PS b1 m := by rw [hk]; exact hper b1 m k
    have e2 : PS n 0 = PS b1 0 := by rw [hk]; exact hper b1 0 k
    have hs : PS b1 m = PS b1 0 :=
      JointMid0.same_pulse_of_gridded d hg hhwg hT hX hb1 hm hP1 hPL hPp
    rw [hcomm m n, e1, hs, hcomm 0 n, e2]

/-- **Lift independence at a gridded first argument for the `S` data with `h < g`, `T ≢ w` and
`κ_0 ≠ 0` on the class of `T`** (the analogue of `JointBlueGriddedHard`). -/
def JointMid0GriddedHard : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField) (Rhs : ℤ → ℤ → LambdaField),
    JointMid0 p q g D w h x T L U F A Rhs → ¬ T ≡ (w : ℤ) [ZMOD g] → h < g →
      ¬ (∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0) → GriddedLift p g w T L F A

theorem jointMid0PairHard_of_gridded [CharZero LambdaField] (hX : JointMid0GriddedHard) :
    JointMid0PairHard := by
  intro p q g D w h x T L U F A Rhs d hT hhg hκ
  have b := d.base
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD (Nat.pos_of_dvd_of_pos b.hDp b.hp)
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  exact JointMid0.pairShift_of_gridded d hg hhwg hT (hX p q g D w h x T L U F A Rhs d hT hhg hκ)

/-- **`lem:joint-transfer` from `ThmPitch` and lift independence for the `B₀` and the `S` hard
cases.** -/
theorem lemJointTransfer_of_gridded_both [CharZero LambdaField] (hThm : ThmPitch)
    (hB : JointBlueGriddedHard) (hM : JointMid0GriddedHard) : LemJointTransfer :=
  lemJointTransfer_of_gridded_hard hThm hB (jointMid0PairHard_of_gridded hM)

end SkewRestorationClock.Joint

