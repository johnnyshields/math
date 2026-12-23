/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/XMidMain.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.XMid

/-!
# `lem:joint-transfer`: `pairShift` of the `S` test from `κ_0 = 0`

For `1 ≤ h`, `T ≢ w`, `κ_0 = 0`, `2g ≤ L + T`, `2g < p`: `JointMid.pairShift_of_kappa`.  The proof compares
rows at a fixed low pulse (`same_pulse`: a receiver in `V_*` against `0`, the right side cancelled by
`Rreg` in its second argument) and rows at two low pulses `h + a₁`, `h` (`delta_pulse`: the difference of
the pair sums is independent of the receiver; the pulse-`0` row and the symmetry of the pair sum
then give zero).  No relation between the right sides at different pulses is used.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}
  {Rhs : ℤ → ℤ → LambdaField}

theorem mbar_cls (b : JointBase p q g D w h x T L U F) (hg : 0 < g) (a : ℕ) {x y : ℤ}
    (hxy : x ≡ y [ZMOD g]) : mbar p g (F a) x = mbar p g (F a) y :=
  per_eq_of_modEq (fun z => mbar_periodic hg (b.hgD.trans b.hDp) (b.Fper a) z) hxy

theorem JointMid.Rhs_lift (d : JointMid p q g D w h x T L U F A Rhs)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) {P z : ℤ} (hP1 : 1 ≤ P)
    (hPL : P ≤ L + T) (hPw : P ≡ (w : ℤ) [ZMOD g]) (hz : z ≡ (w : ℤ) [ZMOD g]) (t : ℤ) :
    Rhs P (z + t * g) = Rhs P z := by
  refine per_int_mul (S := fun y => y ≡ (w : ℤ) [ZMOD g]) (fun y => ?_)
    (fun y hy => d.Rreg P y hP1 hPL (fun h => hT h.2) (fun h => ?_)) hz t
  · have e : y + g ≡ y [ZMOD g] := by simpa using Int.modEq_add_self y g
    exact ⟨fun h1 => e.trans h1, fun h1 => e.symm.trans h1⟩
  · apply hT
    obtain ⟨h1, h2⟩ := h
    have e : y + P - h - T ≡ (w : ℤ) + w - w - T [ZMOD g] :=
      ((hy.add hPw).sub hhwg).sub (Int.ModEq.refl T)
    have e2 : (w : ℤ) + w - w - T = w - T := by ring
    rw [e2] at e
    exact Int.modEq_iff_dvd.2 (Int.modEq_zero_iff_dvd.1 (e.symm.trans h2))

/-- A receiver in `V_*` against `0` at a fixed low pulse. -/
theorem JointMid.same_pulse [CharZero LambdaField] (d : JointMid p q g D w h x T L U F A Rhs)
    (hg : 0 < g) (h2L : 2 * (g : ℤ) ≤ L + T) (h2p : 2 * g < p) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) (hκ : ∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0)
    {a1 m : ℤ} (ha : (g : ℤ) ∣ a1) (hm : (D : ℤ) ∣ m) (hP1 : 1 ≤ (h : ℤ) + a1)
    (hPL : (h : ℤ) + a1 ≤ L + T) (hPp : (h : ℤ) + a1 < p) :
    pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) a1 m =
      pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) a1 0 := by
  have b := d.base
  have hgm : (g : ℤ) ∣ m := (Int.natCast_dvd_natCast.2 b.hgD).trans hm
  obtain ⟨t0, ht0⟩ := id hgm
  have r1 := JointMid.pair_row d hg hhwg hT ha hgm hP1 hPL hPp
  have r2 := JointMid.pair_row d hg hhwg hT ha (dvd_zero (g : ℤ)) hP1 hPL hPp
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
    have := JointMid.Rhs_lift d hhwg hT hP1 hPL hPw hiw t0
    rw [show (h : ℤ) + 0 + t0 * g = (h : ℤ) + m by rw [ht0]; ring] at this; exact this
  have hmC : ∀ a, mbar p g (F a) ((h : ℤ) + m) = mbar p g (F a) ((h : ℤ) + 0) := fun a =>
    mbar_cls b hg a (Int.modEq_iff_dvd.2 ⟨-t0, by rw [ht0]; ring⟩)
  have hkC : ∀ a, mbar p g (F a) (s - P - ((h : ℤ) + m)) = mbar p g (F a) (s - P - ((h : ℤ) + 0)) :=
    fun a => mbar_cls b hg a hkc
  have S1 : ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) P + mbar p g (F a) (s - P - ((h : ℤ) + m))) *
        A a ((h : ℤ) + m) =
      ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) P + mbar p g (F a) (s - P - ((h : ℤ) + 0))) *
        A a ((h : ℤ) + 0) := by
    have := shift_zero b hg hhwg d.Ahigh hκ (u := P) (v := s - P - ((h : ℤ) + 0)) (m := m) hPw hk0T hm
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
    have := JointMid.priv_first_arg_mul d hg h2L h2p (y := s - P - ((h : ℤ) + 0)) (u := P)
      (v := (h : ℤ) + 0) hk0p (by
        have : P + ((h : ℤ) + 0) + (s - P - ((h : ℤ) + 0)) = (w : ℤ) + h + T := by rw [hs]; ring
        rw [this]) (-t0)
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    rw [show s - P - ((h : ℤ) + 0) + -t0 * g = s - P - ((h : ℤ) + m) by rw [ht0]; ring] at this
    refine (Finset.sum_congr rfl fun a _ => by rw [hmC a]).trans ?_
    exact sub_eq_zero.1 this
  rw [r1, r2, hRh, S1, S2, S3]

end SkewRestorationClock.Joint
