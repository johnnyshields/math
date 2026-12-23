/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/XMidMain0.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.XMidMain
import SkewRestorationClock.Joint.MidIncHighLemmas0

/-!
# `lem:joint-transfer`: `pairShift` of the `S` test from `κ_0 = 0`

For `1 ≤ h`, `T ≢ w`, `κ_0 = 0`, `2g ≤ L + T`, `2g < p`: `JointMid0.pairShift_of_kappa`.  The proof compares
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

theorem JointMid0.pair_row [CharZero LambdaField] (d : JointMid0 p q g D w h x T L U F A Rhs)
    (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g]) (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) {a1 b1 : ℤ}
    (ha : (g : ℤ) ∣ a1) (hb : (g : ℤ) ∣ b1) (hP1 : 0 ≤ (h : ℤ) + a1)
    (hPL : (h : ℤ) + a1 ≤ L + T) (hPp : (h : ℤ) + a1 < p) :
    pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) a1 b1 =
      Rhs ((h : ℤ) + a1) ((h : ℤ) + b1) -
      (∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + a1) +
          mbar p g (F a) ((w : ℤ) + h + T - ((h : ℤ) + a1) - ((h : ℤ) + b1))) * A a ((h : ℤ) + b1)) -
      (∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + b1) -
          mbar p g (F a) ((w : ℤ) + h + T - ((h : ℤ) + a1) - ((h : ℤ) + b1))) * A a ((h : ℤ) + a1)) +
      ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + a1) + mbar p g (F a) ((h : ℤ) + b1)) *
          A a ((w : ℤ) + h + T - ((h : ℤ) + a1) - ((h : ℤ) + b1)) := by
  have b := d.base
  set P : ℤ := (h : ℤ) + a1 with hPdef
  set i : ℤ := (h : ℤ) + b1 with hi
  set k : ℤ := (w : ℤ) + h + T - P - i with hk
  have hPw : P ≡ (w : ℤ) [ZMOD g] := by
    have := hhwg.add (Int.modEq_zero_iff_dvd.2 ha); rwa [add_zero] at this
  have hiw : i ≡ (w : ℤ) [ZMOD g] := by
    have := hhwg.add (Int.modEq_zero_iff_dvd.2 hb); rwa [add_zero] at this
  have hkp : ¬ k ≡ (w : ℤ) [ZMOD g] := by
    intro h1; apply hT
    have e1 := Int.modEq_iff_dvd.1 hhwg
    have e2 := Int.modEq_iff_dvd.1 h1
    refine Int.modEq_iff_dvd.2 ?_
    have h5 := dvd_sub (dvd_add e2 e1) (dvd_add ha hb)
    convert h5 using 1; rw [hk, hPdef, hi]; ring
  have row := d.Aeq P i k hP1 hPL hPp (by rw [hk]; ring_nf; exact Int.ModEq.refl _)
  have hexp : ∑ a ∈ Finset.range (L + 1), (F a P * (A a i - A a k) + F a i * (A a P - A a k) -
        F a k * (A a P - A a i)) =
      ∑ a ∈ Finset.range (L + 1), ((F a P - mbar p g (F a) P) * (A a i - A a k) +
        (F a i - mbar p g (F a) i) * (A a P - A a k)) +
      ((∑ a ∈ Finset.range (L + 1), (mbar p g (F a) P + mbar p g (F a) k) * A a i) +
        (∑ a ∈ Finset.range (L + 1), (mbar p g (F a) i - mbar p g (F a) k) * A a P) -
        ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) P + mbar p g (F a) i) * A a k) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    rw [← mbar_eq_good b hg haL hkp]
    ring
  have hP : ∑ a ∈ Finset.range (L + 1), ((F a P - mbar p g (F a) P) * (A a i - A a k) +
      (F a i - mbar p g (F a) i) * (A a P - A a k)) =
      pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) a1 b1 := by
    unfold pairSum remList
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    by_cases hga : g ∣ a
    · rw [if_pos hga]
      have hAk : A a k = A a ((h : ℤ) + (a1 + b1 + a)) := d.Asymm a _ _ (by
        rw [hk, hPdef, hi]
        rw [show (w : ℤ) + h + T - ((h : ℤ) + a1) - ((h : ℤ) + b1) + ((h : ℤ) + (a1 + b1 + a)) =
          (w : ℤ) + (T + a) by ring])
      rw [hAk]
    · rw [if_neg hga]
      have r1 := R_zero_of_not_dvd b hg hhwg haL hga hPw
      have r2 := R_zero_of_not_dvd b hg hhwg haL hga hiw
      rw [r1, r2]; ring
  rw [hexp, hP] at row
  linear_combination row


theorem JointMid0.Rhs_lift (d : JointMid0 p q g D w h x T L U F A Rhs)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) {P z : ℤ} (hP1 : 0 ≤ P)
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
theorem JointMid0.same_pulse [CharZero LambdaField] (d : JointMid0 p q g D w h x T L U F A Rhs)
    (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) (hκ : ∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0)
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
    have := JointMid0.priv_first_arg_mul d hg (y := s - P - ((h : ℤ) + 0)) (u := P)
      (v := (h : ℤ) + 0) hk0p (by
        have : P + ((h : ℤ) + 0) + (s - P - ((h : ℤ) + 0)) = (w : ℤ) + h + T := by rw [hs]; ring
        rw [this]) (-t0)
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    rw [show s - P - ((h : ℤ) + 0) + -t0 * g = s - P - ((h : ℤ) + m) by rw [ht0]; ring] at this
    refine (Finset.sum_congr rfl fun a _ => by rw [hmC a]).trans ?_
    exact sub_eq_zero.1 this
  rw [r1, r2, hRh, S1, S2, S3]

end SkewRestorationClock.Joint
