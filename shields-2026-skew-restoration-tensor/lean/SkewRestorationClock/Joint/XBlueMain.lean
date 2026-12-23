/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/XBlueMain.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.XBlue

/-!
# `lem:joint-transfer`: `pairShift` from `GriddedLift`, `B₀` test

`JointBlue.pair_row`: the row at `(h + m, h + n, k)`, `k ≡ T`, reads `pairSum m n = -(S_A + S_B + S_C)`
with the three mean combinations at the gridded input `h + n`, the gridded input `h + m` and the
private output `k`.  `JointBlue.pairShift_of_gridded`: `GriddedLift` (two gridded slots) and the private
first argument (`priv_first_arg_mul`) make the three combinations independent of the lifts, hence
`pairSum m n = pairSum 0 n` for `m ∈ gℤ`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

theorem JointBlue.pair_row [CharZero LambdaField] (d : JointBlue p q g D w h x T L U F A)
    (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g]) (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) {m n : ℤ}
    (hm : (g : ℤ) ∣ m) (hn : (g : ℤ) ∣ n)
    (hrow : ∑ a ∈ Finset.range (L + 1), ysymZ (F a) (A a) ((h : ℤ) + m) ((h : ℤ) + n)
      ((w : ℤ) + h + T - ((h : ℤ) + m) - ((h : ℤ) + n)) = 0) :
    pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) m n =
      -(∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + m) +
          mbar p g (F a) ((w : ℤ) + h + T - ((h : ℤ) + m) - ((h : ℤ) + n))) * A a ((h : ℤ) + n) +
        ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + n) +
          mbar p g (F a) ((w : ℤ) + h + T - ((h : ℤ) + m) - ((h : ℤ) + n))) * A a ((h : ℤ) + m) +
        ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + m) + mbar p g (F a) ((h : ℤ) + n)) *
          A a ((w : ℤ) + h + T - ((h : ℤ) + m) - ((h : ℤ) + n))) := by
  have b := d.base
  set i : ℤ := (h : ℤ) + m with hi
  set j : ℤ := (h : ℤ) + n with hj
  set k : ℤ := (w : ℤ) + h + T - i - j with hk
  have hiw : i ≡ (w : ℤ) [ZMOD g] := by
    have := hhwg.add (Int.modEq_zero_iff_dvd.2 hm); rwa [add_zero] at this
  have hkp : ¬ k ≡ (w : ℤ) [ZMOD g] := by
    intro h1; apply hT
    have e1 := Int.modEq_iff_dvd.1 hhwg
    have e2 := Int.modEq_iff_dvd.1 h1
    refine Int.modEq_iff_dvd.2 ?_
    have h5 := dvd_sub (dvd_add e2 e1) (dvd_add hm hn)
    convert h5 using 1; rw [hk, hi, hj]; ring
  have hjw : j ≡ (w : ℤ) [ZMOD g] := by
    have := hhwg.add (Int.modEq_zero_iff_dvd.2 hn); rwa [add_zero] at this
  have hexp : ∑ a ∈ Finset.range (L + 1), ysymZ (F a) (A a) i j k =
      ∑ a ∈ Finset.range (L + 1), ((F a i - mbar p g (F a) i) * (A a j + A a k) +
        (F a j - mbar p g (F a) j) * (A a i + A a k)) +
      ((∑ a ∈ Finset.range (L + 1), (mbar p g (F a) i + mbar p g (F a) k) * A a j) +
        (∑ a ∈ Finset.range (L + 1), (mbar p g (F a) j + mbar p g (F a) k) * A a i) +
        ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) i + mbar p g (F a) j) * A a k) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    unfold ysymZ
    rw [← mbar_eq_good b hg haL hkp]
    ring
  have hP : ∑ a ∈ Finset.range (L + 1), ((F a i - mbar p g (F a) i) * (A a j + A a k) +
      (F a j - mbar p g (F a) j) * (A a i + A a k)) =
      pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) m n := by
    unfold pairSum remList
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    by_cases hga : g ∣ a
    · rw [if_pos hga]
      have hAk : A a k = - A a ((h : ℤ) + (m + n + a)) := d.Askew a _ _ (by
        rw [hk, hi, hj]
        rw [show (w : ℤ) + h + T - ((h : ℤ) + m) - ((h : ℤ) + n) + ((h : ℤ) + (m + n + a)) =
          (w : ℤ) + (T + a) by ring])
      rw [hAk]
      simp only [hi, hj]
      ring
    · rw [if_neg hga]
      have r1 := R_zero_of_not_dvd b hg hhwg haL hga hiw
      have r2 := R_zero_of_not_dvd b hg hhwg haL hga hjw
      rw [r1, r2]; ring
  rw [hexp, hP] at hrow
  linear_combination hrow


theorem JointBlue.pairShift_of_shift [CharZero LambdaField]
    (d : JointBlue p q g D w h x T L U F A) (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (hT : ¬ T ≡ (w : ℤ) [ZMOD g])
    (hS : ∀ u v m : ℤ, u ≡ (w : ℤ) [ZMOD g] → v ≡ T [ZMOD g] → (D : ℤ) ∣ m →
      ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) u + mbar p g (F a) v) *
        (A a ((h : ℤ) + m) - A a ((h : ℤ) + 0)) = 0) :
    pairShift 0 p g D h T L F A := by
  intro m n hm hn hfit
  have b := d.base
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hgm : (g : ℤ) ∣ m := (Int.natCast_dvd_natCast.2 b.hgD).trans hm
  obtain ⟨t0, ht0⟩ := id hgm
  set s : ℤ := (w : ℤ) + h + T with hs
  set k : ℤ := s - ((h : ℤ) + m) - ((h : ℤ) + n) with hk
  set k0 : ℤ := s - ((h : ℤ) + 0) - ((h : ℤ) + n) with hk0
  have hkk : k0 + (-t0) * g = k := by rw [hk, hk0]; linarith
  have hmb : ∀ a, ∀ x : ℤ, mbar p g (F a) (x + g) = mbar p g (F a) x := fun a x =>
    mbar_periodic hg hgp (b.Fper a) x
  have hmbm : ∀ a, ∀ x y : ℤ, x ≡ y [ZMOD g] → mbar p g (F a) x = mbar p g (F a) y := fun a x y h =>
    per_eq_of_modEq (hmb a) h
  have hlowh : ((h : ℤ) + 0) % (p : ℤ) ≤ (L : ℤ) + T := by
    have := b.hLℓ; have := b.hxh
    rw [add_zero, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (by omega : h < p))]
    push_cast at *; have : (0 : ℤ) ≤ x := by positivity
    linarith
  have rowA : ∑ a ∈ Finset.range (L + 1), ysymZ (F a) (A a) ((h : ℤ) + m) ((h : ℤ) + n)
      ((w : ℤ) + h + T - ((h : ℤ) + m) - ((h : ℤ) + n)) = 0 := by
    rcases hfit with h1 | h2
    · exact JointBlue.row_of_low d (by rw [show (h : ℤ) + m + ((h : ℤ) + n) + ((w : ℤ) + h + T - ((h : ℤ) + m) -
        ((h : ℤ) + n)) = (w : ℤ) + h + T by ring]) h1.2
    · have := JointBlue.row_of_low d (i := (h : ℤ) + n) (j := (h : ℤ) + m) (k := k)
        (by rw [hk, hs]; ring_nf; exact Int.ModEq.refl _) h2.2
      rw [← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold ysymZ; ring
  have rowB : ∑ a ∈ Finset.range (L + 1), ysymZ (F a) (A a) ((h : ℤ) + 0) ((h : ℤ) + n)
      ((w : ℤ) + h + T - ((h : ℤ) + 0) - ((h : ℤ) + n)) = 0 :=
    JointBlue.row_of_low d (by rw [show (h : ℤ) + 0 + ((h : ℤ) + n) + ((w : ℤ) + h + T - ((h : ℤ) + 0) -
        ((h : ℤ) + n)) = (w : ℤ) + h + T by ring]) hlowh
  have e1 := JointBlue.pair_row d hg hhwg hT hgm hn rowA
  have e2 := JointBlue.pair_row d hg hhwg hT (dvd_zero _) hn rowB
  rw [e1, e2]
  -- classes
  have hiw : (h : ℤ) + 0 ≡ (w : ℤ) [ZMOD g] := by rw [add_zero]; exact hhwg
  have hjw : (h : ℤ) + n ≡ (w : ℤ) [ZMOD g] := by
    have := hhwg.add (Int.modEq_zero_iff_dvd.2 hn); rwa [add_zero] at this
  have hkT : k ≡ T [ZMOD g] := by
    refine Int.modEq_iff_dvd.2 ?_
    have e1 := Int.modEq_iff_dvd.1 hhwg
    have h5 := dvd_add (dvd_add (dvd_neg.2 e1) hgm) hn
    convert h5 using 1; rw [hk, hs]; ring
  have hk0T : k0 ≡ T [ZMOD g] := by
    refine Int.modEq_iff_dvd.2 ?_
    have e1 := Int.modEq_iff_dvd.1 hhwg
    have h5 := dvd_add (dvd_neg.2 e1) hn
    convert h5 using 1; rw [hk0, hs]; ring
  have hk0p : ¬ k0 ≡ (w : ℤ) [ZMOD g] := fun h1 => hT (hk0T.symm.trans h1)
  have hmiC : ∀ a, mbar p g (F a) ((h : ℤ) + m) = mbar p g (F a) ((h : ℤ) + 0) := fun a =>
    hmbm a _ _ (Int.modEq_iff_dvd.2 ⟨-t0, by rw [ht0]; ring⟩)
  have hmkC : ∀ a, mbar p g (F a) k = mbar p g (F a) k0 := fun a =>
    hmbm a _ _ (Int.modEq_iff_dvd.2 ⟨t0, by rw [← hkk]; ring⟩)
  have SA : ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + m) + mbar p g (F a) k) *
        A a ((h : ℤ) + n) = ∑ a ∈ Finset.range (L + 1),
        (mbar p g (F a) ((h : ℤ) + 0) + mbar p g (F a) k0) * A a ((h : ℤ) + n) :=
    Finset.sum_congr rfl fun a _ => by rw [hmiC a, hmkC a]
  have SB : ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + n) + mbar p g (F a) k) *
        A a ((h : ℤ) + m) = ∑ a ∈ Finset.range (L + 1),
        (mbar p g (F a) ((h : ℤ) + n) + mbar p g (F a) k0) * A a ((h : ℤ) + 0) := by
    have := hS ((h : ℤ) + n) k m hjw hkT hm
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    have h2 := sub_eq_zero.1 this
    rw [h2]
    exact Finset.sum_congr rfl fun a _ => by rw [hmkC a]
  have SC : ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + m) + mbar p g (F a) ((h : ℤ) + n)) *
        A a k = ∑ a ∈ Finset.range (L + 1),
        (mbar p g (F a) ((h : ℤ) + 0) + mbar p g (F a) ((h : ℤ) + n)) * A a k0 := by
    have := JointBlue.priv_first_arg_mul d hg (i := (h : ℤ) + 0) (j := (h : ℤ) + n) (k := k0) hk0p
      (by
        have : k0 + ((h : ℤ) + 0) + ((h : ℤ) + n) = (w : ℤ) + h + T := by rw [hk0, hs]; ring
        rw [this]) (-t0)
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    rw [hkk] at this
    have h2 := sub_eq_zero.1 this
    rw [← h2]
    exact Finset.sum_congr rfl fun a _ => by rw [hmiC a]
  rw [SA, SB, SC]


theorem JointBlue.pairShift_of_gridded [CharZero LambdaField]
    (d : JointBlue p q g D w h x T L U F A) (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) (hX : GriddedLift p g w T L F A) :
    pairShift 0 p g D h T L F A := by
  refine JointBlue.pairShift_of_shift d hg hhwg hT fun u v m hu hv hm => ?_
  obtain ⟨t0, ht0⟩ := (Int.natCast_dvd_natCast.2 d.base.hgD).trans hm
  have hiw : (h : ℤ) + 0 ≡ (w : ℤ) [ZMOD g] := by rw [add_zero]; exact hhwg
  have := hX.mul (y := (h : ℤ) + 0) (u := u) (v := v) hiw hu hv t0
  rw [show (h : ℤ) + 0 + t0 * g = (h : ℤ) + m by rw [ht0]; ring] at this
  exact this

end SkewRestorationClock.Joint
