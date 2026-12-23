/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/MidIncLow.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.IncLow
import SkewRestorationClock.Joint.MidPriv

/-!
# `lem:joint-transfer`: the gridded increment at a low pulse, `S` test

`JointMid.increment_low`: for a gridded `i` with `1 ≤ i ≤ L + T`, `i < p`, and `j` private at both
ends (`j ≢ w`, `j ≢ T` modulo `g`), the increment
`E(i,j) = ∑_{g ∣ a} R_a(i) (A_a(j) - A_a(j + i - h + a))` vanishes (`R_a = F_a - F̄_a`).
See `Joint/IncLow.lean` for the statement of the paper sentence.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}
  {Rhs : ℤ → ℤ → LambdaField}

theorem JointMid.increment_low [CharZero LambdaField] (d : JointMid p q g D w h x T L U F A Rhs)
    (hg : 0 < g) (h2L : 2 * (g : ℤ) ≤ L + T) (h2p : 2 * g < p) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    {i j : ℤ} (hi : i ≡ (w : ℤ) [ZMOD g]) (hi0 : 1 ≤ i)
    (hiL : i ≤ L + T) (hip : i < p) (hj1 : ¬ j ≡ (w : ℤ) [ZMOD g]) (hj2 : ¬ j ≡ T [ZMOD g]) :
    ∑ a ∈ Finset.range (L + 1), (if g ∣ a then
      (F a i - mbar p g (F a) i) * (A a j - A a (j + i - h + a)) else 0) = 0 := by
  have b := d.base
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hp := b.hp
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  set s : ℤ := (w : ℤ) + h + T with hs
  set jt : ℕ → ℤ := fun t => j + (t : ℤ) * g with hjt
  set kt : ℕ → ℤ := fun t => s - i - jt t with hkt
  set R : ℕ → ℤ → LambdaField := fun a y => F a y - mbar p g (F a) y with hR
  have hmb : ∀ a, ∀ x : ℤ, mbar p g (F a) (x + g) = mbar p g (F a) x := fun a x =>
    mbar_periodic hg hgp (b.Fper a) x
  have hmbm : ∀ a, ∀ x y : ℤ, x ≡ y [ZMOD g] → mbar p g (F a) x = mbar p g (F a) y := fun a x y h =>
    per_eq_of_modEq (hmb a) h
  have hjtc : ∀ t : ℕ, jt t ≡ j [ZMOD g] := fun t =>
    Int.modEq_iff_dvd.2 ⟨-t, by simp only [hjt]; ring⟩
  have hktc : ∀ t : ℕ, kt t ≡ s - i - j [ZMOD g] := fun t =>
    Int.modEq_iff_dvd.2 ⟨t, by simp only [hkt, hjt]; ring⟩
  have hjt1 : ∀ t : ℕ, ¬ jt t ≡ (w : ℤ) [ZMOD g] := fun t h => hj1 ((hjtc t).symm.trans h)
  have hk0 : ¬ s - i - j ≡ (w : ℤ) [ZMOD g] := by
    intro h1
    apply hj2
    have e1 := Int.modEq_iff_dvd.1 hhwg
    have e2 := Int.modEq_iff_dvd.1 hi
    have e3 := Int.modEq_iff_dvd.1 h1
    refine Int.modEq_iff_dvd.2 ?_
    have h5 := dvd_neg.2 (dvd_sub (dvd_add e3 e2) e1)
    convert h5 using 1
    rw [hs]; ring
  have hkt1 : ∀ t : ℕ, ¬ kt t ≡ (w : ℤ) [ZMOD g] := fun t h => hk0 ((hktc t).symm.trans h)
  set ci : ℕ → LambdaField := fun a => mbar p g (F a) i with hci
  set cj : ℕ → LambdaField := fun a => mbar p g (F a) j with hcj
  set ck : ℕ → LambdaField := fun a => mbar p g (F a) (s - i - j) with hck
  have hRhs : ∀ t : ℕ, Rhs i (jt t) = Rhs i j := by
    intro t
    induction t with
    | zero => simp [hjt]
    | succ t ih =>
      have := d.Rreg i (jt t) hi0 hiL (fun h => hjt1 t h.1) (fun h => hjt1 t h.1)
      rw [← ih, ← this]
      simp only [hjt]; push_cast; ring_nf
  have row : ∀ t : ℕ, ∑ a ∈ Finset.range (L + 1),
      (R a i * (A a (jt t) - A a (kt t)) + (cj a - ck a) * A a i +
        (ci a + ck a) * A a (jt t) - (ci a + cj a) * A a (kt t)) = Rhs i j := by
    intro t
    have h1 := d.Aeq i (jt t) (kt t) hi0 hiL hip (by
      rw [show i + jt t + kt t = (w : ℤ) + h + T by simp only [hkt]; rw [hs]; ring])
    rw [← hRhs t, ← h1]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    have f1 : F a (jt t) = cj a := by
      rw [← mbar_eq_good b hg haL (hjt1 t)]; exact hmbm a _ _ (hjtc t)
    have f2 : F a (kt t) = ck a := by
      rw [← mbar_eq_good b hg haL (hkt1 t)]; exact hmbm a _ _ (hktc t)
    rw [f1, f2]
    simp only [hR, hci]
    ring
  have hKj : ∀ t : ℕ, ∑ a ∈ Finset.range (L + 1), (ci a + ck a) * A a (jt (t + 1)) =
      ∑ a ∈ Finset.range (L + 1), (ci a + ck a) * A a (jt t) := by
    intro t
    have h1 := JointMid.priv_first_arg d hg h2L h2p (y := jt t) (u := i) (v := kt t) (hjt1 t) (by
      rw [show i + kt t + jt t = (w : ℤ) + h + T by simp only [hkt]; rw [hs]; ring])
    have e : ∀ a, mbar p g (F a) (kt t) = ck a := fun a => hmbm a _ _ (hktc t)
    simp only [e, show jt t + g = jt (t + 1) by simp only [hjt]; push_cast; ring] at h1
    simp only [mul_sub, Finset.sum_sub_distrib] at h1
    exact sub_eq_zero.1 h1
  have hKk : ∀ t : ℕ, ∑ a ∈ Finset.range (L + 1), (ci a + cj a) * A a (kt (t + 1)) =
      ∑ a ∈ Finset.range (L + 1), (ci a + cj a) * A a (kt t) := by
    intro t
    have h1 := JointMid.priv_first_arg d hg h2L h2p (y := kt (t + 1)) (u := i) (v := jt t) (hkt1 _) (by
      refine Int.modEq_iff_dvd.2 ⟨1, ?_⟩
      simp only [hkt, hjt]; push_cast; rw [hs]; ring)
    have e : ∀ a, mbar p g (F a) (jt t) = cj a := fun a => hmbm a _ _ (hjtc t)
    simp only [e, show kt (t + 1) + g = kt t by simp only [hkt, hjt]; push_cast; ring] at h1
    simp only [mul_sub, Finset.sum_sub_distrib] at h1
    exact (sub_eq_zero.1 h1).symm
  set Pc : LambdaField := ∑ a ∈ Finset.range (L + 1), (cj a - ck a) * A a i with hPc
  set E' : ℕ → LambdaField := fun t => ∑ a ∈ Finset.range (L + 1),
    R a i * (A a (jt t) - A a (kt t)) with hE'
  have hE'eq : ∀ t : ℕ, E' t = Rhs i j - Pc -
      ∑ a ∈ Finset.range (L + 1), (ci a + ck a) * A a (jt t) +
      ∑ a ∈ Finset.range (L + 1), (ci a + cj a) * A a (kt t) := by
    intro t
    have := row t
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
    simp only [hE', hPc]
    linear_combination this
  have hE'const : ∀ t : ℕ, E' t = E' 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [hE'eq (t + 1), hKj t, hKk t, ← hE'eq t, ih]
  -- reflection of the output
  have hEref : ∀ t : ℕ, E' t = ∑ a ∈ Finset.range (L + 1), (if g ∣ a then
      R a i * (A a (jt t) - A a (jt t + i - h + a)) else 0) := by
    intro t
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    by_cases hga : g ∣ a
    · rw [if_pos hga]
      have : A a (kt t) = A a (jt t + i - h + a) := d.Asymm a _ _ (by
        rw [show kt t + (jt t + i - h + a) = (w : ℤ) + (T + a) by simp only [hkt]; rw [hs]; ring])
      rw [this]
    · rw [if_neg hga]
      have := R_zero_of_not_dvd b hg hhwg haL hga hi
      simp only [hR]
      rw [this]; ring
  -- sum over the fiber
  have hfib : ∑ t ∈ Finset.range (p / g), E' t = 0 := by
    simp only [hEref]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    by_cases hga : g ∣ a
    · simp only [if_pos hga]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      obtain ⟨c0, hc0⟩ : (g : ℤ) ∣ i - h + a := by
        have e1 := Int.modEq_iff_dvd.1 hhwg
        have e2 := Int.modEq_iff_dvd.1 hi
        have h5 := dvd_add (dvd_sub e1 e2) (by exact_mod_cast hga : (g : ℤ) ∣ (a : ℤ))
        convert h5 using 1; ring
      have := sum_cycle_shift_int hg hgp (d.Aper a) c0 j
      have e : ∀ t : ℕ, jt t + i - h + a = j + c0 * g + (t : ℤ) * g := fun t => by
        simp only [hjt]
        have : (i : ℤ) - h + a = g * c0 := hc0
        linarith
      have e2' : ∑ t ∈ Finset.range (p / g), A a (jt t + i - h + a) =
          ∑ t ∈ Finset.range (p / g), A a (j + c0 * g + (t : ℤ) * g) :=
        Finset.sum_congr rfl fun t _ => by rw [e t]
      have e3' : ∑ t ∈ Finset.range (p / g), A a (jt t) =
          ∑ t ∈ Finset.range (p / g), A a (j + (t : ℤ) * g) := rfl
      rw [e2', this, e3', sub_self, mul_zero]
    · simp [hga]
  have hNpos : 0 < p / g := Nat.div_pos (Nat.le_of_dvd hp hgp) hg
  have hE0 : E' 0 = 0 := by
    have : ∑ t ∈ Finset.range (p / g), E' t = ((p / g : ℕ) : LambdaField) * E' 0 := by
      rw [Finset.sum_congr rfl (fun t _ => hE'const t)]; simp
    rw [this] at hfib
    exact (mul_eq_zero.1 hfib).resolve_left (Nat.cast_ne_zero.2 hNpos.ne')
  have h0 := hEref 0
  rw [hE0] at h0
  simp only [hjt, Nat.cast_zero, zero_mul, add_zero, hR] at h0
  exact h0.symm

end SkewRestorationClock.Joint
