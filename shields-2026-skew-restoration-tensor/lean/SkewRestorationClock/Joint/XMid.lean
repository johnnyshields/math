/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/XMid.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.XKappa
import SkewRestorationClock.Joint.MidIncHighLemmas

/-!
# `lem:joint-transfer`: the one-ended class of the `S` test, rows and shifts

`pairSum_per`: the pair sum is `p`-periodic in the pulse.  `shift_zero`: for `κ_0 = 0` the shift
`∑_a (F̄_a(u) + F̄_a(v))(A_a(h + m) - A_a(h)) = 0` (`u ≡ w`, `v ≡ T`, `D ∣ m`): the reach `a = 0`
vanishes by `κ_0 = 0` and `ω_0 = 0`, the exceptional reaches by `exc_coef_zero`, the others by the
period `D` of the higher levels.  `JointMid.pair_row`: the midpoint row at a gridded pulse `h + a₁`, a
gridded second argument `h + b₁` and the private output `k ≡ T`,
`pairSum a₁ b₁ = Rhs - S₁ - S₂ + S₃`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}
  {Rhs : ℤ → ℤ → LambdaField}

theorem pairSum_per_add {K : Type*} [Field K] {g L p : ℕ} {ρ c : ℕ → ℤ → K}
    (hρ : ∀ a y, ρ a (y + p) = ρ a y) (hc : ∀ a y, c a (y + p) = c a y) (m n : ℤ) :
    pairSum g L ρ c (m + p) n = pairSum g L ρ c m n := by
  unfold pairSum
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [hρ, hc, show m + p + n + a = (m + n + a) + p by ring, hc]
  · rfl

theorem shift_zero [CharZero LambdaField] (b : JointBase p q g D w h x T L U F) (hg : 0 < g)
    (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (Ahigh : ∀ a : ℕ, 1 ≤ a → a ≤ L → ∀ y : ℤ, ¬ SimEnd g w (T + a) y → A a (y + D) = A a y)
    (hκ : ∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0) {u v m : ℤ}
    (hu : u ≡ (w : ℤ) [ZMOD g]) (hv : v ≡ T [ZMOD g]) (hm : (D : ℤ) ∣ m) :
    ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) u + mbar p g (F a) v) *
      (A a ((h : ℤ) + m) - A a ((h : ℤ) + 0)) = 0 := by
  classical
  refine Finset.sum_eq_zero fun a ha => ?_
  have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
  by_cases ha0 : a = 0
  · subst ha0
    have hu0 : mbar p g (F 0) u = 0 := by
      have := mbar_zero_base b hg hhwg (u - h) (by
        have := Int.modEq_iff_dvd.1 (hu.trans hhwg.symm)
        simpa using dvd_neg.2 this)
      simpa using this
    rw [hu0, hκ v hv]; ring
  · by_cases haE : T + (a : ℤ) ≡ (w : ℤ) [ZMOD g]
    · rw [exc_coef_zero b hg hhwg haL haE hu hv, zero_mul]
    · obtain ⟨k, hk⟩ := hm
      have hs : ¬ SimEnd g w (T + a) ((h : ℤ) + 0) := by
        rintro ⟨h1, h2⟩
        apply haE
        rw [add_zero] at h1 h2
        exact h2.symm.trans h1
      have := Ahigh_mul b.hgD Ahigh (by omega : 1 ≤ a) haL hs k
      rw [show (h : ℤ) + m = (h : ℤ) + 0 + k * D by rw [hk]; ring, this, sub_self, mul_zero]


theorem JointMid.pair_row [CharZero LambdaField] (d : JointMid p q g D w h x T L U F A Rhs)
    (hg : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g]) (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) {a1 b1 : ℤ}
    (ha : (g : ℤ) ∣ a1) (hb : (g : ℤ) ∣ b1) (hP1 : 1 ≤ (h : ℤ) + a1)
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

end SkewRestorationClock.Joint
