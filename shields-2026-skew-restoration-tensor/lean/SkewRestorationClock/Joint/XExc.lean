/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/XExc.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.XBlueMain
import SkewRestorationClock.Joint.IncD0

/-!
# `lem:joint-transfer`: the shift input reduced to the exceptional reaches

`shiftExc`: for `u ≡ w`, `v ≡ T` and `D ∣ m`, `∑_a (F̄_a(u) + F̄_a(v)) (A_a(h+m) - A_a(h)) = 0` with the
sum over the reach `a = 0` and the exceptional reaches `T + a ≡ w (mod g)` only.  The other reaches
vanish by the period `D` of the higher levels (`JointBlue.shift_of_exc`).  `kappa_zero`: the red mean
of `F_0` at a private class vanishes when `g ≤ h` (low zeros), and at a gridded class always
(`mbar_zero_base`), so for `g ≤ h` the reach `a = 0` drops out as well.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

open Classical in
/-- **The shift statement on the exceptional reaches.** -/
def shiftExc (p g D w h : ℕ) (T : ℤ) (L : ℕ) (F A : ℕ → ℤ → LambdaField) : Prop :=
  ∀ u v m : ℤ, u ≡ (w : ℤ) [ZMOD g] → v ≡ T [ZMOD g] → (D : ℤ) ∣ m →
    ∑ a ∈ (Finset.range (L + 1)).filter (fun a : ℕ => a = 0 ∨ T + (a : ℤ) ≡ (w : ℤ) [ZMOD g]),
      (mbar p g (F a) u + mbar p g (F a) v) * (A a ((h : ℤ) + m) - A a ((h : ℤ) + 0)) = 0

theorem JointBlue.shift_of_exc (d : JointBlue p q g D w h x T L U F A) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (hexc : shiftExc p g D w h T L F A) :
    ∀ u v m : ℤ, u ≡ (w : ℤ) [ZMOD g] → v ≡ T [ZMOD g] → (D : ℤ) ∣ m →
      ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) u + mbar p g (F a) v) *
        (A a ((h : ℤ) + m) - A a ((h : ℤ) + 0)) = 0 := by
  classical
  intro u v m hu hv hm
  have h1 := hexc u v m hu hv hm
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (L + 1))
    (fun a : ℕ => a = 0 ∨ T + (a : ℤ) ≡ (w : ℤ) [ZMOD g])]
  rw [h1, zero_add]
  refine Finset.sum_eq_zero fun a ha => ?_
  obtain ⟨hr, hn⟩ := Finset.mem_filter.1 ha
  have haL : a ≤ L := by have := Finset.mem_range.1 hr; omega
  have ha0 : a ≠ 0 := fun h0 => hn (Or.inl h0)
  obtain ⟨k, hk⟩ := hm
  have hs : ¬ SimEnd g w (T + a) ((h : ℤ) + 0) := by
    rintro ⟨h1, h2⟩
    apply hn; right
    rw [add_zero] at h1 h2
    exact h2.symm.trans h1
  have := Ahigh_mul d.base.hgD d.Ahigh (by omega : 1 ≤ a) haL hs k
  rw [show (h : ℤ) + m = (h : ℤ) + 0 + k * D by rw [hk]; ring, this, sub_self, mul_zero]


/-- The red mean of `F_0` at a private class vanishes when `g ≤ h` (low zeros). -/
theorem kappa_zero (b : JointBase p q g D w h x T L U F) (hg : 0 < g) (hgh : g ≤ h) {v : ℤ}
    (hv : ¬ v ≡ (w : ℤ) [ZMOD g]) : mbar p g (F 0) v = 0 := by
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  rw [mbar_eq_good b hg (Nat.zero_le L) hv]
  set y : ℤ := v % (g : ℤ) with hy
  have hdec : y + (g : ℤ) * (v / (g : ℤ)) = v := Int.emod_add_mul_ediv v g
  have hyv : y ≡ v [ZMOD g] := Int.mod_modEq v g
  have hyp : ¬ y ≡ (w : ℤ) [ZMOD g] := fun h1 => hv (hyv.symm.trans h1)
  have hS : ∀ z : ℤ, ¬ z ≡ (w : ℤ) [ZMOD g] ↔ ¬ (z + g) ≡ (w : ℤ) [ZMOD g] := by
    intro z
    have e : z + g ≡ z [ZMOD g] := by simpa using Int.modEq_add_self z g
    constructor
    · intro h1 h2; exact h1 (e.symm.trans h2)
    · intro h1 h2; exact h1 (e.trans h2)
  have hper := per_int_mul (S := fun z => ¬ z ≡ (w : ℤ) [ZMOD g]) hS
    (fun z hz => b.Freg 0 (Nat.zero_le L) z (fun hs => hz hs.1)) hyp (v / (g : ℤ))
  rw [show y + (v / (g : ℤ)) * g = v by linarith] at hper
  rw [hper]
  apply b.Flow
  have h0 : 0 ≤ y := Int.emod_nonneg _ hgZ.ne'
  have hlt : y < g := Int.emod_lt_of_pos _ hgZ
  have hgp' : (g : ℤ) ≤ p := by exact_mod_cast Nat.le_of_dvd b.hp hgp
  rw [Int.emod_eq_of_lt h0 (by linarith)]
  have : (g : ℤ) ≤ h := by exact_mod_cast hgh
  simp only [Nat.cast_zero, sub_zero]
  linarith

open Classical in
/-- **The shift statement on the exceptional reaches `T + a ≡ w`** (for `g ≤ h` the reach `a = 0`
drops out). -/
def shiftExc' (p g D w h : ℕ) (T : ℤ) (L : ℕ) (F A : ℕ → ℤ → LambdaField) : Prop :=
  ∀ u v m : ℤ, u ≡ (w : ℤ) [ZMOD g] → v ≡ T [ZMOD g] → (D : ℤ) ∣ m →
    ∑ a ∈ (Finset.range (L + 1)).filter (fun a : ℕ => T + (a : ℤ) ≡ (w : ℤ) [ZMOD g]),
      (mbar p g (F a) u + mbar p g (F a) v) * (A a ((h : ℤ) + m) - A a ((h : ℤ) + 0)) = 0

theorem JointBlue.exc_of_exc' (d : JointBlue p q g D w h x T L U F A)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) (hgh : g ≤ h)
    (hexc : shiftExc' p g D w h T L F A) : shiftExc p g D w h T L F A := by
  classical
  have hg : 0 < g := Nat.pos_of_dvd_of_pos d.base.hgD (Nat.pos_of_dvd_of_pos d.base.hDp d.base.hp)
  intro u v m hu hv hm
  rw [← hexc u v m hu hv hm]
  symm
  refine Finset.sum_subset (fun a ha => ?_) (fun a ha hna => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_filter.2 ⟨h1, Or.inr h2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    have ha0 : a = 0 := by
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd (Finset.mem_filter.2 ⟨h1, h2⟩) hna
    subst ha0
    have hu0 : mbar p g (F 0) u = 0 := by
      have := mbar_zero_base d.base hg hhwg (u - h) (by
        have := Int.modEq_iff_dvd.1 (hu.trans hhwg.symm)
        simpa using dvd_neg.2 this)
      simpa using this
    have hvp : ¬ v ≡ (w : ℤ) [ZMOD g] := fun h1 => hT (hv.symm.trans h1)
    rw [hu0, kappa_zero d.base hg hgh hvp]; ring

end SkewRestorationClock.Joint
