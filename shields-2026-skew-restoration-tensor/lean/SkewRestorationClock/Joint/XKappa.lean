/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/XKappa.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.XFinal

/-!
# `lem:joint-transfer`: the exceptional reaches cancel; the `B₀` one-ended class from `κ_0 = 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:joint-pair`).

At a reach `a` with `T + a ≡ w (mod g)` the reflection `y ↦ w + h - a - y` of `F_a` maps the class of
`w` to the class of `T`, so the red means satisfy `F̄_a(u) + F̄_a(v) = 0` for `u ≡ w`, `v ≡ T`
(`exc_coef_zero`).  Hence `shiftExc'` holds for every `B₀` datum, and `shiftExc` reduces to the
reach `a = 0`: `κ_0 = F̄_0(class T)` (`JointBlue.shiftExc_of_kappa`).

`JointBlueKappa`: `κ_0 = 0` for every `B₀` datum with `T ≢ w` (true when `g ≤ h`, by `kappa_zero`).
`jointBlueCore_of_kappa : JointBlueKappa → JointBlueCore`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

theorem exc_coef_zero [CharZero LambdaField] (b : JointBase p q g D w h x T L U F) (hg : 0 < g)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) {a : ℕ} (ha : a ≤ L) (haE : T + (a : ℤ) ≡ (w : ℤ) [ZMOD g])
    {u v : ℤ} (hu : u ≡ (w : ℤ) [ZMOD g]) (hv : v ≡ T [ZMOD g]) :
    mbar p g (F a) u + mbar p g (F a) v = 0 := by
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hsk : ∀ y : ℤ, F a (((w : ℤ) + h - a) - y) = - F a y := fun y =>
    b.Fskew a ha _ _ (by rw [show (w : ℤ) + h - a - y + y = (w : ℤ) + ((h : ℤ) - a) by ring])
  have h1 := mbar_skew hg hgp (b.Fper a) hsk u
  have hcl : ((w : ℤ) + h - a - u) ≡ v [ZMOD g] := by
    refine Int.modEq_iff_dvd.2 ?_
    have e1 := Int.modEq_iff_dvd.1 hhwg
    have e2 := Int.modEq_iff_dvd.1 hu
    have e3 := Int.modEq_iff_dvd.1 hv
    have e4 := Int.modEq_iff_dvd.1 haE
    have h5 := dvd_sub (dvd_add (dvd_add (dvd_neg.2 e3) (dvd_neg.2 e4)) e1) e2
    convert h5 using 1; ring
  have h2 : mbar p g (F a) ((w : ℤ) + h - a - u) = mbar p g (F a) v :=
    per_eq_of_modEq (mbar_periodic hg hgp (b.Fper a)) hcl
  rw [h2] at h1
  linear_combination h1

theorem shiftExc'_true [CharZero LambdaField] (d : JointBlue p q g D w h x T L U F A)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) : shiftExc' p g D w h T L F A := by
  classical
  have hg : 0 < g := Nat.pos_of_dvd_of_pos d.base.hgD (Nat.pos_of_dvd_of_pos d.base.hDp d.base.hp)
  intro u v m hu hv hm
  refine Finset.sum_eq_zero fun a ha => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
  have haL : a ≤ L := by have := Finset.mem_range.1 h1; omega
  rw [exc_coef_zero d.base hg hhwg haL h2 hu hv, zero_mul]

/-- `κ_0 = 0` for every `B₀` datum with `T ≢ w`. -/
def JointBlueKappa : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField),
    JointBlue p q g D w h x T L U F A → ¬ T ≡ (w : ℤ) [ZMOD g] →
      ∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0

theorem JointBlue.shiftExc_of_kappa [CharZero LambdaField] (d : JointBlue p q g D w h x T L U F A)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) (hT : ¬ T ≡ (w : ℤ) [ZMOD g])
    (hκ : ∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0) : shiftExc p g D w h T L F A := by
  classical
  have hg : 0 < g := Nat.pos_of_dvd_of_pos d.base.hgD (Nat.pos_of_dvd_of_pos d.base.hDp d.base.hp)
  have hexc := shiftExc'_true d hhwg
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
    rw [hu0, hκ v hv]; ring

theorem jointBluePair_of_kappa [CharZero LambdaField] (hκ : JointBlueKappa) : JointBluePair := by
  intro p q g D w h x T L U F A d hT
  have b := d.base
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos b.hDp b.hp
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD hDpos
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  exact JointBlue.pairShift_of_shift d hg hhwg hT (JointBlue.shift_of_exc d hhwg
    (JointBlue.shiftExc_of_kappa d hhwg hT (hκ p q g D w h x T L U F A d hT)))

theorem jointBlueCore_of_kappa [CharZero LambdaField] (hκ : JointBlueKappa) : JointBlueCore :=
  jointBlueCore_of_pair (jointBluePair_of_kappa hκ)

theorem jointOneEnded_of_kappa [CharZero LambdaField] (hκ : JointBlueKappa) :
    Proper.JointOneEnded := jointOneEnded_of_pair (jointBluePair_of_kappa hκ)

/-- When `g ≤ h`, `κ_0 = 0`: the `B₀` core holds for such data without further input. -/
theorem jointBlueKappa_of_le [CharZero LambdaField] (d : JointBlue p q g D w h x T L U F A)
    (hgh : g ≤ h) (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) :
    ∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0 := fun v hv =>
  kappa_zero d.base (Nat.pos_of_dvd_of_pos d.base.hgD (Nat.pos_of_dvd_of_pos d.base.hDp d.base.hp))
    hgh (fun h1 => hT (hv.symm.trans h1))

end SkewRestorationClock.Joint
