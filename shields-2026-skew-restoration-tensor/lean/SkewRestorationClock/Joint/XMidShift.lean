/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/XMidShift.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.XMidMain
import SkewRestorationClock.Joint.IncMid

/-!
# `lem:joint-transfer`: `pairShift` of the `S` test from `κ_0 = 0` (assembly)

`JointMid.pairShift_of_kappa`: for `1 ≤ h`, `T ≢ w`, `κ_0 = 0`, `2g ≤ L + T`, `2g < p`, the pair shift
`pairShift 1` holds.  `delta_pulse`: the difference of the pair sums at two low pulses `h + a₁` and `h`
does not depend on the receiver; `same_pulse` and the symmetry of the pair sum give zero.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}
  {Rhs : ℤ → ℤ → LambdaField}

/-- The three mean combinations of the midpoint row at pulse `h + a₁`, input `h + b₁`. -/
noncomputable def midS1 (p g w h : ℕ) (T : ℤ) (L : ℕ) (F A : ℕ → ℤ → LambdaField) (a1 b1 : ℤ) :
    LambdaField :=
  ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + a1) +
    mbar p g (F a) ((w : ℤ) + h + T - ((h : ℤ) + a1) - ((h : ℤ) + b1))) * A a ((h : ℤ) + b1)

noncomputable def midS2 (p g w h : ℕ) (T : ℤ) (L : ℕ) (F A : ℕ → ℤ → LambdaField) (a1 b1 : ℤ) :
    LambdaField :=
  ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + b1) -
    mbar p g (F a) ((w : ℤ) + h + T - ((h : ℤ) + a1) - ((h : ℤ) + b1))) * A a ((h : ℤ) + a1)

noncomputable def midS3 (p g w h : ℕ) (T : ℤ) (L : ℕ) (F A : ℕ → ℤ → LambdaField) (a1 b1 : ℤ) :
    LambdaField :=
  ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) ((h : ℤ) + a1) + mbar p g (F a) ((h : ℤ) + b1)) *
    A a ((w : ℤ) + h + T - ((h : ℤ) + a1) - ((h : ℤ) + b1))

theorem midS1_pulse (b : JointBase p q g D w h x T L U F) (hg : 0 < g) {a1 : ℤ}
    (ha : (g : ℤ) ∣ a1) (b1 : ℤ) :
    midS1 p g w h T L F A a1 b1 = midS1 p g w h T L F A 0 b1 := by
  unfold midS1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mbar_cls b hg a (show (h : ℤ) + a1 ≡ (h : ℤ) + 0 [ZMOD g] from
      Int.modEq_iff_dvd.2 (by obtain ⟨t, ht⟩ := ha; exact ⟨-t, by rw [ht]; ring⟩)),
    mbar_cls b hg a (show (w : ℤ) + h + T - ((h : ℤ) + a1) - ((h : ℤ) + b1) ≡
      (w : ℤ) + h + T - ((h : ℤ) + 0) - ((h : ℤ) + b1) [ZMOD g] from
      Int.modEq_iff_dvd.2 (by obtain ⟨t, ht⟩ := ha; exact ⟨t, by rw [ht]; ring⟩))]

theorem midS2_recv (b : JointBase p q g D w h x T L U F) (hg : 0 < g) (a1 : ℤ) {b1 b1' : ℤ}
    (hb : (g : ℤ) ∣ b1) (hb' : (g : ℤ) ∣ b1') :
    midS2 p g w h T L F A a1 b1 = midS2 p g w h T L F A a1 b1' := by
  unfold midS2
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨t, ht⟩ := hb
  obtain ⟨t', ht'⟩ := hb'
  rw [mbar_cls b hg a (show (h : ℤ) + b1 ≡ (h : ℤ) + b1' [ZMOD g] from
      Int.modEq_iff_dvd.2 ⟨t' - t, by rw [ht, ht']; ring⟩),
    mbar_cls b hg a (show (w : ℤ) + h + T - ((h : ℤ) + a1) - ((h : ℤ) + b1) ≡
      (w : ℤ) + h + T - ((h : ℤ) + a1) - ((h : ℤ) + b1') [ZMOD g] from
      Int.modEq_iff_dvd.2 ⟨t - t', by rw [ht, ht']; ring⟩)]

theorem midS3_pulse [CharZero LambdaField] (d : JointMid p q g D w h x T L U F A Rhs) (hg : 0 < g)
    (h2L : 2 * (g : ℤ) ≤ L + T) (h2p : 2 * g < p) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) {a1 b1 : ℤ} (ha : (g : ℤ) ∣ a1) (hb : (g : ℤ) ∣ b1) :
    midS3 p g w h T L F A a1 b1 = midS3 p g w h T L F A 0 b1 := by
  have b := d.base
  obtain ⟨t, ht⟩ := ha
  have hjw : (h : ℤ) + b1 ≡ (w : ℤ) [ZMOD g] := by
    have := hhwg.add (Int.modEq_zero_iff_dvd.2 hb); rwa [add_zero] at this
  have hkp : ¬ ((w : ℤ) + h + T - ((h : ℤ) + 0) - ((h : ℤ) + b1)) ≡ (w : ℤ) [ZMOD g] := by
    intro h1; apply hT
    have e1 := Int.modEq_iff_dvd.1 hhwg
    have e2 := Int.modEq_iff_dvd.1 h1
    refine Int.modEq_iff_dvd.2 ?_
    have h5 := dvd_sub (dvd_add e2 e1) hb
    convert h5 using 1; ring
  have := JointMid.priv_first_arg_mul d hg h2L h2p
    (y := (w : ℤ) + h + T - ((h : ℤ) + 0) - ((h : ℤ) + b1)) (u := (h : ℤ) + 0) (v := (h : ℤ) + b1)
    hkp (by
      have : (h : ℤ) + 0 + ((h : ℤ) + b1) + ((w : ℤ) + h + T - ((h : ℤ) + 0) - ((h : ℤ) + b1)) =
        (w : ℤ) + h + T := by ring
      rw [this]) (-t)
  simp only [mul_sub, Finset.sum_sub_distrib] at this
  unfold midS3
  rw [show (w : ℤ) + h + T - ((h : ℤ) + 0) - ((h : ℤ) + b1) + -t * g =
    (w : ℤ) + h + T - ((h : ℤ) + a1) - ((h : ℤ) + b1) by rw [ht]; ring] at this
  have h2 := sub_eq_zero.1 this
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h2
  rw [mbar_cls b hg a (show (h : ℤ) + a1 ≡ (h : ℤ) + 0 [ZMOD g] from
    Int.modEq_iff_dvd.2 ⟨-t, by rw [ht]; ring⟩)]


theorem JointMid.delta_pulse [CharZero LambdaField] (d : JointMid p q g D w h x T L U F A Rhs)
    (hg : 0 < g) (h2L : 2 * (g : ℤ) ≤ L + T) (h2p : 2 * g < p) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) {a1 b1 b1' : ℤ} (ha : (g : ℤ) ∣ a1) (hb : (g : ℤ) ∣ b1)
    (hb' : (g : ℤ) ∣ b1') (hP1 : 1 ≤ (h : ℤ) + a1) (hPL : (h : ℤ) + a1 ≤ L + T)
    (hPp : (h : ℤ) + a1 < p) (hh1 : 1 ≤ (h : ℤ) + 0) (hhL : (h : ℤ) + 0 ≤ L + T)
    (hhp : (h : ℤ) + 0 < p) :
    pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) a1 b1 -
      pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) 0 b1 =
    pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) a1 b1' -
      pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) 0 b1' := by
  have b := d.base
  have r11 : pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) a1 b1 =
      Rhs ((h : ℤ) + a1) ((h : ℤ) + b1) - midS1 p g w h T L F A a1 b1 - midS2 p g w h T L F A a1 b1 +
        midS3 p g w h T L F A a1 b1 := JointMid.pair_row d hg hhwg hT ha hb hP1 hPL hPp
  have r12 : pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) a1 b1' =
      Rhs ((h : ℤ) + a1) ((h : ℤ) + b1') - midS1 p g w h T L F A a1 b1' - midS2 p g w h T L F A a1 b1' +
        midS3 p g w h T L F A a1 b1' := JointMid.pair_row d hg hhwg hT ha hb' hP1 hPL hPp
  have r01 : pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) 0 b1 =
      Rhs ((h : ℤ) + 0) ((h : ℤ) + b1) - midS1 p g w h T L F A 0 b1 - midS2 p g w h T L F A 0 b1 +
        midS3 p g w h T L F A 0 b1 :=
    JointMid.pair_row d hg hhwg hT (dvd_zero (g : ℤ)) hb hh1 hhL hhp
  have r02 : pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) 0 b1' =
      Rhs ((h : ℤ) + 0) ((h : ℤ) + b1') - midS1 p g w h T L F A 0 b1' - midS2 p g w h T L F A 0 b1' +
        midS3 p g w h T L F A 0 b1' :=
    JointMid.pair_row d hg hhwg hT (dvd_zero (g : ℤ)) hb' hh1 hhL hhp
  obtain ⟨t, ht⟩ := hb
  obtain ⟨t', ht'⟩ := hb'
  have hPw : (h : ℤ) + a1 ≡ (w : ℤ) [ZMOD g] := by
    have := hhwg.add (Int.modEq_zero_iff_dvd.2 ha); rwa [add_zero] at this
  have hhw0 : (h : ℤ) + 0 ≡ (w : ℤ) [ZMOD g] := by rw [add_zero]; exact hhwg
  have hz : (h : ℤ) + b1' ≡ (w : ℤ) [ZMOD g] := by
    have := hhwg.add (Int.modEq_zero_iff_dvd.2 ⟨t', ht'⟩); rwa [add_zero] at this
  have hRa : Rhs ((h : ℤ) + a1) ((h : ℤ) + b1) = Rhs ((h : ℤ) + a1) ((h : ℤ) + b1') := by
    have := JointMid.Rhs_lift d hhwg hT hP1 hPL hPw hz (t - t')
    rw [show (h : ℤ) + b1' + (t - t') * g = (h : ℤ) + b1 by rw [ht, ht']; ring] at this; exact this
  have hR0 : Rhs ((h : ℤ) + 0) ((h : ℤ) + b1) = Rhs ((h : ℤ) + 0) ((h : ℤ) + b1') := by
    have := JointMid.Rhs_lift d hhwg hT hh1 hhL hhw0 hz (t - t')
    rw [show (h : ℤ) + b1' + (t - t') * g = (h : ℤ) + b1 by rw [ht, ht']; ring] at this; exact this
  have e1 := midS1_pulse (A := A) b hg ha b1
  have e1' := midS1_pulse (A := A) b hg ha b1'
  have e2 := midS2_recv (A := A) b hg a1 (⟨t, ht⟩ : (g : ℤ) ∣ b1) (⟨t', ht'⟩ : (g : ℤ) ∣ b1')
  have e2' := midS2_recv (A := A) b hg 0 (⟨t, ht⟩ : (g : ℤ) ∣ b1) (⟨t', ht'⟩ : (g : ℤ) ∣ b1')
  have e3 := midS3_pulse d hg h2L h2p hhwg hT ha (⟨t, ht⟩ : (g : ℤ) ∣ b1)
  have e3' := midS3_pulse d hg h2L h2p hhwg hT ha (⟨t', ht'⟩ : (g : ℤ) ∣ b1')
  rw [r11, r12, r01, r02, hRa, hR0, e1, e1', e2, e2', e3, e3']
  ring


theorem JointMid.pairShift_of_kappa [CharZero LambdaField] (d : JointMid p q g D w h x T L U F A Rhs)
    (hg : 0 < g) (h2L : 2 * (g : ℤ) ≤ L + T) (h2p : 2 * g < p) (hhwg : (h : ℤ) ≡ w [ZMOD g])
    (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) (hκ : ∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0)
    (h1 : 1 ≤ h) : pairShift 1 p g D h T L F A := by
  have b := d.base
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hpZ : (0 : ℤ) < p := by exact_mod_cast b.hp
  have hhp : (h : ℤ) + 0 < p := by have := b.hxh; rw [add_zero]; exact_mod_cast (by omega : h < p)
  have hhL : (h : ℤ) + 0 ≤ L + T := by
    have := b.hLℓ; push_cast at this; rw [add_zero]
    have : (0 : ℤ) ≤ x := by positivity
    linarith
  have hh1 : (1 : ℤ) ≤ (h : ℤ) + 0 := by rw [add_zero]; exact_mod_cast h1
  set PS : ℤ → ℤ → LambdaField := fun a1 b1 =>
    pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) a1 b1 with hPS
  have hρ : ∀ a y, remList p g h F a (y + p) = remList p g h F a y := by
    intro a y
    unfold remList
    rw [show (h : ℤ) + (y + p) = ((h : ℤ) + y) + p by ring, b.Fper,
      Domino.per_of_dvd (c := (g : ℤ)) (d := (p : ℤ)) (by exact_mod_cast hgp)
        (fun z => mbar_periodic hg hgp (b.Fper a) z)]
  have hc : ∀ a y, (fun a n => A a ((h : ℤ) + n)) a (y + p) = (fun a n => A a ((h : ℤ) + n)) a y := by
    intro a y
    simp only
    rw [show (h : ℤ) + (y + p) = ((h : ℤ) + y) + p by ring, d.Aper]
  have hper : ∀ a1 b1 (k : ℤ), PS (a1 + k * p) b1 = PS a1 b1 := fun a1 b1 k =>
    Domino.per_add_mul (F := fun m => PS m b1) (c := (p : ℤ))
      (fun m => pairSum_per_add hρ hc m b1) a1 k
  have hcomm : ∀ a1 b1, PS a1 b1 = PS b1 a1 := fun a1 b1 => pairSum_comm a1 b1
  -- a low pulse residue
  have hlowrep : ∀ m : ℤ, (g : ℤ) ∣ m → 1 ≤ ((h : ℤ) + m) % (p : ℤ) →
      ((h : ℤ) + m) % (p : ℤ) ≤ (L : ℤ) + T →
      ∃ a1 : ℤ, (g : ℤ) ∣ a1 ∧ 1 ≤ (h : ℤ) + a1 ∧ (h : ℤ) + a1 ≤ L + T ∧ (h : ℤ) + a1 < p ∧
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
    have hd := JointMid.delta_pulse d hg h2L h2p hhwg hT ha hn (dvd_zero (g : ℤ)) hP1 hPL hPp hh1
      hhL hhp
    have hz : PS a1 0 = PS 0 0 := by
      rw [hcomm]
      exact JointMid.same_pulse d hg h2L h2p hhwg hT hκ (dvd_zero (g : ℤ)) hDa1 hh1 hhL hhp
    rw [e1]
    show PS a1 n = PS 0 n
    have : PS a1 n - PS 0 n = PS a1 0 - PS 0 0 := hd
    rw [hz] at this
    linear_combination this
  · obtain ⟨b1, hb1, hP1, hPL, hPp, k, hk, hDb⟩ := hlowrep n hn f1 f2
    have e1 : PS n m = PS b1 m := by rw [hk]; exact hper b1 m k
    have e2 : PS n 0 = PS b1 0 := by rw [hk]; exact hper b1 0 k
    have hs : PS b1 m = PS b1 0 :=
      JointMid.same_pulse d hg h2L h2p hhwg hT hκ hb1 hm hP1 hPL hPp
    rw [hcomm m n, e1, hs, hcomm 0 n, e2]

end SkewRestorationClock.Joint
