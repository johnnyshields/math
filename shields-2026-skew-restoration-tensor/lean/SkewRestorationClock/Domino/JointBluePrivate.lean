/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/JointBluePrivate.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.JointBlueStep
import SkewRestorationClock.Proper.RedGridded
import SkewRestorationClock.Proper.RedMeanLists
import SkewRestorationClock.Domino.LeadBridge7

/-!
# The `B₀` test at private ends

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`): "Summing `eq:joint-increment` on each active orbit yields period `d_*` for
the two-private entries."

`JointIncrementVanishes` is the named input of the gridded step (`eq:joint-increment`, the sentence
shared with `lem:red-supply`): `Proper.BlueIncrementVanishes` for the lists `F a`, `A a` with
`q := g`, the remainder `R a = F a - mbar p g (F a)` and the private ends
`¬ j ≡ w`, `¬ j ≡ T (mod g)`.

`JointBlue.mbar_zero`: the `g`-mean of `F 0` vanishes on the class of `h` when `h ≡ w (mod g)`
(reflection about `w + h`).  `JointBlue.period_private`: from `JointIncrementVanishes`, `A 0` has
period `d_*` at every private end, by `Proper.G_period_of_blueIncrement` with `q := g`,
`G c = A (L + 1 - c)`, `θ_n = R_0(h + n)`.

Sorry-free; conditional on `JointIncrementVanishes` and `h ≡ w (mod g)`.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries SkewRestorationClock.Proper

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

/-- **The gridded blue increment vanishes** (named input, `eq:joint-increment`). -/
def JointIncrementVanishes (p g w h : ℕ) (T : ℤ) (L : ℕ) (F A : ℕ → ℤ → LambdaField) : Prop :=
  BlueIncrementVanishes g (L + 1) (w : ℤ) (h : ℤ) (fun a y => F a y - mbar p g (F a) y)
    (fun c y => A (L + 1 - c) y) (fun j => ¬ j ≡ (w : ℤ) [ZMOD g] ∧ ¬ j ≡ T [ZMOD g])

/-- **The mean of the top red level vanishes on the class of `h + n`** for `g ∣ n`, when
`h ≡ w (mod g)`. -/
theorem JointBlue.mbar_zero (d : JointBlue p q g D w h x T L U F A) (hg : 0 < g)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) (n : ℤ) (hgn : (g : ℤ) ∣ n) :
    mbar p g (F 0) ((h : ℤ) + n) = 0 := by
  have hgp : g ∣ p := d.base.hgD.trans d.base.hDp
  have hper := d.base.Fper 0
  have hs : ∀ y : ℤ, F 0 (((w : ℤ) + h) - y) = - F 0 y := fun y =>
    d.base.Fskew 0 (Nat.zero_le _) _ _ (by
      rw [show ((w : ℤ) + h - y) + y = (w : ℤ) + ((h : ℤ) - ((0 : ℕ) : ℤ)) by push_cast; ring])
  have hmsk := mbar_skew hg hgp hper hs (h : ℤ)
  have hP : Function.Periodic (mbar p g (F 0)) (g : ℤ) := fun y => mbar_periodic hg hgp hper y
  obtain ⟨k, hk⟩ := hgn
  obtain ⟨k', hk'⟩ := Int.modEq_iff_dvd.1 hhwg
  have e1 : mbar p g (F 0) ((h : ℤ) + n) = mbar p g (F 0) h := by
    rw [hk, mul_comm]; exact hP.int_mul k h
  have e2 : mbar p g (F 0) ((w : ℤ) + h - h) = mbar p g (F 0) h := by
    rw [show (w : ℤ) + h - h = h + g * k' by linarith, mul_comm]; exact hP.int_mul k' h
  rw [e2] at hmsk
  rw [e1]
  have h2 : (2 : LambdaField) * mbar p g (F 0) h = 0 := by linear_combination hmsk
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **`A_{-T}` has period `d_*` at the private ends**, from the vanishing gridded increment. -/
theorem JointBlue.period_private (d : JointBlue p q g D w h x T L U F A) (hg : 0 < g)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) (hInc : JointIncrementVanishes p g w h T L F A) :
    ∀ j : ℤ, ¬ j ≡ (w : ℤ) [ZMOD g] → ¬ j ≡ T [ZMOD g] → A 0 (j + D) = A 0 j := by
  intro j hj1 hj2
  have hgD := d.base.hgD
  have hDp := d.base.hDp
  have hgp : g ∣ p := hgD.trans hDp
  have hp0 := d.base.hp
  set R : ℕ → ℤ → LambdaField := fun a y => F a y - mbar p g (F a) y with hR
  have hgen' : (D : ℤ) ∈ AddSubgroup.closure (insert (p : ℤ)
      {n : ℤ | 0 < n ∧ n < p ∧ R 0 ((h : ℤ) + n) ≠ 0 ∧ (D : ℤ) ∣ n}) := by
    classical
    have hS := gcd_mem_closure
      (insert p ((Finset.Ioo 0 p).filter fun n => q ∣ n ∧ F 0 ((h : ℤ) + n) ≠ 0))
    have hg0 := d.base.hgen
    rw [hg0] at hS
    have hle : AddSubgroup.closure (((↑) : ℕ → ℤ) '' (((insert p ((Finset.Ioo 0 p).filter fun n =>
        q ∣ n ∧ F 0 ((h : ℤ) + n) ≠ 0)) : Finset ℕ) : Set ℕ)) ≤ AddSubgroup.closure (insert (p : ℤ)
        {n : ℤ | 0 < n ∧ n < p ∧ R 0 ((h : ℤ) + n) ≠ 0 ∧ (D : ℤ) ∣ n}) := by
      rw [AddSubgroup.closure_le]
      rintro z ⟨n, hn, rfl⟩
      apply AddSubgroup.subset_closure
      have hDn : D ∣ n := by
        have := Finset.gcd_dvd (f := id) (Finset.mem_coe.1 hn)
        rwa [hg0] at this
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_Ioo] at hn
      rcases hn with rfl | ⟨⟨hn0, hnp⟩, hnq, hnF⟩
      · exact Or.inl rfl
      · right
        refine ⟨by exact_mod_cast hn0, by exact_mod_cast hnp, ?_, by exact_mod_cast hDn⟩
        have hgn : (g : ℤ) ∣ (n : ℤ) := by exact_mod_cast hgD.trans hDn
        have hm := d.mbar_zero hg hhwg (n : ℤ) hgn
        simp only [hR, hm, sub_zero]
        exact hnF
    exact hle hS
  have hPriv : ∀ j m : ℤ, (g : ℤ) ∣ m →
      ((fun j : ℤ => ¬ j ≡ (w : ℤ) [ZMOD g] ∧ ¬ j ≡ T [ZMOD g]) (j + m) ↔
        (fun j : ℤ => ¬ j ≡ (w : ℤ) [ZMOD g] ∧ ¬ j ≡ T [ZMOD g]) j) := by
    intro j m hm
    have e : j + m ≡ j [ZMOD g] := (Int.modEq_iff_dvd.2 (by simpa using hm)).symm
    simp only
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (e.trans h), fun h => h2 (e.trans h)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (e.symm.trans h), fun h => h2 (e.symm.trans h)⟩
  have hGlow : ∀ c : ℕ, 0 < c → c < L + 1 → g ∣ L + 1 - c → ∀ j : ℤ,
      ((fun j : ℤ => ¬ j ≡ (w : ℤ) [ZMOD g] ∧ ¬ j ≡ T [ZMOD g]) j) →
      (fun (c : ℕ) (y : ℤ) => A (L + 1 - c) y) c (j + D) =
        (fun (c : ℕ) (y : ℤ) => A (L + 1 - c) y) c j := by
    intro c hc0 hcL _ j hj
    exact d.Ahigh (L + 1 - c) (by omega) (by omega) j (fun hs => hj.1 hs.1)
  have hres := G_period_of_blueIncrement (K := LambdaField) (p := p) (q := g) (d := D) (A := L + 1)
    (by omega) hp0 (w : ℤ) (h : ℤ) hhwg R (fun c y => A (L + 1 - c) y)
    (fun j : ℤ => ¬ j ≡ (w : ℤ) [ZMOD g] ∧ ¬ j ≡ T [ZMOD g]) hPriv
    (fun x => by simpa using d.Aper 0 x) hGlow (fun n => R 0 ((h : ℤ) + n)) (fun n => rfl)
    (by exact_mod_cast hgD) (by exact_mod_cast hgp)
    (fun n _ _ _ hDn => (Int.natCast_dvd_natCast.2 hgD).trans hDn) hInc hgen' (j := j) ⟨hj1, hj2⟩
  simpa using hres

theorem dvd_emod_iff' {d m a : ℤ} (hd : d ∣ m) : d ∣ a % m ↔ d ∣ a := by
  rw [Int.emod_def]
  constructor
  · intro h
    have := dvd_add h (hd.mul_right (a / m))
    simpa using this
  · intro h
    exact dvd_sub h (hd.mul_right _)

/-- **`d_*` divides `w - h`** (reflection of the active shifts about `w + h`): the reflected row of
an active shift is active or zero, and `d_*` divides `p` and every active shift. -/
theorem JointBase.dvd_w_sub_h (b : JointBase p q g D w h x T L U F) : (D : ℤ) ∣ (w : ℤ) - h := by
  classical
  have hg0 := b.hgen
  have hdiv : ∀ n : ℕ, 0 < n → n < p → q ∣ n → F 0 ((h : ℤ) + n) ≠ 0 → D ∣ n := by
    intro n hn0 hnp hqn hF
    have : n ∈ insert p ((Finset.Ioo 0 p).filter fun n => q ∣ n ∧ F 0 ((h : ℤ) + n) ≠ 0) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioo]
      exact Or.inr ⟨⟨hn0, hnp⟩, hqn, hF⟩
    have := Finset.gcd_dvd (f := id) this
    rwa [hg0] at this
  obtain ⟨hqx, hFx⟩ := b.hθx
  have hx0 := b.hx
  have hxp : x < p := by have := b.hxh; omega
  have hDx : D ∣ x := hdiv x hx0 hxp hqx hFx
  have hpZ : (0 : ℤ) < p := by exact_mod_cast b.hp
  set z : ℤ := (w : ℤ) - x with hz
  have hFz : F 0 z = - F 0 ((h : ℤ) + x) := by
    refine b.Fskew 0 (Nat.zero_le _) z ((h : ℤ) + x) ?_
    rw [hz, show (w : ℤ) - x + ((h : ℤ) + x) = (w : ℤ) + ((h : ℤ) - ((0 : ℕ) : ℤ)) by push_cast; ring]
  have hFz0 : F 0 z ≠ 0 := by rw [hFz]; exact neg_ne_zero.2 hFx
  set n' : ℕ := ((z - h) % (p : ℤ)).toNat with hn'
  have hn'Z : (n' : ℤ) = (z - h) % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hmod : (h : ℤ) + n' ≡ z [ZMOD p] := by
    rw [hn'Z]
    have := (Int.mod_modEq (z - h) p)
    have := this.add_left (h : ℤ)
    simpa using this
  have hFn : F 0 ((h : ℤ) + n') ≠ 0 := by
    rw [per_eq_of_modEq (F := F 0) (c := (p : ℤ)) (fun y => b.Fper 0 y) hmod]
    exact hFz0
  have hDp : (D : ℤ) ∣ p := by exact_mod_cast b.hDp
  have hqp : (q : ℤ) ∣ p := by exact_mod_cast b.hqg.trans (b.hgD.trans b.hDp)
  have hqn' : q ∣ n' := by
    have h1 : (q : ℤ) ∣ (n' : ℤ) := by
      rw [hn'Z]
      have h2 : (q : ℤ) ∣ z - h := by
        have hhw := b.hhw
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hhw
        obtain ⟨m, hm⟩ := hqx
        have hm' : (x : ℤ) = q * m := by exact_mod_cast hm
        exact ⟨k - m, by rw [hz]; linear_combination hk - hm'⟩
      exact (dvd_emod_iff' hqp).2 h2
    exact_mod_cast h1
  have hDzh : (D : ℤ) ∣ z - h := by
    by_cases h0 : n' = 0
    · have : (z - h) % (p : ℤ) = 0 := by rw [← hn'Z, h0]; rfl
      exact hDp.trans (Int.dvd_of_emod_eq_zero this)
    · have hnp : n' < p := by
        have := Int.emod_lt_of_pos (z - h) hpZ
        omega
      have := hdiv n' (Nat.pos_of_ne_zero h0) hnp hqn' hFn
      have h3 : (D : ℤ) ∣ (z - h) % p := by rw [← hn'Z]; exact_mod_cast this
      exact (dvd_emod_iff' hDp).1 h3
  have hDxZ : (D : ℤ) ∣ (x : ℤ) := by exact_mod_cast hDx
  have : (w : ℤ) - h = (z - h) + x := by rw [hz]; ring
  rw [this]
  exact dvd_add hDzh hDxZ

/-- **`A_{-T}` has period `d_*` at the private ends**, from `JointIncrementVanishes` alone
(`h ≡ w (mod g)` follows from `g ∣ d_* ∣ w - h`). -/
theorem JointBlue.period_private' (d : JointBlue p q g D w h x T L U F A) (hg : 0 < g)
    (hInc : JointIncrementVanishes p g w h T L F A) :
    ∀ j : ℤ, ¬ j ≡ (w : ℤ) [ZMOD g] → ¬ j ≡ T [ZMOD g] → A 0 (j + D) = A 0 j :=
  d.period_private hg (Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 d.base.hgD).trans
    d.base.dvd_w_sub_h)) hInc

end SkewRestorationClock.Domino
