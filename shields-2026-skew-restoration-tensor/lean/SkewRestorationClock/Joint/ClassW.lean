/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/ClassW.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.PairMain
import SkewRestorationClock.Joint.Assemble

/-!
# `lem:joint-transfer`: the input-gridded class of a test

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:joint-pair`): "If `T ≡ w (mod g)`, only simultaneous entries remain.
Otherwise take `V = gℤ/pℤ`, `V_* = d_*ℤ/pℤ`, `i = h + m`, `j = h + n`, `m, n ∈ V`. ...  Reflection
of `k` leaves `eq:joint-pair` constant in its partner. ... Intersecting the low rows and low
columns gives one common constant whenever either physical argument is low."

* `pairConstant`: that sentence, for lists `F a`, `A a` of a test, as a statement (a `Prop`): there
  is one constant `C` with `pairSum ... m n = C` for all `m, n ∈ gℤ` such that `h + m` or `h + n`
  is low (`≤ L + T` modulo `p`), where `ρ a n = R_a(h + n)` is the remainder of the red level at the
  class of `w` and `c a n = A_a(h + n)`.  It is a named input of each test.
* `pairShift`: the part of it that the argument consumes (pulse in `V_*` against pulse `0`).
* `period_classW`: from `pairShift` and `T ≢ w (mod g)`, `A_{-T}` has period `D` on the class
  `y ≡ w (mod g)`, by `PairData.period`.
* `period_classes`: together with the period at the private ends, `A_{-T}` has period `D` outside
  the simultaneous `g`-end, by `period_of_private_classW` (the class `y ≡ T` by reflection).

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

/-- **The remainder list `ρ a n = R_a(h + n)`** of the red levels at the class of `w`. -/
noncomputable def remList (p g h : ℕ) (F : ℕ → ℤ → LambdaField) : ℕ → ℤ → LambdaField :=
  fun a n => F a ((h : ℤ) + n) - mbar p g (F a) ((h : ℤ) + n)

/-- **The pair constancy** (`eq:joint-pair`, "constant in its partner"): one constant for all pairs
`m, n ∈ gℤ` one of which is low. -/
def pairConstant (p g h : ℕ) (T : ℤ) (L : ℕ) (F A : ℕ → ℤ → LambdaField) : Prop :=
  ∃ C : LambdaField, ∀ m n : ℤ, (g : ℤ) ∣ m → (g : ℤ) ∣ n →
    (((h : ℤ) + m) % (p : ℤ) ≤ (L : ℤ) + T ∨ ((h : ℤ) + n) % (p : ℤ) ≤ (L : ℤ) + T) →
    pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) m n = C

/-- **The pair shift** (the strength of `pairConstant` that the one-ended argument consumes): for a
pulse `m` that is a multiple of `d_*` and a receiver `n ∈ gℤ`, one of `h + m`, `h + n` low, the
pair sum at `m, n` equals that at `0, n`. -/
def pairShift (lo : ℤ) (p g D h : ℕ) (T : ℤ) (L : ℕ) (F A : ℕ → ℤ → LambdaField) : Prop :=
  ∀ m n : ℤ, (D : ℤ) ∣ m → (g : ℤ) ∣ n →
    ((lo ≤ ((h : ℤ) + m) % (p : ℤ) ∧ ((h : ℤ) + m) % (p : ℤ) ≤ (L : ℤ) + T) ∨
      (lo ≤ ((h : ℤ) + n) % (p : ℤ) ∧ ((h : ℤ) + n) % (p : ℤ) ≤ (L : ℤ) + T)) →
    pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) m n =
      pairSum g L (remList p g h F) (fun a n => A a ((h : ℤ) + n)) 0 n

/-- The mean of the top red level vanishes on the class of `h`, from the reflection about `w + h`. -/
theorem mbar_zero_base (b : JointBase p q g D w h x T L U F) (hg : 0 < g)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) (n : ℤ) (hgn : (g : ℤ) ∣ n) :
    mbar p g (F 0) ((h : ℤ) + n) = 0 := by
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hper := b.Fper 0
  have hs : ∀ y : ℤ, F 0 (((w : ℤ) + h) - y) = - F 0 y := fun y =>
    b.Fskew 0 (Nat.zero_le _) _ _ (by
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

/-- Active shifts of the top red level are multiples of `d_*`. -/
theorem dvd_of_active_base (b : JointBase p q g D w h x T L U F) {n : ℕ} (hn0 : 0 < n)
    (hnp : n < p) (hqn : q ∣ n) (hF : F 0 ((h : ℤ) + n) ≠ 0) : D ∣ n := by
  classical
  have hg0 := b.hgen
  have : n ∈ insert p ((Finset.Ioo 0 p).filter fun n => q ∣ n ∧ F 0 ((h : ℤ) + n) ≠ 0) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioo]
    exact Or.inr ⟨⟨hn0, hnp⟩, hqn, hF⟩
  have := Finset.gcd_dvd (f := id) this
  rwa [hg0] at this

/-- `d_*` divides the least active shift. -/
theorem dvd_x_base (b : JointBase p q g D w h x T L U F) : D ∣ x :=
  dvd_of_active_base b b.hx (by have := b.hxh; omega) b.hθx.1 b.hθx.2

/-- **The list `A` of a test has period `D` on the class `y ≡ w (mod g)`**, from the pair
constancy, when `T ≢ w (mod g)`. -/
theorem period_classW (b : JointBase p q g D w h x T L U F)
    (Aper : ∀ (a : ℕ) (y : ℤ), A a (y + p) = A a y)
    (Ahigh : ∀ a : ℕ, 1 ≤ a → a ≤ L → ∀ y : ℤ, ¬ SimEnd g w (T + a) y → A a (y + D) = A a y)
    (lo : ℤ) (hlo : lo ≤ h) (hT : ¬ T ≡ (w : ℤ) [ZMOD g]) (hpair : pairShift lo p g D h T L F A) :
    ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD g] → A 0 (y + D) = A 0 y := by
  classical
  have hgD := b.hgD
  have hDp := b.hDp
  have hp0 := b.hp
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hDp hp0
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgD hDpos
  have hgp : g ∣ p := hgD.trans hDp
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 hgD).trans b.dvd_w_sub_h)
  have hgDZ : (g : ℤ) ∣ D := by exact_mod_cast hgD
  -- the data
  have hρ0 : ∀ n : ℤ, (g : ℤ) ∣ n → remList p g h F 0 n = F 0 ((h : ℤ) + n) := by
    intro n hn
    simp only [remList, mbar_zero_base b hg hhwg n hn, sub_zero]
  have hsupp : ∀ n : ℤ, (g : ℤ) ∣ n → remList p g h F 0 n ≠ 0 → (D : ℤ) ∣ n := by
    intro n hn hne
    rw [hρ0 n hn] at hne
    have hpZ : (0 : ℤ) < p := by exact_mod_cast hp0
    set n' : ℤ := n % (p : ℤ) with hn'
    have hnn : n' + (p : ℤ) * (n / (p : ℤ)) = n := Int.emod_add_mul_ediv n p
    have hn'0 : 0 ≤ n' := Int.emod_nonneg _ hpZ.ne'
    have hn'lt : n' < p := Int.emod_lt_of_pos _ hpZ
    have hDpZ : (D : ℤ) ∣ p := by exact_mod_cast hDp
    have hFn : F 0 ((h : ℤ) + n') = F 0 ((h : ℤ) + n) := by
      have := Domino.per_add_mul (b.Fper 0) ((h : ℤ) + n') (n / (p : ℤ))
      rw [show (h : ℤ) + n' + (n / (p : ℤ)) * p = h + n by linarith] at this
      exact this.symm
    by_cases h0 : n' = 0
    · rw [← hnn, h0, zero_add]; exact dvd_mul_of_dvd_left hDpZ _
    · have hn'pos : 0 < n' := lt_of_le_of_ne hn'0 (Ne.symm h0)
      obtain ⟨m', hm'⟩ := Int.eq_ofNat_of_zero_le hn'0
      have hqn : q ∣ m' := by
        have hq1 : (q : ℤ) ∣ n' := by
          have hqp : (q : ℤ) ∣ p := by exact_mod_cast b.hqg.trans hgp
          have hqn0 : (q : ℤ) ∣ n := (Int.natCast_dvd_natCast.2 b.hqg).trans hn
          rw [← hnn] at hqn0
          simpa using dvd_sub hqn0 (dvd_mul_of_dvd_left hqp (n / (p : ℤ)))
        rw [hm'] at hq1; exact_mod_cast hq1
      have hDm : D ∣ m' := by
        refine dvd_of_active_base b (by omega) (by omega) hqn ?_
        rw [← hm', hFn]; exact hne
      rw [← hnn, hm']
      exact dvd_add (by exact_mod_cast hDm) (dvd_mul_of_dvd_left hDpZ _)
  have hgen : (D : ℤ) ∈ AddSubgroup.closure (insert (p : ℤ)
      {n : ℤ | 0 < n ∧ n < p ∧ remList p g h F 0 n ≠ 0 ∧ (D : ℤ) ∣ n}) := by
    have hS := Domino.gcd_mem_closure
      (insert p ((Finset.Ioo 0 p).filter fun n => q ∣ n ∧ F 0 ((h : ℤ) + n) ≠ 0))
    have hg0 := b.hgen
    rw [hg0] at hS
    have hle : AddSubgroup.closure (((↑) : ℕ → ℤ) '' (((insert p ((Finset.Ioo 0 p).filter fun n =>
        q ∣ n ∧ F 0 ((h : ℤ) + n) ≠ 0)) : Finset ℕ) : Set ℕ)) ≤ AddSubgroup.closure (insert (p : ℤ)
        {n : ℤ | 0 < n ∧ n < p ∧ remList p g h F 0 n ≠ 0 ∧ (D : ℤ) ∣ n}) := by
      rw [AddSubgroup.closure_le]
      rintro z ⟨n, hn, rfl⟩
      apply AddSubgroup.subset_closure
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_Ioo] at hn
      rcases hn with rfl | ⟨⟨hn0, hnp⟩, hnq, hnF⟩
      · exact Or.inl rfl
      · right
        have hDn := dvd_of_active_base b hn0 hnp hnq hnF
        refine ⟨by exact_mod_cast hn0, by exact_mod_cast hnp, ?_, by exact_mod_cast hDn⟩
        have hgn : (g : ℤ) ∣ (n : ℤ) := by exact_mod_cast hgD.trans hDn
        rw [hρ0 n hgn]; exact hnF
    exact hle hS
  have hdata : PairData LambdaField p g D x h L lo ((L : ℤ) + T) (remList p g h F)
      (fun a n => A a ((h : ℤ) + n)) :=
    { hlo := hlo
      hg := hg
      hgD := hgD
      hDp := hDp
      hx0 := b.hx
      hxp := by have := b.hxh; omega
      hDx := dvd_x_base b
      hxh := by have := b.hxh; omega
      hxΛ := by have := b.hLℓ; push_cast at this; linarith
      hxne := by
        rw [hρ0 x ((Int.natCast_dvd_natCast.2 (hgD.trans (dvd_x_base b))))]; exact b.hθx.2
      hcper := fun y => by
        have := Aper 0 ((h : ℤ) + y)
        rw [show (h : ℤ) + (y + p) = (h + y) + p by ring]; exact this
      hhigh := fun a ha1 haL hga y hy => by
        have hgy : (g : ℤ) ∣ y := hy
        refine (by
          have := Ahigh a ha1 haL ((h : ℤ) + y) ?_
          · rw [show (h : ℤ) + (y + D) = (h + y) + D by ring]; exact this
          · rintro ⟨h1, h2⟩
            apply hT
            have hya : (T + a) ≡ (h : ℤ) + y [ZMOD g] := h2.symm
            have : (h : ℤ) + y ≡ w [ZMOD g] := hhwg.add (Int.modEq_zero_iff_dvd.2 hgy) |>.trans
              (by simp)
            have hga' : ((a : ℕ) : ℤ) ≡ 0 [ZMOD g] := Int.modEq_zero_iff_dvd.2 (by exact_mod_cast hga)
            have h3 : T + a ≡ T + 0 [ZMOD g] := (Int.ModEq.refl T).add hga'
            rw [add_zero] at h3
            exact h3.symm.trans (hya.trans this))
      hsupp := hsupp
      hgen := hgen
      hpair := hpair }
  intro y hy
  have hgn : (g : ℤ) ∣ y - h := by
    have : y ≡ h [ZMOD g] := hy.trans hhwg.symm
    exact (Int.modEq_iff_dvd.1 this.symm)
  have := hdata.period (y - h) hgn
  simp only [add_sub_cancel] at this
  rw [show y + D = (h : ℤ) + (y - h + D) by ring]
  exact this

end SkewRestorationClock.Joint
