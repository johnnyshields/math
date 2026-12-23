/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/JointPrivate.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.JointBluePrivate
import SkewRestorationClock.Domino.JointInterface
import SkewRestorationClock.Domino.JointAssemble
import SkewRestorationClock.Proper.RedGridded
import SkewRestorationClock.Proper.RedMeanLists
import SkewRestorationClock.Domino.LeadBridge7

/-!
# `lem:joint-transfer`: the cores of the two tests from the gridded increment

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, proof): "For low `i`, summing over the partner fiber gives `E(i,j) = 0` ...
Summing `eq:joint-increment` on each active orbit yields period `d_*` for the two-private entries ...
Reflection supplies the opposite one-ended class."

* `jointPrivate_gen`: for either test, from `JointIncrementVanishes` (`Domino.JointBluePrivate`), the
  period `D` of the higher reaches and `h ≡ w (mod g)`, `A_0` has period `D` at every two-private
  class (the same argument as `JointBlue.period_private`, stated for the fields shared by the two
  tests);
* `JointOneEnded`, `JointOneEndedMid`: period `D` at the classes `y ≡ w`, `y ≢ T` (the `V`, `V_*`
  paragraph), named inputs for the `B₀` and the `S` test;
* `jointBlueCore_of_inputs`, `jointMidCore_of_inputs`: the cores from the increment and the one-ended
  classes; the classes `y ≡ T`, `y ≢ w` follow by the reflection of `A_0` (odd for `B₀`, even for
  `S`);
* `lemJointTransfer_of_inputs`: `LemJointTransfer` from `ThmPitch`, `JointMidRead` and these inputs.

The `S` test has the same increment `Σ_a R_a(i)(A_a(j) - A_a(j + i - h + a))` as the `B₀` test
(reflection of `k` gives `A_a(k) = A_a(j + i - h + a)` with the positive sign), so
`JointMidIncrementVanishes` is the same statement as `JointIncrementVanishes`.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewGluing SkewRestorationClock.Operators PowerSeries SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

/-- **The gridded increment of the `S` test**: the same statement as for `B₀`. -/
abbrev JointMidIncrementVanishes (p g w h : ℕ) (T : ℤ) (L : ℕ) (F A : ℕ → ℤ → LambdaField) :
    Prop := JointIncrementVanishes p g w h T L F A

/-- The classes `y ≡ w`, `y ≢ T` (gridded input, private output), `B₀` test. -/
def JointOneEnded : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField),
    JointBlue p q g D w h x T L U F A → (h : ℤ) ≡ w [ZMOD g] →
      JointIncrementVanishes p g w h T L F A →
      ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD g] → ¬ y ≡ T [ZMOD g] → A 0 (y + D) = A 0 y

/-- The classes `y ≡ w`, `y ≢ T`, `S` test. -/
def JointOneEndedMid : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField) (Rhs : ℤ → ℤ → LambdaField),
    JointMid p q g D w h x T L U F A Rhs → (h : ℤ) ≡ w [ZMOD g] →
      JointIncrementVanishes p g w h T L F A →
      ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD g] → ¬ y ≡ T [ZMOD g] → A 0 (y + D) = A 0 y

/-- The mean of a skew list over a self-reflected class vanishes. -/
theorem mbar_zero_of_selfrefl {K : Type*} [Field K] [CharZero K] {p q : ℕ} (hq : 0 < q)
    (hqp : q ∣ p) {f : ℤ → K} (hf : ∀ x, f (x + p) = f x) {c : ℤ} (hs : ∀ y, f (c - y) = -f y)
    {i : ℤ} (hi : c - i ≡ i [ZMOD q]) : mbar p q f i = 0 := by
  have h1 := mbar_skew hq hqp hf hs i
  have h2 : mbar p q f (c - i) = mbar p q f i :=
    per_eq_of_modEq (mbar_periodic hq hqp hf) hi
  rw [h2] at h1
  have : (2 : K) * mbar p q f i = 0 := by linear_combination h1
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

theorem jointPrivate_gen (hb : JointBase p q g D w h x T L U F)
    (hAper : ∀ (a : ℕ) (y : ℤ), A a (y + p) = A a y)
    (hAhigh : ∀ a : ℕ, 1 ≤ a → a ≤ L → ∀ y : ℤ, ¬ SimEnd g w (T + a) y → A a (y + D) = A a y)
    (hg0 : 0 < g) (hhwg : (h : ℤ) ≡ w [ZMOD g]) (hBI : JointIncrementVanishes p g w h T L F A)
    {y : ℤ}
    (hy1 : ¬ y ≡ (w : ℤ) [ZMOD g]) (hy2 : ¬ y ≡ T [ZMOD g]) : A 0 (y + D) = A 0 y := by
  classical
  have hp0 := hb.hp
  have hgD := hb.hgD
  have hDp := hb.hDp
  have hgDZ : (g : ℤ) ∣ D := by exact_mod_cast hgD
  have hgpZ : (g : ℤ) ∣ p := by exact_mod_cast hgD.trans hDp
  set R : ℕ → ℤ → LambdaField := fun a y => F a y - mbar p g (F a) y with hR
  set G : ℕ → ℤ → LambdaField := fun c => A (L + 1 - c) with hG
  set Priv : ℤ → Prop := fun y => ¬ y ≡ (w : ℤ) [ZMOD g] ∧ ¬ y ≡ T [ZMOD g] with hPrivdef
  have hPriv : ∀ j m : ℤ, (g : ℤ) ∣ m → (Priv (j + m) ↔ Priv j) := by
    intro j m hm
    have hm' : j + m ≡ j [ZMOD g] :=
      Int.modEq_iff_dvd.2 (by rw [show j - (j + m) = -m by ring]; exact dvd_neg.2 hm)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (hm'.trans h), fun h => h2 (hm'.trans h)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (hm'.symm.trans h), fun h => h2 (hm'.symm.trans h)⟩
  have hBI' : BlueIncrementVanishes g (L + 1) (w : ℤ) (h : ℤ) R G Priv := hBI
  -- the mean of F_0 vanishes on the class of h + n, g ∣ n
  have hmbar0 : ∀ n : ℤ, (g : ℤ) ∣ n → mbar p g (F 0) ((h : ℤ) + n) = 0 := by
    intro n hn
    refine mbar_zero_of_selfrefl hg0 (hgD.trans hDp) (hb.Fper 0) (c := (w : ℤ) + h) ?_ ?_
    · intro y
      exact hb.Fskew 0 (by omega) ((w : ℤ) + h - y) y (by
        rw [show (w : ℤ) + h - y + y = (w : ℤ) + ((h : ℤ) - ((0 : ℕ) : ℤ)) by push_cast; ring])
    · refine Int.modEq_iff_dvd.2 ?_
      have d1 := Int.modEq_iff_dvd.1 hhwg
      have e : (h : ℤ) + n - ((w : ℤ) + h - ((h : ℤ) + n)) = (h - w) + 2 * n := by ring
      rw [e]
      have d2 : (g : ℤ) ∣ (h : ℤ) - w := by
        have := dvd_neg.2 d1
        rwa [neg_sub] at this
      exact d2.add (hn.mul_left 2)
  have hgen : (D : ℤ) ∈ AddSubgroup.closure
      (insert (p : ℤ) {n : ℤ | 0 < n ∧ n < p ∧ R 0 ((h : ℤ) + n) ≠ 0 ∧ (D : ℤ) ∣ n}) := by
    set S : Finset ℕ := insert p ((Finset.Ioo 0 p).filter fun n => q ∣ n ∧ F 0 (h + n) ≠ 0) with hS
    have hmem := gcd_mem_closure S
    rw [hS, hb.hgen] at hmem
    have hle : AddSubgroup.closure (((↑) : ℕ → ℤ) '' ((S : Finset ℕ) : Set ℕ)) ≤
        AddSubgroup.closure (insert (p : ℤ) {n : ℤ | 0 < n ∧ n < p ∧
          R 0 ((h : ℤ) + n) ≠ 0 ∧ (D : ℤ) ∣ n}) := by
      rw [AddSubgroup.closure_le]
      rintro z ⟨n, hn, rfl⟩
      apply AddSubgroup.subset_closure
      have hnS : n ∈ S := hn
      have hDn : D ∣ n := by
        have := Finset.gcd_dvd (f := id) hnS
        rw [hS] at this
        rw [← hb.hgen]; exact this
      rw [hS] at hn
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_Ioo] at hn
      rcases hn with rfl | ⟨⟨hn0, hnp⟩, hnq, hnθ⟩
      · exact Or.inl rfl
      · right
        have hgn : (g : ℤ) ∣ (n : ℤ) := by exact_mod_cast hgD.trans hDn
        refine ⟨by exact_mod_cast hn0, by exact_mod_cast hnp, ?_, by exact_mod_cast hDn⟩
        simp only [hR, hmbar0 n hgn, sub_zero]
        exact_mod_cast hnθ
    exact hle hmem
  have hGlow : ∀ c, 0 < c → c < L + 1 → g ∣ (L + 1) - c → ∀ j, Priv j →
      G c (j + D) = G c j := by
    intro c hc0 hcA _ j hj
    simp only [hG]
    exact hAhigh (L + 1 - c) (by omega) (by omega) j (fun hs => hj.1 hs.1)
  have hmain := G_period_of_blueIncrement (p := p) (q := g) (d := D) (A := L + 1)
    (Nat.succ_pos L) hp0 (w : ℤ) (h : ℤ) hhwg R G Priv hPriv (fun x => by simp only [hG, Nat.sub_self]; exact hAper 0 x)
    hGlow (fun n => R 0 ((h : ℤ) + n)) (fun n => rfl) hgDZ hgpZ
    (fun n _ _ _ hdn => hgDZ.trans hdn) hBI' hgen (j := y) ⟨hy1, hy2⟩
  simpa [hG] using hmain

/-- **The reflection of `A_0` moves the class `y ≡ T` to the class `y ≡ w`.** -/
theorem jointCore_of_gen {σ : LambdaField} (hg0 : 0 < g) (hgD : g ∣ D)
    (hrefl : ∀ y z : ℤ, y + z ≡ (w : ℤ) + (T + ((0 : ℕ) : ℤ)) [ZMOD p] → A 0 y = σ * A 0 z)
    (hpriv : ∀ y : ℤ, ¬ y ≡ (w : ℤ) [ZMOD g] → ¬ y ≡ T [ZMOD g] → A 0 (y + D) = A 0 y)
    (hone : ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD g] → ¬ y ≡ T [ZMOD g] → A 0 (y + D) = A 0 y)
    (y : ℤ) (hy : ¬ SimEnd g w T y) : A 0 (y + D) = A 0 y := by
  have hgDZ : (g : ℤ) ∣ D := by exact_mod_cast hgD
  by_cases hyw : y ≡ (w : ℤ) [ZMOD g]
  · exact hone y hyw (fun h' => hy ⟨hyw, h'⟩)
  · by_cases hyT : y ≡ T [ZMOD g]
    · set z : ℤ := (w : ℤ) + T - y with hz
      have hzw : z ≡ (w : ℤ) [ZMOD g] := by
        refine Int.modEq_iff_dvd.2 ?_
        rw [show (w : ℤ) - z = y - T by rw [hz]; ring]
        exact Int.modEq_iff_dvd.1 hyT.symm
      have hzT : ¬ z ≡ T [ZMOD g] := by
        intro h'
        apply hyw
        have := ((Int.ModEq.refl ((w : ℤ) + T)).sub h')
        rw [show (w : ℤ) + T - z = y by rw [hz]; ring, show (w : ℤ) + T - T = w by ring] at this
        exact this
      have hzD : z - D ≡ (w : ℤ) [ZMOD g] := by
        refine Int.ModEq.trans ?_ hzw
        exact Int.modEq_iff_dvd.2 (by rw [show z - (z - D) = D by ring]; exact hgDZ)
      have hzDT : ¬ z - D ≡ T [ZMOD g] := fun h' => hzT
        ((Int.modEq_iff_dvd.2 (by
          rw [show z - D - z = -(D : ℤ) by ring]; exact dvd_neg.2 hgDZ)).trans h')
      have h1 := hone (z - D) hzD hzDT
      have h2 := hrefl y z (by
        rw [show y + z = (w : ℤ) + (T + ((0 : ℕ) : ℤ)) by rw [hz]; push_cast; ring])
      have h3 := hrefl (y + D) (z - D) (by
        rw [show y + D + (z - D) = (w : ℤ) + (T + ((0 : ℕ) : ℤ)) by rw [hz]; push_cast; ring])
      rw [show z - D + D = z by ring] at h1
      rw [h3, h2, ← h1]
    · exact hpriv y hyw hyT

/-- **`JointBlueCore` from the increment and the one-ended classes.** -/
theorem jointBlueCore_of_inputs
    (hInc : ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField),
      JointBlue p q g D w h x T L U F A → JointIncrementVanishes p g w h T L F A)
    (hOne : JointOneEnded) : JointBlueCore := by
  intro p q g D w h x T L U F A d y hy
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos (d.base.hgD.trans d.base.hDp) d.base.hp
  have hhw : (h : ℤ) ≡ w [ZMOD g] := Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 d.base.hgD).trans
    d.base.dvd_w_sub_h)
  have hI := hInc p q g D w h x T L U F A d
  refine jointCore_of_gen (p := p) hg0 d.base.hgD (σ := -1) (fun y z hyz => ?_)
    (fun y h1 h2 => jointPrivate_gen d.base d.Aper d.Ahigh hg0 hhw hI h1 h2)
    (fun y h1 h2 => hOne p q g D w h x T L U F A d hhw hI y h1 h2) y hy
  rw [d.Askew 0 y z hyz]; ring

/-- **`JointMidCore` from the increment and the one-ended classes.** -/
theorem jointMidCore_of_inputs
    (hInc : ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField)
      (Rhs : ℤ → ℤ → LambdaField),
      JointMid p q g D w h x T L U F A Rhs → JointIncrementVanishes p g w h T L F A)
    (hOne : JointOneEndedMid) : JointMidCore := by
  intro p q g D w h x T L U F A Rhs d y hy
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos (d.base.hgD.trans d.base.hDp) d.base.hp
  have hhw : (h : ℤ) ≡ w [ZMOD g] := Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 d.base.hgD).trans
    d.base.dvd_w_sub_h)
  have hI := hInc p q g D w h x T L U F A Rhs d
  refine jointCore_of_gen (p := p) hg0 d.base.hgD (σ := 1) (fun y z hyz => ?_)
    (fun y h1 h2 => jointPrivate_gen d.base d.Aper d.Ahigh hg0 hhw hI h1 h2)
    (fun y h1 h2 => hOne p q g D w h x T L U F A Rhs d hhw hI y h1 h2) y hy
  rw [d.Asymm 0 y z hyz]; ring

/-- **`LemJointTransfer` from `ThmPitch`, the context side of the `S` test, the increments and the
one-ended classes of the two tests.** -/
theorem lemJointTransfer_of_inputs (hThm : ThmPitch) (hMr : JointMidRead)
    (hIncB : ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField),
      JointBlue p q g D w h x T L U F A → JointIncrementVanishes p g w h T L F A)
    (hIncS : ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField)
      (Rhs : ℤ → ℤ → LambdaField),
      JointMid p q g D w h x T L U F A Rhs → JointMidIncrementVanishes p g w h T L F A)
    (hOneB : JointOneEnded) (hOneS : JointOneEndedMid) : LemJointTransfer :=
  lemJointTransfer_of_step (jointStep_of_cores hThm (jointBlueCore_of_inputs hIncB hOneB) hMr
    (jointMidCore_of_inputs hIncS hOneS))

end SkewRestorationClock.Proper
