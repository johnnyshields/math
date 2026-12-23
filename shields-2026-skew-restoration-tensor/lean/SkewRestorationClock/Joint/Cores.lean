/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/Cores.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.ClassW
import SkewRestorationClock.Domino.JointMidData

/-!
# `lem:joint-transfer`: the two cores from their named inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`): the abstract periodic-list argument for the tests of `B₀` and `S`.

Each test has two named inputs, both sentences of the proof:
* `JointBlueIncrement`, `JointMidIncrement`: the vanishing of the gridded increment
  (`eq:joint-increment`; `JointIncrementVanishes`), which gives the period `d_*` at the private
  ends (`period_private_of_base`, via `Proper.G_period_of_active`);
* `JointBluePair`, `JointMidPair`: the pair shift (`eq:joint-pair`, `pairShift`, implied by `pairConstant`), used only
  when `T ≢ w (mod g)`, which gives the period on the class `y ≡ w` (`period_classW`) and, by
  reflection, on `y ≡ T`.

`jointBlueCore_of_inputs : JointBlueIncrement → JointBluePair → JointBlueCore` and
`jointMidCore_of_inputs : JointMidIncrement → JointMidPair → JointMidCore`.

Sorry-free; conditional on the four named inputs.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

/-- **Period `d_*` at the private ends**, from the vanishing gridded increment; for either test,
since only the periodicity of `A` and the higher periods are used. -/
theorem period_private_of_base (b : JointBase p q g D w h x T L U F)
    (Aper : ∀ (a : ℕ) (y : ℤ), A a (y + p) = A a y)
    (Ahigh : ∀ a : ℕ, 1 ≤ a → a ≤ L → ∀ y : ℤ, ¬ SimEnd g w (T + a) y → A a (y + D) = A a y)
    (hInc : JointIncrementVanishes p g w h T L F A) :
    ∀ j : ℤ, ¬ j ≡ (w : ℤ) [ZMOD g] → ¬ j ≡ T [ZMOD g] → A 0 (j + D) = A 0 j := by
  intro j hj1 hj2
  have hgD := b.hgD
  have hDp := b.hDp
  have hgp : g ∣ p := hgD.trans hDp
  have hp0 := b.hp
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hDp hp0
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgD hDpos
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 hgD).trans b.dvd_w_sub_h)
  set R : ℕ → ℤ → LambdaField := fun a y => F a y - mbar p g (F a) y with hR
  have hgen' : (D : ℤ) ∈ AddSubgroup.closure (insert (p : ℤ)
      {n : ℤ | 0 < n ∧ n < p ∧ R 0 ((h : ℤ) + n) ≠ 0 ∧ (D : ℤ) ∣ n}) := by
    classical
    have hS := gcd_mem_closure
      (insert p ((Finset.Ioo 0 p).filter fun n => q ∣ n ∧ F 0 ((h : ℤ) + n) ≠ 0))
    have hg0 := b.hgen
    rw [hg0] at hS
    have hle : AddSubgroup.closure (((↑) : ℕ → ℤ) '' (((insert p ((Finset.Ioo 0 p).filter fun n =>
        q ∣ n ∧ F 0 ((h : ℤ) + n) ≠ 0)) : Finset ℕ) : Set ℕ)) ≤ AddSubgroup.closure (insert (p : ℤ)
        {n : ℤ | 0 < n ∧ n < p ∧ R 0 ((h : ℤ) + n) ≠ 0 ∧ (D : ℤ) ∣ n}) := by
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
        have hm := mbar_zero_base b hg hhwg (n : ℤ) hgn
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
    exact Ahigh (L + 1 - c) (by omega) (by omega) j (fun hs => hj.1 hs.1)
  have hres := G_period_of_blueIncrement (K := LambdaField) (p := p) (q := g) (d := D) (A := L + 1)
    (by omega) hp0 (w : ℤ) (h : ℤ) hhwg R (fun c y => A (L + 1 - c) y)
    (fun j : ℤ => ¬ j ≡ (w : ℤ) [ZMOD g] ∧ ¬ j ≡ T [ZMOD g]) hPriv
    (fun x => by simpa using Aper 0 x) hGlow (fun n => R 0 ((h : ℤ) + n)) (fun n => rfl)
    (by exact_mod_cast hgD) (by exact_mod_cast hgp)
    (fun n _ _ _ hDn => (Int.natCast_dvd_natCast.2 hgD).trans hDn) hInc hgen' (j := j) ⟨hj1, hj2⟩
  simpa using hres

/-- **The vanishing gridded increment** for the `B₀` test (`eq:joint-increment`), named input. -/
def JointBlueIncrement : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField),
    JointBlue p q g D w h x T L U F A → JointIncrementVanishes p g w h T L F A

/-- **The pair constancy** for the `B₀` test when `T ≢ w (mod g)` (`eq:joint-pair`), named input. -/
def JointBluePair : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField),
    JointBlue p q g D w h x T L U F A → ¬ T ≡ (w : ℤ) [ZMOD g] → pairShift 0 p g D h T L F A

/-- **The vanishing gridded increment** for the `S` test, named input. -/
def JointMidIncrement : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField) (Rhs : ℤ → ℤ → LambdaField),
    JointMid p q g D w h x T L U F A Rhs → JointIncrementVanishes p g w h T L F A

/-- **The pair constancy** for the `S` test when `T ≢ w (mod g)`, named input. -/
def JointMidPair : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField) (Rhs : ℤ → ℤ → LambdaField),
    JointMid p q g D w h x T L U F A Rhs → ¬ T ≡ (w : ℤ) [ZMOD g] →
      pairShift (min 1 (h : ℤ)) p g D h T L F A

/-- **The core of the `B₀` test** from the two named inputs. -/
theorem jointBlueCore_of_inputs (hI : JointBlueIncrement) (hP : JointBluePair) : JointBlueCore := by
  intro p q g D w h x T L U F A d y hy
  have hgD := d.base.hgD
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos d.base.hDp d.base.hp
  have hgDZ : (g : ℤ) ∣ D := by exact_mod_cast hgD
  refine period_of_private_classW (p := p) (A 0) (-1) hgDZ ?_
    (period_private_of_base d.base d.Aper d.Ahigh (hI p q g D w h x T L U F A d))
    (fun hTw y' hy' => period_classW d.base d.Aper d.Ahigh 0 (by positivity) hTw
      (hP p q g D w h x T L U F A d hTw) y' hy') y hy
  intro y' z hyz
  have := d.Askew 0 y' z (by simpa using hyz)
  rw [this]; ring

/-- **The core of the `S` test** from the two named inputs. -/
theorem jointMidCore_of_inputs (hI : JointMidIncrement) (hP : JointMidPair) : JointMidCore := by
  intro p q g D w h x T L U F A Rhs d y hy
  have hgD := d.base.hgD
  have hgDZ : (g : ℤ) ∣ D := by exact_mod_cast hgD
  refine period_of_private_classW (p := p) (A 0) 1 hgDZ ?_
    (period_private_of_base d.base d.Aper d.Ahigh (hI p q g D w h x T L U F A Rhs d))
    (fun hTw y' hy' => period_classW d.base d.Aper d.Ahigh (min 1 (h : ℤ)) (min_le_right _ _) hTw
      (hP p q g D w h x T L U F A Rhs d hTw) y' hy') y hy
  intro y' z hyz
  have := d.Asymm 0 y' z (by simpa using hyz)
  rw [this]; ring

end SkewRestorationClock.Joint
