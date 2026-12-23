/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/IncMid0.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.MidIncHighMain0
import SkewRestorationClock.Joint.XMidShift0
import SkewRestorationClock.Joint.IncBlue
import SkewRestorationClock.Joint.Cores

/-!
# `lem:joint-transfer`: the `S` test with the pulse zero (`JointMid0`)

* `jointIncrementVanishes_mid0`: `JointMid0 → JointIncrementVanishes`, with no side condition (the
  residue classes modulo `g` have the two low pulses `i_0, i_0 + g ∈ [0, 2g - 1]`).
* `JointMid0Core`: the period `d_*` of `A_{-T}` outside the simultaneous ends for `JointMid0` data.
* `JointMid0Pair`, `JointMid0Kappa`; `jointMid0Core_of_pair`, `jointMid0Pair_of_kappa`,
  `jointMid0Core_of_kappa`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}
  {Rhs : ℤ → ℤ → LambdaField}

theorem jointIncrementVanishes_mid0 [CharZero LambdaField]
    (d : JointMid0 p q g D w h x T L U F A Rhs) : JointIncrementVanishes p g w h T L F A := by
  have b := d.base
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos b.hDp b.hp
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD hDpos
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  intro i j hi hj
  have := JointMid0.increment_high d hg hhwg hi hj.1 hj.2
  unfold incE at this
  refine Eq.trans (Finset.sum_congr rfl fun a ha => ?_) this
  have haL : a < L + 1 := Finset.mem_range.1 ha
  simp only [Nat.sub_sub_self haL.le]

/-- The core of the `S` test for `JointMid0` data. -/
def JointMid0Core : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField) (Rhs : ℤ → ℤ → LambdaField),
    JointMid0 p q g D w h x T L U F A Rhs → ∀ y, ¬ SimEnd g w T y → A 0 (y + D) = A 0 y

/-- The pair shift of the `S` data with the pulse zero. -/
def JointMid0Pair : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField) (Rhs : ℤ → ℤ → LambdaField),
    JointMid0 p q g D w h x T L U F A Rhs → ¬ T ≡ (w : ℤ) [ZMOD g] → pairShift 0 p g D h T L F A

/-- `κ_0 = 0` for every `JointMid0` datum with `T ≢ w`. -/
def JointMid0Kappa : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField) (Rhs : ℤ → ℤ → LambdaField),
    JointMid0 p q g D w h x T L U F A Rhs → ¬ T ≡ (w : ℤ) [ZMOD g] →
      ∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0

theorem jointMid0Core_of_pair [CharZero LambdaField] (hP : JointMid0Pair) : JointMid0Core := by
  intro p q g D w h x T L U F A Rhs d y hy
  have hgD := d.base.hgD
  have hgDZ : (g : ℤ) ∣ D := by exact_mod_cast hgD
  refine period_of_private_classW (p := p) (A 0) 1 hgDZ ?_
    (period_private_of_base d.base d.Aper d.Ahigh (jointIncrementVanishes_mid0 d))
    (fun hTw y' hy' => period_classW d.base d.Aper d.Ahigh 0 (by positivity) hTw
      (hP p q g D w h x T L U F A Rhs d hTw) y' hy') y hy
  intro y' z hyz
  have := d.Asymm 0 y' z (by simpa using hyz)
  rw [this]; ring

theorem jointMid0Pair_of_kappa [CharZero LambdaField] (hκ : JointMid0Kappa) : JointMid0Pair := by
  intro p q g D w h x T L U F A Rhs d hT
  have b := d.base
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD (Nat.pos_of_dvd_of_pos b.hDp b.hp)
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  exact JointMid0.pairShift_of_kappa d hg hhwg hT (hκ p q g D w h x T L U F A Rhs d hT)

theorem jointMid0Core_of_kappa [CharZero LambdaField] (hκ : JointMid0Kappa) : JointMid0Core :=
  jointMid0Core_of_pair (jointMid0Pair_of_kappa hκ)

end SkewRestorationClock.Joint
