/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/JointCore.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.JointMotion
import SkewRestorationClock.Domino.SignedMiddle

/-!
# `lem:joint-transfer`: the abstract core

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`).  The proof tests the two lists `S = (C + C')/2` and `B₀` separately; both
tests are statements about lists on `ℤ` of period `p` and do not mention strips.

Lists (all `ℕ → ℤ → LambdaField`, index `a` the cost, argument the input):
* `F a = Z_{a-h}`, the red level of reach `h - a` (`Lv p red (h - a)`); `θ_n = F 0 (h + n)`;
* `A a = A_{-T-a}`, the level of reach `T + a` of the tested list (`S` or `B₀`).

`JointBase` collects what both tests use: the numerical bounds of `eq:transfer-bound`, the
regularity of `F a` at `g` for `a ≤ L` ("suppose `F_a` is regular at `g` for `0 ≤ a ≤ L`"), the
skewness (`eq:level-skew`) and the low zeros, and the active shifts (`x` the least positive active
row, `d_*` the gcd of `p` and the active shifts).
`JointBlue` adds the `B₀` test: skewness of `A`, period `d_*` of `A a` for `a ≥ 1` outside the
simultaneous `g`-ends ("those higher reaches ... period `d_*`", the induction), and the coefficient
identity `eq:triple` at `τ = -h - T`, a sum of `𝒴(F a, A a)` with zero right side.
`JointMid` adds the `S` test: reflection with positive sign, and the midpoint expression
`eq:midpoint` equal to a right side `Rhs i j` (the differentiated red entry, independent of the lift
of `j` under `j ↦ j + g` off the simultaneous classes).
`JointBlueCore`, `JointMidCore`: in each test, `A 0 = A_{-T}` has period `d_*` outside the
simultaneous `g`-ends.  Both are named inputs here.

Sorry-free; the two core statements are not proved here.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- The simultaneous `g`-end of reach `t`: input `≡ w`, output `≡ 0`, that is `y ≡ w` and `y ≡ t`
modulo `g`. -/
def SimEnd (g w : ℕ) (t y : ℤ) : Prop := y ≡ (w : ℤ) [ZMOD g] ∧ y ≡ t [ZMOD g]

/-- **What both tests of `lem:joint-transfer` use.** -/
structure JointBase (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F : ℕ → ℤ → LambdaField) : Prop where
  hp : 0 < p
  hq : 2 < q
  hqg : q ∣ g
  hgD : g ∣ D
  hDp : D ∣ p
  hqD : q < D
  hwp : w < p
  hhw : (h : ℤ) ≡ w [ZMOD q]
  hx : 0 < x
  hxh : x + h < p
  hL : (L : ℤ) ≤ (p : ℤ) + w + 1 + h
  hTD : 1 - (D : ℤ) ≤ T
  hLU : (U : ℤ) ≤ L + T
  hLℓ : ((h + x : ℕ) : ℤ) ≤ L + T
  hLg : 2 * (g : ℤ) - 1 ≤ L + T
  Fper : ∀ (a : ℕ) (y : ℤ), F a (y + p) = F a y
  Freg : ∀ a : ℕ, a ≤ L → ∀ y, ¬ SimEnd g w ((h : ℤ) - a) y → F a (y + g) = F a y
  Fskew : ∀ a : ℕ, a ≤ L → ∀ y z : ℤ, y + z ≡ (w : ℤ) + ((h : ℤ) - a) [ZMOD p] → F a y = - F a z
  Flow : ∀ (a : ℕ) (y : ℤ), y % (p : ℤ) < (h : ℤ) - a → F a y = 0
  hθx : q ∣ x ∧ F 0 (h + x) ≠ 0
  hθmin : ∀ n : ℕ, 0 < n → n < x → q ∣ n → F 0 (h + n) = 0
  hshift : ∀ n : ℕ, 0 < n → n < p → q ∣ n → F 0 (h + n) ≠ 0 → n + h < p
  hgen : (open Classical in
    (insert p ((Finset.Ioo 0 p).filter fun n => q ∣ n ∧ F 0 (h + n) ≠ 0)).gcd id) = D

/-- **The `B₀` test.**  `A a = (B₀)_{-T-a}`. -/
structure JointBlue (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField) : Prop where
  base : JointBase p q g D w h x T L U F
  Aper : ∀ (a : ℕ) (y : ℤ), A a (y + p) = A a y
  Alow : ∀ (a : ℕ) (y : ℤ), y % (p : ℤ) < T + a → A a y = 0
  Avan : ∀ a : ℕ, (U : ℤ) - T < a → ∀ y : ℤ, A a y = 0
  Askew : ∀ (a : ℕ) (y z : ℤ), y + z ≡ (w : ℤ) + (T + a) [ZMOD p] → A a y = - A a z
  Ahigh : ∀ a : ℕ, 1 ≤ a → a ≤ L → ∀ y : ℤ, ¬ SimEnd g w (T + a) y → A a (y + D) = A a y
  Aeq : ∀ i j k : ℤ, 0 ≤ i → i ≤ L + T → i < p → i + j + k ≡ (w : ℤ) + h + T [ZMOD p] →
    ∑ a ∈ Finset.range (L + 1), ysymZ (F a) (A a) i j k = 0

/-- **The `S` test.**  `A a = S_{-T-a}`, `S = (C + C')/2`; `Rhs i j` is the differentiated red entry
at the pulse `i`, input `j`. -/
structure JointMid (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField)
    (Rhs : ℤ → ℤ → LambdaField) : Prop where
  base : JointBase p q g D w h x T L U F
  Aper : ∀ (a : ℕ) (y : ℤ), A a (y + p) = A a y
  Alow : ∀ (a : ℕ) (y : ℤ), y % (p : ℤ) < T + a → A a y = 0
  Avan : ∀ a : ℕ, (U : ℤ) - T < a → ∀ y : ℤ, A a y = 0
  Asymm : ∀ (a : ℕ) (y z : ℤ), y + z ≡ (w : ℤ) + (T + a) [ZMOD p] → A a y = A a z
  Ahigh : ∀ a : ℕ, 1 ≤ a → a ≤ L → ∀ y : ℤ, ¬ SimEnd g w (T + a) y → A a (y + D) = A a y
  Rper : ∀ i j, Rhs i (j + p) = Rhs i j
  Rreg : ∀ i j, 1 ≤ i → i ≤ L + T → ¬ (j ≡ (w : ℤ) [ZMOD g] ∧ T ≡ (w : ℤ) [ZMOD g]) →
    ¬ (j ≡ (w : ℤ) [ZMOD g] ∧ j + i - h - T ≡ 0 [ZMOD g]) → Rhs i (j + g) = Rhs i j
  Aeq : ∀ i j k : ℤ, 1 ≤ i → i ≤ L + T → i < p → i + j + k ≡ (w : ℤ) + h + T [ZMOD p] →
    ∑ a ∈ Finset.range (L + 1),
      (F a i * (A a j - A a k) + F a j * (A a i - A a k) - F a k * (A a i - A a j)) = Rhs i j

/-- **The core of the `B₀` test**: `A_{-T}` has period `d_*` outside the simultaneous `g`-ends. -/
def JointBlueCore : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField),
    JointBlue p q g D w h x T L U F A → ∀ y, ¬ SimEnd g w T y → A 0 (y + D) = A 0 y

/-- **The core of the `S` test.** -/
def JointMidCore : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField) (Rhs : ℤ → ℤ → LambdaField),
    JointMid p q g D w h x T L U F A Rhs → ∀ y, ¬ SimEnd g w T y → A 0 (y + D) = A 0 y

end SkewRestorationClock.Domino
