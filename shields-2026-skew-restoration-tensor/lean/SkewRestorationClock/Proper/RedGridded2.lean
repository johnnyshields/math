/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedGridded2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedGridded
import SkewRestorationClock.Proper.RedStep1

/-!
# `lem:red-supply`: the red level `F_A` is `q`-periodic at every input

Formalizes `shields-2026-skew-restoration-clock.tex`, «Active shifts in a proper subgroup»
(`lem:red-supply`, proof): "The gridded combination is now independent of its lift with private
partners.  The same equal-omission and frequency tests give constancy of `F_A` there unless `q ∣ A`.
Reflection supplies the class `h - A` if distinct, leaving only the permitted simultaneous
exception."

`red_F_periodic_all`: from the actual three-combination identity at the low triples with private first
and third entries (middle entry arbitrary), the vanishing blue increment (`BlueIncrementVanishes`) and
the structure of the lists, `F_A(x + q) = F_A(x)` for every `x` with `q ∤ cβ - (S - x)`, gridded `x`
included.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewRestorationClock.Domino

variable {K : Type*} [Field K]

/-- **The three-combination identity in bar form at triples with private first and third entries.** -/
theorem bar_triple {p q A : ℕ} (hqp : q ∣ p) (w h b : ℤ) (hhw : h ≡ w [ZMOD q]) (F β : ℤ → K)
    (Fb R G : ℕ → ℤ → K) (hG : ∀ c x, G c (x + p) = G c x)
    (hGskew : ∀ c y, G c (w + b - c - y) = -G c y)
    (hRw : ∀ a < A, ∀ y, ¬ y ≡ w [ZMOD q] → R a y = 0)
    (hRq : ∀ a < A, ¬ q ∣ a → ∀ y, R a y = 0) {Λ : ℤ}
    (hBI : BlueIncrementVanishes q A w h R G
      (fun y => ¬ y ≡ w [ZMOD q] ∧ ¬ (y + ((A : ℤ) - b) ≡ 0 [ZMOD q])))
    (hact : ∀ i j k : ℤ, i + j + k ≡ (w + h + b - A) [ZMOD p] → ¬ i ≡ w [ZMOD q] →
      ¬ k ≡ w [ZMOD q] → (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      (F i * (β j + β k) + F j * (β i + β k) + F k * (β i + β j)) +
        ∑ a ∈ Finset.range A, ysymZ (fun y => Fb a y + R a y) (G (A - a)) i j k = 0) :
    ∀ i j k : ℤ, i + j + k ≡ (w + h + b - A) [ZMOD p] → ¬ i ≡ w [ZMOD q] →
      True → ¬ k ≡ w [ZMOD q] → (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      (F i * (β j + β k) + ∑ a ∈ Finset.range A, G (A - a) i * (Fb a j + Fb a k)) +
        (F j * (β i + β k) + ∑ a ∈ Finset.range A, G (A - a) j * (Fb a i + Fb a k)) +
        (F k * (β i + β j) + ∑ a ∈ Finset.range A, G (A - a) k * (Fb a i + Fb a j)) = 0 := by
  classical
  have hqpZ : (q : ℤ) ∣ p := by exact_mod_cast hqp
  intro i j k hsum hi _ hk hlow
  -- the partners are private at both ends
  have hsumq : i + j + k ≡ (w + h + b - A) [ZMOD q] := hsum.of_dvd hqpZ
  have hPi : j ≡ w [ZMOD q] → ¬ i ≡ w [ZMOD q] ∧ ¬ (i + ((A : ℤ) - b) ≡ 0 [ZMOD q]) := by
    intro hj
    refine ⟨hi, fun h0 => hk ?_⟩
    have d1 := Int.modEq_iff_dvd.1 hsumq
    have d2 := Int.modEq_iff_dvd.1 hj
    have d3 := Int.modEq_iff_dvd.1 h0
    have d4 := Int.modEq_iff_dvd.1 hhw
    refine Int.modEq_iff_dvd.2 ?_
    have e : w - k = ((w + h + b - A) - (i + j + k)) + (-(0 - (i + (A - b)))) + (-(w - j)) + (w - h) := by
      ring
    rw [e]
    exact ((d1.add (dvd_neg.2 d3)).add (dvd_neg.2 d2)).add d4
  have hrefl : ∀ a < A, q ∣ a → G (A - a) k = -G (A - a) (i + j - h + a) := by
    intro a ha _
    have h1 := hGskew (A - a) k
    have h2 : G (A - a) (w + b - ((A - a : ℕ) : ℤ) - k) = G (A - a) (i + j - h + a) := by
      refine per_eq_of_modEq (F := G (A - a)) (c := p) (fun x => hG _ x) ?_
      refine Int.modEq_iff_dvd.2 ?_
      have hd := Int.modEq_iff_dvd.1 hsum
      have e : i + j - h + a - (w + b - ((A - a : ℕ) : ℤ) - k) =
          -((w + h + b - A) - (i + j + k)) := by
        rw [Nat.cast_sub ha.le]; ring
      rw [e]
      exact (dvd_neg).2 hd
    rw [h2] at h1
    linear_combination h1
  exact bar_identity_of_actual F β Fb R G _ hRw hRq hBI hi hk hPi hrefl (hact i j k hsum hi hk hlow)


/-- **`F_A` is `q`-periodic at every input outside the reflected simultaneous class.** -/
theorem red_F_periodic_all [CharZero K] {p q A : ℕ} (hp0 : 0 < p) (hq : 0 < q) (hqp : q ∣ p)
    [NeZero q] (w h b : ℤ) (hhw : h ≡ w [ZMOD q]) (F β : ℤ → K) (Fb R G : ℕ → ℤ → K)
    (hF : ∀ x, F (x + p) = F x) (hG : ∀ c x, G c (x + p) = G c x)
    (hGskew : ∀ c y, G c (w + b - c - y) = -G c y)
    (hβ : ∀ x, β (x + q) = β x) (hβsum : ∑ d ∈ Finset.range q, β d = 0)
    (hβs : ∀ y, β (w + b - y) = -β y)
    (hβleast : ∀ t : ℤ, (∀ y, β (y + t) = β y) → (q : ℤ) ∣ t)
    (hFb : ∀ a x, Fb a (x + q) = Fb a x) (hFbsum : ∀ a, ∑ d ∈ Finset.range q, Fb a d = 0)
    (hFbs : ∀ a y, Fb a (w + h - a - y) = -Fb a y)
    (horth : ∀ a ∈ Finset.range A, cv (zl q β) (zl q (Fb a)) = 0)
    (hRw : ∀ a < A, ∀ y, ¬ y ≡ w [ZMOD q] → R a y = 0)
    (hRq : ∀ a < A, ¬ q ∣ a → ∀ y, R a y = 0)
    {Λ : ℤ} (hΛ : 2 * (q : ℤ) ≤ Λ + 1)
    (hBI : BlueIncrementVanishes q A w h R G
      (fun y => ¬ y ≡ w [ZMOD q] ∧ ¬ (y + ((A : ℤ) - b) ≡ 0 [ZMOD q])))
    (hact : ∀ i j k : ℤ, i + j + k ≡ (w + h + b - A) [ZMOD p] → ¬ i ≡ w [ZMOD q] →
      ¬ k ≡ w [ZMOD q] → (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      (F i * (β j + β k) + F j * (β i + β k) + F k * (β i + β j)) +
        ∑ a ∈ Finset.range A, ysymZ (fun y => Fb a y + R a y) (G (A - a)) i j k = 0)
    {x : ℤ} (hxc : ¬ (q : ℤ) ∣ (w + b) - ((w + h + b - A) - x)) : F (x + q) = F x := by
  classical
  have hqpZ : (q : ℤ) ∣ p := by exact_mod_cast hqp
  refine red_lift_periodic (w := w) hp0 hq hqp (fun _ => True) (fun _ _ => ⟨trivial, trivial⟩)
    (Finset.range A) F β Fb (fun a => G (A - a)) hF (fun a x => hG _ x) hβ hβsum hβs hβleast hFb
    hFbsum (fun a => w + h - a) hFbs horth hΛ
    (bar_triple hqp w h b hhw F β Fb R G hG hGskew hRw hRq hBI hact) trivial hxc

end SkewRestorationClock.Proper
