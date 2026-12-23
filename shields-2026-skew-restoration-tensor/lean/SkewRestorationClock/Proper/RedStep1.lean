/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedStep1.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedLift
import SkewRestorationClock.Proper.RedDisjoint

/-!
# `lem:red-supply`: the red level is `q`-periodic at private inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Active shifts in a proper subgroup»
(`lem:red-supply`, proof): "Project in the partner residue onto the frequencies of `β`.  All earlier
brackets disappear by disjointness, stable under negation.  By `eq:level-skew` the surviving bracket
is `β(j) - β(j + i - h + A)`, identically zero precisely at `i ≡ h - A (mod q)` by least period.
Thus `F_A` is constant on each private residue except possibly this one."

Data: `F = F_A` (`p`-periodic), the leading blue list `β` (`q`-periodic, skew about `cβ`, least
period `q`), the earlier red means `Fb a` (`q`-periodic, skew, `β ⋆ Fb a = 0`) and the earlier blue
levels `G a = G_{A-a}` (`p`-periodic).  `red_lift_periodic`: if the three-combination identity holds at
the private low triples, `F(x + q) = F(x)` for `x ≢ w` with `x ≢ cβ - s (mod q)`.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewRestorationClock.Domino

variable {K : Type*} [Field K]

/-- **`F_A` is `q`-periodic at the admissible inputs `x` (`Good x`: private, or arbitrary when the
identity is available at triples with one gridded entry) outside the reflected simultaneous class.**
The partners `d, e` of `Φ` range over the private residues. -/
theorem red_lift_periodic [CharZero K] {p q : ℕ} (hp0 : 0 < p) (hq : 0 < q) (hqp : q ∣ p)
    [NeZero q] (Good : ℤ → Prop) (hGq : ∀ y, Good y → Good (y + q) ∧ Good (y - q))
    {ι : Type*} (s : Finset ι) (F : ℤ → K) (β : ℤ → K) (Fb G : ι → ℤ → K)
    (hF : ∀ x, F (x + p) = F x) (hG : ∀ a x, G a (x + p) = G a x)
    (hβ : ∀ x, β (x + q) = β x) (hβsum : ∑ d ∈ Finset.range q, β d = 0) {cβ : ℤ}
    (hβs : ∀ y, β (cβ - y) = -β y) (hβleast : ∀ t : ℤ, (∀ y, β (y + t) = β y) → (q : ℤ) ∣ t)
    (hFb : ∀ a x, Fb a (x + q) = Fb a x) (hFbsum : ∀ a, ∑ d ∈ Finset.range q, Fb a d = 0)
    (cF : ι → ℤ) (hFbs : ∀ a y, Fb a (cF a - y) = -Fb a y)
    (horth : ∀ a ∈ s, cv (zl q β) (zl q (Fb a)) = 0) {Λ S w : ℤ} (hΛ : 2 * (q : ℤ) ≤ Λ + 1)
    (H : ∀ i j k : ℤ, i + j + k ≡ S [ZMOD p] → ¬ i ≡ w [ZMOD q] → Good j →
      ¬ k ≡ w [ZMOD q] → (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      (F i * (β j + β k) + ∑ a ∈ s, G a i * (Fb a j + Fb a k)) +
        (F j * (β i + β k) + ∑ a ∈ s, G a j * (Fb a i + Fb a k)) +
        (F k * (β i + β j) + ∑ a ∈ s, G a k * (Fb a i + Fb a j)) = 0)
    {x : ℤ} (hx : Good x) (hxc : ¬ (q : ℤ) ∣ cβ - (S - x)) :
    F (x + q) = F x := by
  classical
  set Φ : ℤ → ℤ → ℤ → K := fun x y z =>
    F x * (β y + β z) + ∑ a ∈ s, G a x * (Fb a y + Fb a z) with hΦ
  have hlift : ∀ {d e : ℤ}, ¬ d ≡ w [ZMOD q] → ¬ e ≡ w [ZMOD q] → x + d + e ≡ S [ZMOD q] →
      Φ (x + q) d e = Φ x d e := fun {d e} hd he hs =>
    lift_const hp0 hq hqp Φ Good hGq
      (fun x y z => by simp only [hΦ, hF, hG])
      (fun x y z => by simp only [hΦ, hβ, hFb])
      (fun x y z => by simp only [hΦ, hβ, hFb])
      hΛ (fun i j k h1 h2 h3 h4 h5 => H i j k h1 h2 h3 h4 h5) hx hd he hs
  set Ψ : ℤ → K := fun d => ∑ a ∈ s, (G a (x + q) - G a x) * Fb a d with hΨ
  have hΨper : ∀ y, Ψ (y + q) = Ψ y := fun y => by simp only [hΨ, hFb]
  have hΨsum : ∑ d ∈ Finset.range q, Ψ d = 0 := by
    simp only [hΨ]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.mul_sum, hFbsum, mul_zero]
  have hdisj : Disjoint (reflSpan β) (reflSpan Ψ) :=
    disjoint_reflSpan_of_orth hβ hβs s Fb hFb cF hFbs horth (fun a => G a (x + q) - G a x)
  have hsep : ∀ d e : ℤ, ¬ d ≡ w [ZMOD q] → ¬ e ≡ w [ZMOD q] → d + e ≡ S - x [ZMOD q] →
      (F (x + q) - F x) * (β d + β e) + 1 * (Ψ d + Ψ e) = 0 := by
    intro d e hd he hde
    have hs : x + d + e ≡ S [ZMOD q] := by
      have := (Int.ModEq.refl x).add hde
      rwa [← add_assoc, add_sub_cancel] at this
    have := hlift hd he hs
    simp only [hΦ] at this
    simp only [hΨ, one_mul, ← Finset.sum_add_distrib]
    have e1 : ∑ a ∈ s, G a (x + q) * (Fb a d + Fb a e) - ∑ a ∈ s, G a x * (Fb a d + Fb a e) =
        ∑ a ∈ s, (G a (x + q) - G a x) * (Fb a d + Fb a e) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have e2 : ∑ a ∈ s, ((G a (x + q) - G a x) * Fb a d + (G a (x + q) - G a x) * Fb a e) =
        ∑ a ∈ s, (G a (x + q) - G a x) * (Fb a d + Fb a e) :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [e2, ← e1]
    linear_combination this
  have hres := (separate hq hΨper hβ hβsum hΨsum hdisj hsep).1
  by_contra hne
  have hne' : F (x + q) - F x ≠ 0 := fun h => hne (sub_eq_zero.1 h)
  have hper : ∀ y, β (y + (cβ - (S - x))) = β y := by
    intro y
    have h1 := (mul_eq_zero.1 (hres y)).resolve_left hne'
    have h2 := hβs (S - x - y)
    rw [show cβ - (S - x - y) = y + (cβ - (S - x)) by ring] at h2
    linear_combination h2 - h1
  exact hxc (hβleast _ hper)

end SkewRestorationClock.Proper
