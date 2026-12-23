/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedEnv.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SignedGrid6

/-!
# `lem:signed`, the abstract induction step

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`): the induction step for the red level `f = Z_v` and the blue level
`g = (B_0)_{τ+h}`, in terms of lists on `ℤ`.

`SignedEnv K p q` collects the data of the step: the lists `f, g, A, β, Θ`; the shifts
`w, s = w - τ, b, h, x` and the bound `Λ`; the symmetries (`g` has reflection center `s - h`, `f`
has center `s - b`, `β` has center `w + b`, `A` is odd about `w`, `Θ` agrees with `A` off the grid);
the periods (`A`, `β` of period `q`, `f`, `g` of period `p`, `β` of least period `q`); the disjoint
Fourier supports of `β` and `A`; the triple identity at the low triples (not all three arguments
gridded) with a right side depending on residues modulo `q`; and a low active shift `x` with
generation of the lift cycle.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

/-- A representative of `x` modulo `p` in `[0, Λ]`: the triple identity holds at the triples with
a low argument. -/
def LowRep (p : ℕ) (Λ x : ℤ) : Prop := ∃ y : ℤ, y ≡ x [ZMOD p] ∧ 0 ≤ y ∧ y ≤ Λ

/-- **The data of the induction step of `lem:signed`.** -/
structure SignedEnv (K : Type*) [Field K] (p q : ℕ) where
  f : ℤ → K
  g : ℤ → K
  A : ℤ → K
  β : ℤ → K
  Θ : ℤ → K
  w : ℤ
  s : ℤ
  b : ℤ
  hh : ℤ
  Λ : ℤ
  x : ℤ
  Rf : ℤ → ℤ → K
  hq : 0 < q
  hp : 0 < p
  hqp : q ∣ p
  hfp : ∀ y, f (y + p) = f y
  hΘp : ∀ y, Θ (y + p) = Θ y
  hgp : ∀ y, g (y + p) = g y
  hA : ∀ y, A (y + q) = A y
  hβ : ∀ y, β (y + q) = β y
  hhh : hh ≡ w [ZMOD q]
  hΘ : ∀ y, ¬ y ≡ w [ZMOD q] → Θ y = A y
  hAodd : ∀ y, A (2 * w - y) = -A y
  hβskew : ∀ y, β (w + b - y) = -β y
  hβleast : ∀ t, (∀ y, β (y + t) = β y) → (q : ℤ) ∣ t
  hβsum : ∑ d ∈ Finset.range q, β d = 0
  hAsum : ∑ d ∈ Finset.range q, A d = 0
  hdisj : Disjoint (reflSpan β) (reflSpan A)
  hfref : ∀ y, f (s - b - y) = -f y
  hgref : ∀ y, g (s - hh - y) = -g y
  hΛ : 2 * (q : ℤ) ≤ Λ + 1
  hE : ∀ i j l : ℤ, 0 ≤ i → 0 ≤ j → 0 ≤ l → i + j + l ≡ s [ZMOD p] →
    ¬ (i ≡ w [ZMOD q] ∧ j ≡ w [ZMOD q] ∧ l ≡ w [ZMOD q]) → (i ≤ Λ ∨ j ≤ Λ ∨ l ≤ Λ) →
    tripleE f g Θ β i j l = Rf (i % q) (j % q)
  hxq : (q : ℤ) ∣ x
  hx0 : 0 < x
  hxp : x < p
  hhΛ : 0 ≤ hh ∧ hh + x ≤ Λ
  hθx : Θ (hh + x) ≠ 0
  hgen : ∀ y : ℤ, (q : ℤ) ∣ y →
    y ∈ AddSubgroup.closure
      (insert (p : ℤ) {n : ℤ | 0 < n ∧ n < p ∧ Θ (hh + n) ≠ 0 ∧ (q : ℤ) ∣ n})

variable {K : Type*} [Field K] {p q : ℕ}

theorem SignedEnv.tripleE_mod (E : SignedEnv K p q) (i j l : ℤ) :
    tripleE E.f E.g E.Θ E.β i j l = tripleE E.f E.g E.Θ E.β (i % p) (j % p) (l % p) := by
  have hqp' : (q : ℤ) ∣ p := by exact_mod_cast E.hqp
  have hm : ∀ a : ℤ, a % p ≡ a [ZMOD p] := fun a => Int.mod_modEq a p
  have h1 : ∀ F : ℤ → K, (∀ y, F (y + p) = F y) → ∀ a, F a = F (a % p) :=
    fun F hF a => per_eq_of_modEq hF (hm a).symm
  have h2 : ∀ F : ℤ → K, (∀ y, F (y + q) = F y) → ∀ a, F a = F (a % p) :=
    fun F hF a => per_eq_of_modEq hF ((hm a).symm.of_dvd hqp')
  unfold tripleE
  rw [h1 E.f E.hfp i, h1 E.f E.hfp j, h1 E.f E.hfp l, h1 E.g E.hgp i, h1 E.g E.hgp j,
    h1 E.g E.hgp l, h1 E.Θ E.hΘp i, h1 E.Θ E.hΘp j, h1 E.Θ E.hΘp l,
    h2 E.β E.hβ i, h2 E.β E.hβ j, h2 E.β E.hβ l]

/-- **The triple identity at the low triples, for every integer lift.** -/
theorem SignedEnv.hE_low (E : SignedEnv K p q) (i j : ℤ)
    (hnot : ¬ (i ≡ E.w [ZMOD q] ∧ j ≡ E.w [ZMOD q] ∧ E.s - i - j ≡ E.w [ZMOD q]))
    (hlow : LowRep p E.Λ i ∨ LowRep p E.Λ j ∨ LowRep p E.Λ (E.s - i - j)) :
    tripleE E.f E.g E.Θ E.β i j (E.s - i - j) = E.Rf (i % q) (j % q) := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast E.hp
  have hqp' : (q : ℤ) ∣ p := by exact_mod_cast E.hqp
  have hm : ∀ a : ℤ, a % p ≡ a [ZMOD p] := fun a => Int.mod_modEq a p
  have hmq : ∀ a : ℤ, a % p ≡ a [ZMOD q] := fun a => (hm a).of_dvd hqp'
  have hnn : ∀ a : ℤ, 0 ≤ a % p := fun a => Int.emod_nonneg _ hpZ.ne'
  have hle : ∀ a y : ℤ, y ≡ a [ZMOD p] → 0 ≤ y → a % p ≤ y := by
    intro a y hy hy0
    have : y % p = a % p := hy
    rw [← this]
    have h1 := Int.mul_ediv_add_emod y p
    have h2 : 0 ≤ y / p := Int.ediv_nonneg hy0 hpZ.le
    nlinarith
  have hsum : i % p + j % p + (E.s - i - j) % p ≡ E.s [ZMOD p] := by
    have := ((hm i).add (hm j)).add (hm (E.s - i - j))
    refine this.trans ?_
    have e : i + j + (E.s - i - j) = E.s := by ring
    rw [e]
  have hnot' : ¬ (i % p ≡ E.w [ZMOD q] ∧ j % p ≡ E.w [ZMOD q] ∧
      (E.s - i - j) % p ≡ E.w [ZMOD q]) := fun ⟨h1, h2, h3⟩ =>
    hnot ⟨(hmq i).symm.trans h1, (hmq j).symm.trans h2, (hmq _).symm.trans h3⟩
  have hlow' : i % p ≤ E.Λ ∨ j % p ≤ E.Λ ∨ (E.s - i - j) % p ≤ E.Λ := by
    rcases hlow with ⟨y, hy, hy0, hyΛ⟩ | ⟨y, hy, hy0, hyΛ⟩ | ⟨y, hy, hy0, hyΛ⟩
    · exact Or.inl ((hle i y hy hy0).trans hyΛ)
    · exact Or.inr (Or.inl ((hle j y hy hy0).trans hyΛ))
    · exact Or.inr (Or.inr ((hle _ y hy hy0).trans hyΛ))
  have := E.hE (i % p) (j % p) ((E.s - i - j) % p) (hnn i) (hnn j) (hnn _) hsum hnot' hlow'
  rw [← SignedEnv.tripleE_mod E] at this
  rw [this, Int.emod_emod_of_dvd _ hqp', Int.emod_emod_of_dvd _ hqp']

end SkewRestorationClock.Domino
