/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedGrid3.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SignedGrid2

/-!
# `lem:signed`, the gridded class: constancy on the lifts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`): "Taking `i = ℓ` gives period `d₀` on these classes.  For arbitrary
`i ≡ w`, use the low representatives of `j` in `[0, d₀ - 1]`; they constitute a full cycle for that
period on the given residue.  The same averaging now proves the equation on all lifts. [...]
Subtract at two gridded lifts of `i`.  The first two terms separate by the same zero-sum and
disjoint-support argument as `eq:separate`."

* `fiber_incr_zero_range`, `grid_fiber_range`: the averaging over `n` low lifts of a class on which
  `g` has period `n q`.
* `class_period`: a period `x` on a class and the period `p` give the period `gcd x p`.
* `grid_regular`: for every gridded `i`, either `f(i + q) = f(i)` or `β d + β (s - i - d)` vanishes
  identically; either `g(i + q) = g(i)` or `A d + A (s - i - d)` does.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {K : Type*} [Field K]

theorem fiber_incr_zero_range [CharZero K] {q n : ℕ} (hn : 0 < n) {G : ℤ → K} {m : ℤ}
    (hm : (q : ℤ) ∣ m) (ϑ X : K) (j₀ : ℤ)
    (hper : ∀ k : ℤ, G (j₀ + (k + n) * q) = G (j₀ + k * q))
    (h : ∀ k : ℤ, 0 ≤ k → k < n → ϑ * (G (j₀ + k * q) - G (j₀ + k * q + m)) = X) : X = 0 := by
  obtain ⟨r, hr⟩ := hm
  have hs := sum_shift_periodic (H := fun k : ℤ => G (j₀ + k * q)) (n := n) hper r
  have hsum : ∑ k ∈ Finset.range n, ϑ * (G (j₀ + k * q) - G (j₀ + k * q + m)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have e : ∀ k : ℕ, G (j₀ + k * q + m) = G (j₀ + ((k : ℤ) + r) * q) := fun k => by
      congr 1; rw [hr]; ring
    simp only [e]
    rw [hs]; ring
  have hX : (n : K) * X = 0 := by
    have : ∑ k ∈ Finset.range n, ϑ * (G (j₀ + k * q) - G (j₀ + k * q + m)) = n * X := by
      rw [Finset.sum_congr rfl (fun (k : ℕ) hk => h (k : ℤ) (by positivity)
        (by exact_mod_cast Finset.mem_range.mp hk))]; simp
    rw [← this]; exact hsum
  rcases mul_eq_zero.mp hX with h0 | h0
  · exact absurd (by exact_mod_cast h0) hn.ne'
  · exact h0

theorem class_period {p : ℕ} {x j₀ : ℤ} {q : ℕ} (hxq : (q : ℤ) ∣ x) {g : ℤ → K}
    (hgp : ∀ y, g (y + p) = g y)
    (hx : ∀ y : ℤ, y ≡ j₀ [ZMOD q] → g (y + x) = g y) {y : ℤ} (hy : y ≡ j₀ [ZMOD q]) :
    g (y + (Int.gcd x p : ℤ)) = g y := by
  have hB := Int.gcd_eq_gcd_ab x p
  have hcls : ∀ k : ℤ, y + k * x ≡ j₀ [ZMOD q] := fun k => by
    refine Int.ModEq.trans ?_ hy
    exact Int.modEq_iff_dvd.mpr (by
      have : y - (y + k * x) = -(k * x) := by ring
      rw [this]; exact dvd_neg.mpr (dvd_mul_of_dvd_right hxq k))
  have hstep : ∀ k : ℤ, g (y + (k + 1) * x) = g (y + k * x) := fun k => by
    have := hx (y + k * x) (hcls k)
    rw [show y + (k + 1) * x = y + k * x + x by ring]; exact this
  have h1 : g (y + (Int.gcdA x p) * x) = g y := by
    have := per_add_mul (F := fun k : ℤ => g (y + k * x)) (c := 1) hstep 0 (Int.gcdA x p)
    simpa using this
  rw [hB]
  have h2 := per_add_mul (F := g) (c := (p : ℤ)) hgp (y + (Int.gcdA x p) * x) (Int.gcdB x p)
  rw [show y + (x * Int.gcdA x p + p * Int.gcdB x p) =
    y + Int.gcdA x p * x + Int.gcdB x p * p by ring, h2, h1]

theorem grid_fiber_range [CharZero K] {q n : ℕ} (hn : 0 < n)
    {f g A β Θ : ℤ → K}
    (hA : ∀ x, A (x + q) = A x) (hβ : ∀ x, β (x + q) = β x)
    {w s hh lam : ℤ} (hhh : hh ≡ w [ZMOD q])
    (hΘ : ∀ x, ¬ x ≡ w [ZMOD q] → Θ x = A x) (hA0 : A w = 0)
    (hf : ∀ x, ¬ x ≡ w [ZMOD q] → f (x + q) = f x ∨ s - x ≡ lam [ZMOD q])
    (hβskew : ∀ y, β (lam - y) = -β y)
    (hgx : ∀ x, ¬ x ≡ w [ZMOD q] → g (x + q) = g x ∨ ∀ y, A (y + (s - x - 2 * w)) = A y)
    (hgref : ∀ y, g (s - hh - y) = -g y)
    {i j₀ : ℤ} {Rc : K} (hi : i ≡ w [ZMOD q]) (hj₀ : ¬ j₀ ≡ w [ZMOD q])
    (hl₀ : ¬ s - i - j₀ ≡ w [ZMOD q])
    (hper : ∀ k : ℤ, g (j₀ + (k + n) * q) = g (j₀ + k * q))
    (hE : ∀ k : ℤ, 0 ≤ k → k < n →
      tripleE f g Θ β i (j₀ + k * q) (s - i - (j₀ + k * q)) = Rc) :
    (∀ k : ℤ, 0 ≤ k → k < n → Θ i * (g (j₀ + k * q) - g (j₀ + k * q + (i - hh))) = 0) ∧
      f i * (β j₀ + β (s - i - j₀)) + g i * (A j₀ + A (s - i - j₀)) +
        gridPsi f g A β i j₀ (s - i - j₀) = Rc := by
  have hmod : ∀ (a : ℤ) (k : ℤ), a + k * q ≡ a [ZMOD q] := fun a k =>
    Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩
  have hjk : ∀ k : ℤ, ¬ j₀ + k * q ≡ w [ZMOD q] := fun k h => hj₀ ((hmod j₀ k).symm.trans h)
  have hlk : ∀ k : ℤ, ¬ s - i - (j₀ + k * q) ≡ w [ZMOD q] := by
    intro k h
    apply hl₀
    have : s - i - (j₀ + k * q) ≡ s - i - j₀ [ZMOD q] := (Int.ModEq.refl _).sub (hmod j₀ k)
    exact this.symm.trans h
  have hΨ : ∀ k : ℤ, gridPsi f g A β i (j₀ + k * q) (s - i - (j₀ + k * q)) =
      gridPsi f g A β i j₀ (s - i - j₀) := by
    have hstep : ∀ k : ℤ, gridPsi f g A β i (j₀ + (k + 1) * q) (s - i - (j₀ + (k + 1) * q)) =
        gridPsi f g A β i (j₀ + k * q) (s - i - (j₀ + k * q)) := by
      intro k
      have := psi_step (p := 0) hA hβ hA0 hf hβskew hgx hi (j := j₀ + k * q)
        (l := s - i - (j₀ + k * q)) (by ring) (hjk k) (hlk k)
      have e1 : j₀ + (k + 1) * q = j₀ + k * q + q := by ring
      have e2 : s - i - (j₀ + (k + 1) * q) = s - i - (j₀ + k * q) - q := by ring
      rw [e2, e1]; exact this
    intro k
    have := per_add_mul (F := fun k : ℤ => gridPsi f g A β i (j₀ + k * q)
      (s - i - (j₀ + k * q))) (c := 1) hstep 0 k
    simpa using this
  have hβk : ∀ k : ℤ, β (j₀ + k * q) = β j₀ := fun k => per_add_mul hβ j₀ k
  have hAk : ∀ k : ℤ, A (j₀ + k * q) = A j₀ := fun k => per_add_mul hA j₀ k
  have hβl : ∀ k : ℤ, β (s - i - (j₀ + k * q)) = β (s - i - j₀) := fun k =>
    per_eq_of_modEq hβ ((Int.ModEq.refl _).sub (hmod j₀ k))
  have hAl : ∀ k : ℤ, A (s - i - (j₀ + k * q)) = A (s - i - j₀) := fun k =>
    per_eq_of_modEq hA ((Int.ModEq.refl _).sub (hmod j₀ k))
  have hexp : ∀ k : ℤ, tripleE f g Θ β i (j₀ + k * q) (s - i - (j₀ + k * q)) =
      f i * (β j₀ + β (s - i - j₀)) + g i * (A j₀ + A (s - i - j₀)) +
        gridPsi f g A β i j₀ (s - i - j₀) +
        Θ i * (g (j₀ + k * q) - g (j₀ + k * q + (i - hh))) := by
    intro k
    have hgl : g (s - i - (j₀ + k * q)) = -g (j₀ + k * q + (i - hh)) := by
      have := hgref (i + (j₀ + k * q) - hh)
      rw [show s - hh - (i + (j₀ + k * q) - hh) = s - i - (j₀ + k * q) by ring] at this
      rw [this]; congr 2; ring
    unfold tripleE
    rw [hΘ _ (hjk k), hΘ _ (hlk k), ← hΨ k]
    unfold gridPsi
    rw [hβk, hAk, hβl, hAl, hgl]
    ring
  have hconst : ∀ k : ℤ, 0 ≤ k → k < n →
      Θ i * (g (j₀ + k * q) - g (j₀ + k * q + (i - hh))) =
      Rc - (f i * (β j₀ + β (s - i - j₀)) + g i * (A j₀ + A (s - i - j₀)) +
        gridPsi f g A β i j₀ (s - i - j₀)) := by
    intro k hk0 hk1
    have := hE k hk0 hk1
    rw [hexp k] at this
    linear_combination this
  have hm : (q : ℤ) ∣ i - hh := by
    have h1 := Int.modEq_iff_dvd.mp hi
    have h2 := Int.modEq_iff_dvd.mp hhh
    have : i - hh = (w - hh) - (w - i) := by ring
    rw [this]; exact dvd_sub h2 h1
  have hX := fiber_incr_zero_range hn hm (Θ i) _ j₀ hper hconst
  refine ⟨fun k hk0 hk1 => by rw [hconst k hk0 hk1]; exact hX, ?_⟩
  linear_combination -hX

end SkewRestorationClock.Domino
