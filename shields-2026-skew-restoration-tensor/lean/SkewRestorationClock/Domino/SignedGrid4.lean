/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedGrid4.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SignedGrid3

/-!
# `lem:signed`, the gridded class: regularity of `f` and `g`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`): "Subtract at two gridded lifts of `i`.  The first two terms of
`eq:average-lift` separate by the same zero-sum and disjoint-support argument as `eq:separate`.
Therefore `f(i)` is constant there unless `ψ = 0`. [...] The same test gives constancy of `g(i)`
unless its bracket vanishes identically."

`grid_regular`: for every gridded `i`, `f(i + q) = f(i)` unless `β d + β (s - i - d)` vanishes
identically in `d`, and `g(i + q) = g(i)` unless `A d + A (s - i - d)` does.  The inputs are the
outputs of `signed_generic` for the nongridded classes, the triple identity at the low triples with
one gridded argument, a low active shift with `θ ≠ 0`, and the disjointness of the Fourier supports.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {K : Type*} [Field K]

theorem gridPsi_shift_i {q : ℕ} {f g A β : ℤ → K} (hβ : ∀ x, β (x + q) = β x) (i j l : ℤ) :
    gridPsi f g A β (i + q) j l = gridPsi f g A β i j l := by
  unfold gridPsi; rw [hβ i]

theorem grid_regular [CharZero K] {p q : ℕ} (hq : 0 < q) (hp : 0 < p) (hqp : q ∣ p)
    {f g A β Θ : ℤ → K} (hgp : ∀ x, g (x + p) = g x)
    (hA : ∀ x, A (x + q) = A x) (hβ : ∀ x, β (x + q) = β x)
    {w s hh lam : ℤ} (hhh : hh ≡ w [ZMOD q])
    (hΘ : ∀ x, ¬ x ≡ w [ZMOD q] → Θ x = A x) (hA0 : A w = 0)
    (hf : ∀ x, ¬ x ≡ w [ZMOD q] → f (x + q) = f x ∨ s - x ≡ lam [ZMOD q])
    (hβskew : ∀ y, β (lam - y) = -β y)
    (hgx : ∀ x, ¬ x ≡ w [ZMOD q] → g (x + q) = g x ∨ ∀ y, A (y + (s - x - 2 * w)) = A y)
    (hgref : ∀ y, g (s - hh - y) = -g y)
    (hβsum : ∑ d ∈ Finset.range q, β d = 0) (hAsum : ∑ d ∈ Finset.range q, A d = 0)
    (hdisj : Disjoint (reflSpan β) (reflSpan A))
    (Low : ℤ → Prop) (Rf : ℤ → ℤ → K)
    (hE : ∀ i j : ℤ, i ≡ w [ZMOD q] → ¬ j ≡ w [ZMOD q] → ¬ s - i - j ≡ w [ZMOD q] →
      (Low i ∨ Low j ∨ Low (s - i - j)) →
      tripleE f g Θ β i j (s - i - j) = Rf (i % q) (j % q))
    {x : ℤ} (hxq : (q : ℤ) ∣ x) (hℓ : Low (hh + x)) (hθ : Θ (hh + x) ≠ 0)
    (hlowd : ∀ j : ℤ, 0 ≤ j → j < Int.gcd x p → Low j)
    {i : ℤ} (hi : i ≡ w [ZMOD q]) :
    (f (i + q) = f i ∨ ∀ d, β d + β (s - i - d) = 0) ∧
      (g (i + q) = g i ∨ ∀ d, A d + A (s - i - d) = 0) := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hmod : ∀ (a : ℤ) (k : ℤ), a + k * q ≡ a [ZMOD q] := fun a k =>
    Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩
  have hmodr : ∀ (a k : ℤ), (a + k * q) % q = a % q := fun a k => by
    rw [Int.add_mul_emod_self_right]
  have hℓw : hh + x ≡ w [ZMOD q] := by
    have hx0 : x ≡ 0 [ZMOD q] := (Int.modEq_zero_iff_dvd).mpr hxq
    simpa using hhh.add hx0
  have hℓi : hh + x ≡ i [ZMOD q] := hℓw.trans hi.symm
  -- Step 1: the period x of g on the nongridded classes
  have hper1 : ∀ j₀ : ℤ, ¬ j₀ ≡ w [ZMOD q] → ¬ s - i - j₀ ≡ w [ZMOD q] →
      ∀ y : ℤ, y ≡ j₀ [ZMOD q] → g (y + x) = g y := by
    intro j₀ hj₀ hl₀ y hy
    have hl₀' : ¬ s - (hh + x) - j₀ ≡ w [ZMOD q] := fun h =>
      hl₀ ((((Int.ModEq.refl s).sub hℓi.symm).sub (Int.ModEq.refl j₀)).trans h)
    obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp hy.symm)
    have hyk : y = j₀ + k * q := by linarith
    have hfib := (grid_fiber hp hqp hgp hA hβ hhh hΘ hA0 hf hβskew hgx hgref
      (i := hh + x) (j₀ := j₀) (Rc := Rf ((hh + x) % q) (j₀ % q)) hℓw hj₀ hl₀' (by
        intro k
        have hjk : ¬ j₀ + k * q ≡ w [ZMOD q] := fun h => hj₀ ((hmod j₀ k).symm.trans h)
        have hlk : ¬ s - (hh + x) - (j₀ + k * q) ≡ w [ZMOD q] := fun h =>
          hl₀' (((Int.ModEq.refl _).sub (hmod j₀ k)).symm.trans h)
        rw [hE (hh + x) (j₀ + k * q) hℓw hjk hlk (Or.inl hℓ), hmodr])).1 k
    rw [show hh + x - hh = x by ring] at hfib
    have := (mul_eq_zero.mp hfib).resolve_left hθ
    rw [hyk]
    exact (sub_eq_zero.mp this).symm
  -- Step 2: the period gcd x p
  have hd₀ : q ∣ Int.gcd x p := by
    have hqp' : (q : ℤ) ∣ (p : ℤ) := by exact_mod_cast hqp
    exact Int.dvd_gcd hxq hqp'
  obtain ⟨n, hn0⟩ := hd₀
  have hn : (Int.gcd x p : ℤ) = q * n := by exact_mod_cast hn0
  have hnpos : 0 < n := by
    have hg0 : 0 < (Int.gcd x p : ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_right x (by exact_mod_cast hp.ne')
    rw [hn] at hg0
    have : (0 : ℤ) < n := pos_of_mul_pos_right hg0 hqZ.le
    exact_mod_cast this
  -- Step 3: the difference of the equations at i and i + q
  have hdiff : ∀ d e : ℤ, ¬ d ≡ w [ZMOD q] → ¬ e ≡ w [ZMOD q] → d + e ≡ s - i [ZMOD q] →
      (f (i + q) - f i) * (β d + β e) + (g (i + q) - g i) * (A d + A e) = 0 := by
    intro d e hd he hde
    set j₀ : ℤ := d % q with hj₀def
    have hj₀d : j₀ ≡ d [ZMOD q] := Int.mod_modEq d q
    have hj₀ : ¬ j₀ ≡ w [ZMOD q] := fun h => hd (hj₀d.symm.trans h)
    have hl₀e : s - i - j₀ ≡ e [ZMOD q] := by
      have h1 : s - i - j₀ ≡ s - i - d [ZMOD q] := (Int.ModEq.refl _).sub hj₀d
      have h2 : s - i - d ≡ e [ZMOD q] := by
        have := hde.sub_right d
        rw [show d + e - d = e by ring] at this
        exact this.symm
      exact h1.trans h2
    have hl₀ : ¬ s - i - j₀ ≡ w [ZMOD q] := fun h => he (hl₀e.symm.trans h)
    have hper2 : ∀ y : ℤ, y ≡ j₀ [ZMOD q] → g (y + (Int.gcd x p : ℤ)) = g y := fun y hy =>
      class_period hxq hgp (hper1 j₀ hj₀ hl₀) hy
    have hj₀nn : 0 ≤ j₀ := Int.emod_nonneg _ hqZ.ne'
    have hj₀lt : j₀ < q := Int.emod_lt_of_pos _ hqZ
    have eqn : ∀ i' : ℤ, i' ≡ i [ZMOD q] →
        f i' * (β j₀ + β (s - i' - j₀)) + g i' * (A j₀ + A (s - i' - j₀)) +
          gridPsi f g A β i' j₀ (s - i' - j₀) = Rf (i' % q) (j₀ % q) := by
      intro i' hi'
      have hi'w : i' ≡ w [ZMOD q] := hi'.trans hi
      have hl' : ¬ s - i' - j₀ ≡ w [ZMOD q] := fun h =>
        hl₀ ((((Int.ModEq.refl s).sub hi').sub (Int.ModEq.refl j₀)).symm.trans h)
      refine (grid_fiber_range (n := n) hnpos hA hβ hhh hΘ hA0 hf hβskew hgx hgref
        (i := i') (j₀ := j₀) (Rc := Rf (i' % q) (j₀ % q)) hi'w hj₀ hl' ?_ ?_).2
      · intro k
        have := hper2 (j₀ + k * q) (hmod j₀ k)
        rw [show j₀ + (k + n) * q = j₀ + k * q + (Int.gcd x p : ℤ) by rw [hn]; ring]
        exact this
      · intro k hk0 hk1
        have hjk : ¬ j₀ + k * q ≡ w [ZMOD q] := fun h => hj₀ ((hmod j₀ k).symm.trans h)
        have hlk : ¬ s - i' - (j₀ + k * q) ≡ w [ZMOD q] := fun h =>
          hl' (((Int.ModEq.refl _).sub (hmod j₀ k)).symm.trans h)
        have hlow : Low (j₀ + k * q) := by
          apply hlowd
          · have : 0 ≤ k * q := mul_nonneg hk0 hqZ.le
            omega
          · have h1 : (k + 1) * (q : ℤ) ≤ n * q := mul_le_mul_of_nonneg_right (by omega) hqZ.le
            rw [hn]
            nlinarith
        rw [hE i' (j₀ + k * q) hi'w hjk hlk (Or.inr (Or.inl hlow)), hmodr]
    have e1 := eqn i (Int.ModEq.refl i)
    have e2 := eqn (i + q) (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
    have hl₀q : s - (i + q) - j₀ = (s - i - j₀) - q := by ring
    rw [hl₀q, gridPsi_shift_i hβ] at e2
    rw [psi_shift_l hA hβ hA0 hf hβskew hgx hi (by rw [show j₀ + (s - i - j₀) = s - i by ring])
      hj₀ hl₀] at e2
    have hβl : β (s - i - j₀ - q) = β (s - i - j₀) := by
      have := hβ (s - i - j₀ - q); simpa using this.symm
    have hAl : A (s - i - j₀ - q) = A (s - i - j₀) := by
      have := hA (s - i - j₀ - q); simpa using this.symm
    rw [hβl, hAl, Int.add_emod_right] at e2
    have hβd : β j₀ = β d := per_eq_of_modEq hβ hj₀d
    have hAd : A j₀ = A d := per_eq_of_modEq hA hj₀d
    have hβe : β (s - i - j₀) = β e := per_eq_of_modEq hβ hl₀e
    have hAe : A (s - i - j₀) = A e := per_eq_of_modEq hA hl₀e
    rw [hβd, hAd, hβe, hAe] at e1 e2
    linear_combination e2 - e1
  -- Step 4: separation
  have hsep := separate hq hA hβ hβsum hAsum hdisj (w := w) (κ := s - i)
    (a := f (i + q) - f i) (b := g (i + q) - g i) (fun d e hd he hde => hdiff d e hd he hde)
  refine ⟨?_, ?_⟩
  · by_cases ha : f (i + q) - f i = 0
    · exact Or.inl (sub_eq_zero.mp ha)
    · exact Or.inr fun d => (mul_eq_zero.mp (hsep.1 d)).resolve_left ha
  · by_cases hb : g (i + q) - g i = 0
    · exact Or.inl (sub_eq_zero.mp hb)
    · exact Or.inr fun d => (mul_eq_zero.mp (hsep.2 d)).resolve_left hb

end SkewRestorationClock.Domino
