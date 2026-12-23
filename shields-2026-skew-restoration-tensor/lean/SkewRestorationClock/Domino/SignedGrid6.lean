/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedGrid6.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SignedGrid5

/-!
# `lem:signed`, two gridded arguments: the equation `eq:two-grid`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`, `eq:two-grid`): "Take inputs `h + n`, `h + m` reduced modulo `p`, with
`n, m ∈ q ℤ/p ℤ`.  The third residue is `η ≠ 0`.  Write `G_n = g(h + n)`.  The nonconstant part of
`eq:induct-triple` is exactly `θ_n (G_m - G_{m+n}) + θ_m (G_n - G_{m+n})`.  A possible
simultaneous part of `f` cancels against the periodic blue bracket.  At `n = m = 0` the constant
is zero."

`two_grid_T`: from the triple identity at the gridded pairs `(h + n, h + m)` with a constant right
side, the vanishing of `A` on the third class, and the lift-constancy of the red terms (which
`grid_regular` and `signed_generic` supply), `θ_n (G_m - G_{m+n}) + θ_m (G_n - G_{m+n}) = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {K : Type*} [Field K]

theorem two_grid_T {q : ℕ} {f g A β Θ : ℤ → K} (hA : ∀ x, A (x + q) = A x)
    (hβ : ∀ x, β (x + q) = β x)
    {w s hh : ℤ} (hhh : hh ≡ w [ZMOD q])
    (hΘ : ∀ x, ¬ x ≡ w [ZMOD q] → Θ x = A x)
    (hgref : ∀ y, g (s - hh - y) = -g y)
    (hlcl : ¬ s - 2 * w ≡ w [ZMOD q]) (hAl : A (s - 2 * w) = 0)
    (hfi : ∀ i : ℤ, i ≡ w [ZMOD q] → f i * (β w + β (s - 2 * w)) = f hh * (β w + β (s - 2 * w)))
    (hfl : ∀ l : ℤ, l ≡ s - 2 * w [ZMOD q] → f l * (β w + β w) = f (s - 2 * hh) * (β w + β w))
    (LowC : ℤ → Prop) {Rc : K}
    (hE : ∀ n m : ℤ, (q : ℤ) ∣ n → (q : ℤ) ∣ m → (LowC n ∨ LowC m) →
      tripleE f g Θ β (hh + n) (hh + m) (s - (hh + n) - (hh + m)) = Rc)
    (hlow0 : LowC 0) :
    ∀ n m : ℤ, (q : ℤ) ∣ n → (q : ℤ) ∣ m → (LowC n ∨ LowC m) →
      Θ (hh + n) * (g (hh + m) - g (hh + (m + n))) +
        Θ (hh + m) * (g (hh + n) - g (hh + (m + n))) = 0 := by
  have hmod : ∀ (a n : ℤ), (q : ℤ) ∣ n → a + n ≡ a [ZMOD q] := fun a n hn =>
    Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hn)
  have hgrid : ∀ n : ℤ, (q : ℤ) ∣ n → hh + n ≡ w [ZMOD q] := fun n hn => (hmod hh n hn).trans hhh
  have hlcls : ∀ n m : ℤ, (q : ℤ) ∣ n → (q : ℤ) ∣ m →
      s - (hh + n) - (hh + m) ≡ s - 2 * w [ZMOD q] := by
    intro n m hn hm
    have h1 : hh + n ≡ w [ZMOD q] := hgrid n hn
    have h2 : hh + m ≡ w [ZMOD q] := hgrid m hm
    have := ((Int.ModEq.refl s).sub h1).sub h2
    simpa [two_mul, sub_sub] using this
  have hexp : ∀ n m : ℤ, (q : ℤ) ∣ n → (q : ℤ) ∣ m →
      tripleE f g Θ β (hh + n) (hh + m) (s - (hh + n) - (hh + m)) =
        (f (hh + n) * (β w + β (s - 2 * w)) + f (hh + m) * (β w + β (s - 2 * w)) +
          f (s - (hh + n) - (hh + m)) * (β w + β w)) +
        (Θ (hh + n) * (g (hh + m) - g (hh + (m + n))) +
          Θ (hh + m) * (g (hh + n) - g (hh + (m + n)))) := by
    intro n m hn hm
    have hi := hgrid n hn
    have hj := hgrid m hm
    have hl := hlcls n m hn hm
    have hlne : ¬ s - (hh + n) - (hh + m) ≡ w [ZMOD q] := fun h => hlcl (hl.symm.trans h)
    have hβi : β (hh + n) = β w := per_eq_of_modEq hβ hi
    have hβj : β (hh + m) = β w := per_eq_of_modEq hβ hj
    have hβl : β (s - (hh + n) - (hh + m)) = β (s - 2 * w) := per_eq_of_modEq hβ hl
    have hAl' : Θ (s - (hh + n) - (hh + m)) = 0 := by
      rw [hΘ _ hlne, per_eq_of_modEq hA hl, hAl]
    have hgl : g (s - (hh + n) - (hh + m)) = -g (hh + (m + n)) := by
      have := hgref (hh + (m + n))
      rw [show s - hh - (hh + (m + n)) = s - (hh + n) - (hh + m) by ring] at this
      exact this
    unfold tripleE
    rw [hβi, hβj, hβl, hAl', hgl]
    ring
  intro n m hn hm hlow
  have hform : ∀ n m : ℤ, (q : ℤ) ∣ n → (q : ℤ) ∣ m →
      tripleE f g Θ β (hh + n) (hh + m) (s - (hh + n) - (hh + m)) =
        (f hh * (β w + β (s - 2 * w)) + f hh * (β w + β (s - 2 * w)) +
          f (s - 2 * hh) * (β w + β w)) +
        (Θ (hh + n) * (g (hh + m) - g (hh + (m + n))) +
          Θ (hh + m) * (g (hh + n) - g (hh + (m + n)))) := by
    intro n m hn hm
    rw [hexp n m hn hm, hfi _ (hgrid n hn), hfi _ (hgrid m hm), hfl _ (hlcls n m hn hm)]
  have e1 := hE n m hn hm hlow
  have e2 := hE 0 0 (dvd_zero _) (dvd_zero _) (Or.inl hlow0)
  rw [hform n m hn hm] at e1
  rw [hform 0 0 (dvd_zero _) (dvd_zero _)] at e2
  simp only [add_zero, sub_self, mul_zero] at e2
  linear_combination e1 - e2

end SkewRestorationClock.Domino
