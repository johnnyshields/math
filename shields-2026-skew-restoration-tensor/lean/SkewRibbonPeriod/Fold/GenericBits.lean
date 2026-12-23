-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Fold/GenericBits.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Fold/GenericBits.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Fold/GenericBits.lean (dependency closure of the cell admission)
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Generic bits of a word with periods `p = A g` and `g`

Formalizes `shields-2026-skew-ribbon-period.tex`, "Finite synchronization and the legal gcd chart"
(`sec:fold`, `thm:fold`), the word-level input of the proof: the generic bits `A⁰`, `B⁰`.

A word `W` on the positions `1, …, N - 1`, `N = L g + c`, `0 < c < g`, which has period
`p = A g` away from the exceptional residues `H` (the holes of the coding lemma) and is
`g`-periodic on the interior `c < k < L g`, takes the value `V (x % g)` at every non-hole position
`x`: it follows one function of the residue modulo `g`.

* `GPeriodicOn`: the `g`-periodicity hypothesis of `thm:fold`.
* `eq_of_dvd_sub_interior`: positions of one class modulo `g` in the interior agree.
* `generic_eq`: two non-hole positions of one class modulo `g` agree.
* `exists_generic_bits`: there is a word `V` on the residues with `W x = V (x % g)` off the holes.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- The word `W` is `g`-periodic on the interior `c < k < L g`. -/
def GPeriodicOn (W : ℕ → ℤ) (g c L : ℕ) : Prop :=
  ∀ k, c < k → k + g < L * g → W (k + g) = W k

section

variable {W : ℕ → ℤ} {g c L : ℕ}

theorem eq_of_dvd_sub_interior (h : GPeriodicOn W g c L) {k l : ℕ} (hk : c < k) (hl : l < L * g)
    (hkl : k ≤ l) (hd : g ∣ l - k) : W l = W k := by
  obtain ⟨m, hm⟩ := hd
  have hl' : l = k + g * m := by omega
  subst hl'
  clear hkl hm
  induction m with
  | zero => simp
  | succ m ih =>
    have e : k + g * (m + 1) = (k + g * m) + g := by ring
    rw [e] at hl ⊢
    rw [h (k + g * m) (by omega) hl]
    exact ih (by omega)

theorem eq_of_modEq_interior (h : GPeriodicOn W g c L) {k l : ℕ} (hk : c < k) (hk' : k < L * g)
    (hl : c < l) (hl' : l < L * g) (hd : k % g = l % g) : W l = W k := by
  rcases le_total k l with hkl | hkl
  · exact eq_of_dvd_sub_interior h hk hl' hkl
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by omega)))
  · exact (eq_of_dvd_sub_interior h hl hk' hkl (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hd))).symm

/-- Under `p`-periodicity off the holes, a non-hole position carries the value of its representative
in `[p, 2p)`. -/
theorem eq_rep_of_period {H : ℕ → Prop} {p N : ℕ} (hp : 0 < p) (hN : 2 * p ≤ N)
    (hper : ∀ x, 1 ≤ x → x + p < N → ¬ H (x % p) → W (x + p) = W x) :
    ∀ x, 1 ≤ x → x < N → ¬ H (x % p) → W x = W (x % p + p) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro h1 h2 h3
    by_cases hx : x < p
    · rw [Nat.mod_eq_of_lt hx]
      exact (hper x h1 (by omega) h3).symm
    · have hx' : p ≤ x := by omega
      by_cases hx2 : x < 2 * p
      · have : x % p = x - p := by
          rw [show x = (x - p) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [this, Nat.sub_add_cancel hx']
      · have hy : 1 ≤ x - p := by omega
        have hmod : (x - p) % p = x % p := by
          rw [show x = (x - p) + p by omega, Nat.add_mod_right]
          simp
        have := hper (x - p) hy (by omega) (by rw [hmod]; exact h3)
        rw [Nat.sub_add_cancel hx'] at this
        rw [this, ih (x - p) (by omega) hy (by omega) (by rw [hmod]; exact h3), hmod]

theorem generic_eq {H : ℕ → Prop} {A : ℕ} (hg : 0 < g) (hA : 2 ≤ A) (hc : c < g)
    (hL : 2 * A ≤ L) {N : ℕ} (hN : N = L * g + c)
    (hper : ∀ x, 1 ≤ x → x + A * g < N → ¬ H (x % (A * g)) → W (x + A * g) = W x)
    (hgp : GPeriodicOn W g c L) {x y : ℕ} (hx1 : 1 ≤ x) (hxN : x < N) (hxH : ¬ H (x % (A * g)))
    (hy1 : 1 ≤ y) (hyN : y < N) (hyH : ¬ H (y % (A * g))) (hxy : x % g = y % g) :
    W x = W y := by
  have hp : 0 < A * g := by positivity
  have hAg : 2 * g ≤ A * g := Nat.mul_le_mul_right g hA
  have hLg : 2 * (A * g) ≤ L * g := by
    have := Nat.mul_le_mul_right g hL
    nlinarith
  have hN2 : 2 * (A * g) ≤ N := by omega
  rw [eq_rep_of_period hp hN2 hper x hx1 hxN hxH, eq_rep_of_period hp hN2 hper y hy1 hyN hyH]
  have hxr := Nat.mod_lt x hp
  have hyr := Nat.mod_lt y hp
  have hgp' : (A * g) % g = 0 := by simp
  have e : (x % (A * g) + A * g) % g = (y % (A * g) + A * g) % g := by
    rw [Nat.add_mod, Nat.add_mod (y % (A * g)), hgp', Nat.mod_mod_of_dvd _ (Dvd.intro_left A rfl),
      Nat.mod_mod_of_dvd _ (Dvd.intro_left A rfl), hxy]
  exact eq_of_modEq_interior hgp (by omega) (by omega) (by omega) (by omega) e.symm

/-- The generic bits: a word with period `A g` off the holes and `g`-periodic on the interior
follows one word `V` on the residues modulo `g` at every non-hole position. -/
theorem exists_generic_bits {H : ℕ → Prop} {A : ℕ} (hg : 0 < g) (hA : 2 ≤ A) (hc : c < g)
    (hL : 2 * A ≤ L) {N : ℕ} (hN : N = L * g + c)
    (hper : ∀ x, 1 ≤ x → x + A * g < N → ¬ H (x % (A * g)) → W (x + A * g) = W x)
    (hgp : GPeriodicOn W g c L) :
    ∃ V : ℕ → ℤ, ∀ x, 1 ≤ x → x < N → ¬ H (x % (A * g)) → W x = V (x % g) := by
  classical
  refine ⟨fun r => if h : ∃ y, 1 ≤ y ∧ y < N ∧ ¬ H (y % (A * g)) ∧ y % g = r then
    W (Classical.choose h) else 0, fun x h1 h2 h3 => ?_⟩
  have h : ∃ y, 1 ≤ y ∧ y < N ∧ ¬ H (y % (A * g)) ∧ y % g = x % g := ⟨x, h1, h2, h3, rfl⟩
  simp only [h, dite_true]
  obtain ⟨c1, c2, c3, c4⟩ := Classical.choose_spec h
  exact generic_eq hg hA hc hL hN hper hgp h1 h2 h3 c1 c2 c3 c4.symm

end

end SkewRibbonPeriod
