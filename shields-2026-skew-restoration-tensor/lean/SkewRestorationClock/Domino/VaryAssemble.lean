/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryAssemble.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryWords
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Assembling the two one-strip results into the word-level inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two actual caps» (`lem:smaller`): the
terminal comparisons are the initial comparisons "turning the board", and the actual interval
`[0, 2p + w]` is covered by the initial and middle bands of the source and of its half-turn.

`varyBands_of_halves`: let `X`, `Y` be 0/1 words of span `N = 2p + w = M q + a` (`q ∣ p`,
`a = w % q`, `q < p`, `w < p`), and let `X'`, `Y'` be the words of the half-turn,
`X' j = Y (N - j)`, `Y' j = X (N - j)`.  Suppose both pairs satisfy the one-strip results on
`[0, 2p)`: gap constancy, head bits below the initial bits, support decrease under a shift by `p`,
and the support count `a + 2` of the initial head.  Then `VaryBands N q a M X Y`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Finset

/-- The one-strip results for a word pair `(X, Y)` on `[0, 2p)`. -/
structure HalfResults (p q a : ℕ) (X Y : ℕ → ℤ) : Prop where
  gap : ∀ i j, i < 2 * p → j < 2 * p → i % q = j % q → a < i % q → Y i = Y j ∧ X i = X j
  up : ∀ i, i < 2 * p → i % q ≤ a → (Y i = 1 → Y (i % q) = 1) ∧ (X (i % q) = 1 → X i = 1)
  link : ∀ k, k < p → (Y (p + k) = 1 → Y k = 1) ∧ (X k = 1 → X (p + k) = 1)
  count : ∑ r ∈ range (a + 1), (Y r + (1 - X r)) = (a : ℤ) + 2

section Arith

variable {N M q a : ℕ}

theorem refl_mod_le (hq : 0 < q) (ha : a < q) (hN : N = M * q + a) {i : ℕ} (hi : i ≤ N)
    (hr : i % q ≤ a) : (N - i) % q = a - i % q ∧ (N - i) / q = M - i / q := by
  have h1 : i % q + q * (i / q) = i := Nat.mod_add_div i q
  have h2 : i % q < q := Nat.mod_lt _ hq
  have hMt : i / q ≤ M := by
    by_contra h
    have : q * (M + 1) ≤ q * (i / q) := Nat.mul_le_mul_left q (by omega)
    have e : q * (M + 1) = q * M + q := by ring
    have e2 : M * q = q * M := Nat.mul_comm M q
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hMt
  have e3 : q * M = q * (i / q) + q * k := by rw [hk]; ring
  have e2 : M * q = q * M := Nat.mul_comm M q
  have hsub : N - i = q * k + (a - i % q) := by omega
  have hlt : a - i % q < q := by omega
  constructor
  · rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · rw [hsub, Nat.mul_add_div hq, Nat.div_eq_of_lt hlt]
    omega

theorem refl_mod_gt (hq : 0 < q) (ha : a < q) (hN : N = M * q + a) {i : ℕ} (hi : i ≤ N)
    (hr : a < i % q) : (N - i) % q = q + a - i % q := by
  have h1 : i % q + q * (i / q) = i := Nat.mod_add_div i q
  have h2 : i % q < q := Nat.mod_lt _ hq
  have hMt : i / q + 1 ≤ M := by
    by_contra h
    have : q * M ≤ q * (i / q) := Nat.mul_le_mul_left q (by omega)
    have e2 : M * q = q * M := Nat.mul_comm M q
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hMt
  have e3 : q * M = q * (i / q) + q + q * k := by rw [show M = i / q + 1 + k by omega]; ring
  have e2 : M * q = q * M := Nat.mul_comm M q
  have hsub : N - i = q * k + (q + a - i % q) := by omega
  have hlt : q + a - i % q < q := by omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

end Arith

/-- **The word-level inputs from the two one-strip results.** -/
theorem varyBands_of_halves {N M p q a w : ℕ} {X Y X' Y' : ℕ → ℤ} (hq : 0 < q) (ha : a < q)
    (hqp : q ∣ p) (hqlt : q < p) (hw : w < p) (hwa : w % q = a) (hNw : N = 2 * p + w)
    (hN : N = M * q + a)
    (Y01 : ∀ i, i ≤ N → Y i = 0 ∨ Y i = 1) (X01 : ∀ i, i ≤ N → X i = 0 ∨ X i = 1)
    (hX' : ∀ j, j ≤ N → X' j = Y (N - j)) (hY' : ∀ j, j ≤ N → Y' j = X (N - j))
    (h₁ : HalfResults p q a X Y) (h₂ : HalfResults p q a X' Y')
    (hc₂ : ∑ r ∈ range (a + 1), (Y' r + (1 - X' r)) = (a : ℤ) + 2) :
    VaryBands N q a M X Y := by
  obtain ⟨c, hc⟩ := hqp
  have hMq : M * q = q * M := Nat.mul_comm M q
  -- reflected gap bits
  have refl_gap : ∀ i j, w < i → w < j → i ≤ N → j ≤ N → i % q = j % q → a < i % q →
      Y i = Y j ∧ X i = X j := by
    intro i j hi hj hiN hjN hij hg
    have e1 := refl_mod_gt hq ha hN hiN hg
    have e2 := refl_mod_gt hq ha hN hjN (hij ▸ hg)
    have := h₂.gap (N - i) (N - j) (by omega) (by omega) (by rw [e1, e2, hij])
      (by rw [e1]; have := Nat.mod_lt i hq; omega)
    rw [hX' _ (by omega), hX' _ (by omega), hY' _ (by omega), hY' _ (by omega)] at this
    rw [Nat.sub_sub_self hiN, Nat.sub_sub_self hjN] at this
    exact ⟨this.2, this.1⟩
  -- the canonical position of a gap class
  have canon : ∀ i, i ≤ N → a < i % q → Y i = Y (p + i % q) ∧ X i = X (p + i % q) := by
    intro i hiN hg
    have hr := Nat.mod_lt i hq
    have hcm : (p + i % q) % q = i % q := by
      rw [hc, Nat.mul_add_mod, Nat.mod_mod]
    by_cases hlt : i < 2 * p
    · exact h₁.gap i (p + i % q) hlt (by omega) hcm.symm hg
    · exact refl_gap i (p + i % q) (by omega) (by omega) hiN (by omega) hcm.symm hg
  -- shifting by p lowers supports in the upper window
  have shift : ∀ v, w < v → v ≤ p + w → (Y (v + p) = 1 → Y v = 1) ∧ (X v = 1 → X (v + p) = 1) := by
    intro v hv1 hv2
    have hk : N - p - v < p := by omega
    have := h₂.link (N - p - v) hk
    rw [hY' _ (by omega), hY' _ (by omega), hX' _ (by omega), hX' _ (by omega)] at this
    have e1 : N - (p + (N - p - v)) = v := by omega
    have e2 : N - (N - p - v) = v + p := by omega
    rw [e1, e2] at this
    exact ⟨this.2, this.1⟩
  have le_of : ∀ {a b : ℤ}, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (a = 1 → b = 1) → a ≤ b := by
    intro a b ha hb h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  have hamod : a ≤ w := by rw [← hwa]; exact Nat.mod_le w q
  -- `i % q` of a position shifted by `p`
  have hmodp : ∀ i, p ≤ i → (i - p) % q = i % q := by
    intro i hi
    have : i = q * c + (i - p) := by omega
    conv_rhs => rw [this, Nat.mul_add_mod]
  -- the terminal head comparison on the upper window
  have D : ∀ i', w < i' → i' ≤ N → i' % q ≤ a →
      (Y (M * q + i' % q) = 1 → Y i' = 1) ∧ (X i' = 1 → X (M * q + i' % q) = 1) := by
    intro i' hi1 hi2 hr
    obtain ⟨e1, -⟩ := refl_mod_le hq ha hN hi2 hr
    have hu2 : N - i' < 2 * p := by omega
    have hur : (N - i') % q ≤ a := by rw [e1]; omega
    have := h₂.up (N - i') hu2 hur
    rw [e1] at this
    have hq' : a - i' % q ≤ N := by omega
    rw [hY' (N - i') (by omega), hY' (a - i' % q) hq', hX' (a - i' % q) hq',
      hX' (N - i') (by omega)] at this
    have f1 : N - (N - i') = i' := by omega
    have f2 : N - (a - i' % q) = M * q + i' % q := by omega
    rw [f1, f2] at this
    exact ⟨this.2, this.1⟩
  refine ⟨hq, ha, hN, Y01, X01, ?_, ?_, ?_, ?_, ?_, ?_, h₁.count, ?_⟩
  · intro i j hi hj hij hg
    rw [(canon i hi hg).1, (canon j hj (by rw [← hij]; exact hg)).1, hij]
  · intro i j hi hj hij hg
    rw [(canon i hi hg).2, (canon j hj (by rw [← hij]; exact hg)).2, hij]
  · intro i hi hr
    by_cases hlt : i < 2 * p
    · exact le_of (Y01 i hi) (Y01 _ (by have := Nat.mod_le i q; omega)) (h₁.up i hlt hr).1
    · have hge : 2 * p ≤ i := not_lt.mp hlt
      have hv := shift (i - p) (by omega) (by omega)
      have hu := h₁.up (i - p) (by omega) (by rw [hmodp i (by omega)]; exact hr)
      rw [hmodp i (by omega)] at hu
      have ei : i - p + p = i := by omega
      rw [ei] at hv
      exact le_of (Y01 i hi) (Y01 _ (by have := Nat.mod_le i q; omega))
        (fun h => hu.1 (hv.1 h))
  · intro i hi hr
    by_cases hlt : i < 2 * p
    · exact le_of (X01 _ (by have := Nat.mod_le i q; omega)) (X01 i hi) (h₁.up i hlt hr).2
    · have hge : 2 * p ≤ i := not_lt.mp hlt
      have hv := shift (i - p) (by omega) (by omega)
      have hu := h₁.up (i - p) (by omega) (by rw [hmodp i (by omega)]; exact hr)
      rw [hmodp i (by omega)] at hu
      have ei : i - p + p = i := by omega
      rw [ei] at hv
      exact le_of (X01 _ (by have := Nat.mod_le i q; omega)) (X01 i hi)
        (fun h => hv.2 (hu.2 h))
  · intro i hi hr
    have hρ : M * q + i % q ≤ N := by have := Nat.mod_lt i hq; omega
    by_cases hgt : w < i
    · exact le_of (Y01 _ hρ) (Y01 i hi) (D i hgt hi hr).1
    · have hip : i < p := by omega
      have hl := h₁.link i hip
      have hm : (p + i) % q = i % q := by
        have : p + i = q * c + i := by omega
        rw [this, Nat.mul_add_mod]
      have hd := D (p + i) (by omega) (by omega) (by rw [hm]; exact hr)
      rw [hm] at hd
      exact le_of (Y01 _ hρ) (Y01 i hi) (fun h => hl.1 (hd.1 h))
  · intro i hi hr
    have hρ : M * q + i % q ≤ N := by have := Nat.mod_lt i hq; omega
    by_cases hgt : w < i
    · exact le_of (X01 i hi) (X01 _ hρ) (D i hgt hi hr).2
    · have hip : i < p := by omega
      have hl := h₁.link i hip
      have hm : (p + i) % q = i % q := by
        have : p + i = q * c + i := by omega
        rw [this, Nat.mul_add_mod]
      have hd := D (p + i) (by omega) (by omega) (by rw [hm]; exact hr)
      rw [hm] at hd
      exact le_of (X01 i hi) (X01 _ hρ) (fun h => hd.2 (hl.2 h))
  · have h1 : ∀ r ∈ range (a + 1), (Y (M * q + r) + (1 - X (M * q + r))) =
        (X' (a - r) + (1 - Y' (a - r))) := by
      intro r hr
      have hr' := mem_range.mp hr
      rw [hX' (a - r) (by omega), hY' (a - r) (by omega)]
      have : N - (a - r) = M * q + r := by omega
      rw [this]
    rw [Finset.sum_congr rfl h1]
    have h2 := Finset.sum_range_reflect (fun s => X' s + (1 - Y' s)) (a + 1)
    simp only [Nat.add_sub_cancel] at h2
    rw [h2]
    have h3 : ∀ s ∈ range (a + 1), (X' s + (1 - Y' s)) = 2 - (Y' s + (1 - X' s)) := fun s _ => by ring
    rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, hc₂]
    simp
    ring

end SkewRestorationClock.Domino
