/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2D2mTemplate.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2D2mMasks
import SkewRestorationClock.Domino.PrivateWalk3

/-!
# `d = 2m`: the folded union is a template

`prop:private-period`, `d = 2m`: "Their repeated length-`m` word of excess one bounds the union,
giving period `m` ...".  Masks `A`, `B` of the union at `d = 2μ` that are invariant under `+ μ`
and whose walk has exactly the two rises `0`, `μ` per period (excess two) fold to masks modulo `μ`
with `|A_μ| + |B_μ| = μ + 1`, i.e. `StripTmpl S μ`.

* `card_double`: an `μ`-periodic subset of `[0, 2μ)` has twice the cardinality of its fold;
* `stripMasks_fold`: `StripMasks S μ` is the fold of `StripMasks S d`;
* `d2m_tmpl`: the template at `μ`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries Finset

open Classical

theorem card_double {μ : ℕ} (hμ : 0 < μ) {X : Finset ℕ} (hX : ∀ a ∈ X, a < 2 * μ)
    (hinv : ∀ k, k % (2 * μ) ∈ X ↔ (k + μ) % (2 * μ) ∈ X) :
    X.card = 2 * (X.image fun a => a % μ).card := by
  have himg : X.image (fun a => a % μ) = X.filter (· < μ) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, Nat.mod_lt _ hμ⟩
      by_cases hlt : a < μ
      · rwa [Nat.mod_eq_of_lt hlt]
      · have h1 := (hinv (a - μ + 0)).2
        have haμ : a % μ = a - μ := by
          have : a < 2 * μ := hX a ha
          rw [show a = (a - μ) + μ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [haμ]
        have h2 : (a - μ + μ) % (2 * μ) = a % (2 * μ) := by congr 1; omega
        have h3 : (a - μ) % (2 * μ) = a - μ := Nat.mod_eq_of_lt (by have := hX a ha; omega)
        have h4 : a % (2 * μ) = a := Nat.mod_eq_of_lt (hX a ha)
        have := h1
        rw [add_zero, h2, h4, h3] at this
        exact this ha
    · rintro ⟨hy, hyμ⟩
      exact ⟨y, hy, Nat.mod_eq_of_lt hyμ⟩
  rw [himg]
  have hsplit := Finset.card_filter_add_card_filter_not (s := X) (fun a => a < μ)
  have hhi : (X.filter fun a => ¬ a < μ).card = (X.filter fun a => a < μ).card := by
    refine Finset.card_bij (fun a _ => a - μ) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      obtain ⟨haX, hanμ⟩ := ha
      have h1 := (hinv (a - μ)).2
      have h2 : (a - μ + μ) % (2 * μ) = a := by
        rw [show a - μ + μ = a by omega]; exact Nat.mod_eq_of_lt (hX a haX)
      have h3 : (a - μ) % (2 * μ) = a - μ := Nat.mod_eq_of_lt (by have := hX a haX; omega)
      rw [h2, h3] at h1
      exact ⟨h1 haX, by have := hX a haX; omega⟩
    · intro a ha b hb hab
      simp only [Finset.mem_filter] at ha hb
      omega
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨y + μ, ?_, by omega⟩
      simp only [Finset.mem_filter]
      have h1 := (hinv y).1
      have h3 : y % (2 * μ) = y := Nat.mod_eq_of_lt (by omega)
      rw [h3] at h1
      have h2 : (y + μ) % (2 * μ) = y + μ := Nat.mod_eq_of_lt (by omega)
      rw [h2] at h1
      exact ⟨h1 hy.1, by omega⟩
  omega

theorem stripMasks_fold {p : ℕ} (S : AnyStrip LambdaField p jtSeries) {d μ : ℕ} (hμd : μ ∣ d) :
    (StripMasks S μ).1 = (StripMasks S d).1.image (fun a => a % μ) ∧
      (StripMasks S μ).2 = (StripMasks S d).2.image (fun a => a % μ) := by
  have hmm : ∀ k : ℕ, k % d % μ = k % μ := fun k => Nat.mod_mod_of_dvd k hμd
  cases S with
  | inp S' =>
    refine ⟨?_, ?_⟩ <;>
    · simp only [StripMasks, Finset.image_union, Finset.image_image, Function.comp_def,
        Finset.image_singleton, hmm]
  | out S' =>
    refine ⟨?_, ?_⟩ <;>
    · simp only [StripMasks, Finset.image_union, Finset.image_image, Function.comp_def,
        Finset.image_singleton, hmm]

/-- **`d = 2μ`: the fold of the union is a template at `μ`.** -/
theorem d2m_tmpl {p : ℕ} (S : AnyStrip LambdaField p jtSeries) {d μ : ℕ} (hd : d = 2 * μ)
    (hμ : 0 < μ)
    (hfirst : ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d (StripMasks S d).1 (StripMasks S d).2 s)
    (hris : ∀ k, IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) k ↔ μ ∣ k)
    (hinvA : ∀ k, k % d ∈ (StripMasks S d).1 ↔ (k + μ) % d ∈ (StripMasks S d).1)
    (hinvB : ∀ k, k % d ∈ (StripMasks S d).2 ↔ (k + μ) % d ∈ (StripMasks S d).2) :
    StripTmpl S μ := by
  have hd0 : 0 < d := by omega
  set A := (StripMasks S d).1 with hA
  set B := (StripMasks S d).2 with hB
  obtain ⟨hAlt, hBlt⟩ := StripMasks_lt S hd0
  have hwin := rises_window_count (walkW_step_le d A B) (walkW_add_period d A B hd0)
    (walkW_zero d A B) (walkW_pos_of_first d A B hd0 hfirst) hd0 0
  have hset : (Finset.range d).filter (fun i => IsRise (walkW d A B) (0 + i)) = {0, μ} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, zero_add, hris, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hi, ⟨c, hc⟩⟩
      rcases Nat.lt_or_ge c 2 with h | h
      · interval_cases c
        · left; omega
        · right; omega
      · nlinarith
    · rintro (rfl | rfl)
      · exact ⟨by omega, dvd_zero _⟩
      · exact ⟨by omega, dvd_rfl⟩
  rw [hset, Finset.card_pair (by omega)] at hwin
  have hWd := hfirst d hd0 le_rfl
  have hW2 : walkW d A B d = 2 := by omega
  have hcnt : ∀ X : Finset ℕ, (∀ a ∈ X, a < d) →
      ((Finset.range d).filter fun j => j % d ∈ X) = X := by
    intro X hX
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, hjX⟩
      rwa [Nat.mod_eq_of_lt hj] at hjX
    · intro hj
      exact ⟨hX j hj, by rwa [Nat.mod_eq_of_lt (hX j hj)]⟩
  rw [walkW_eq, hcnt A hAlt, hcnt B hBlt] at hW2
  have hsum : A.card + B.card = d + 2 := by omega
  have hdA := card_double hμ (X := A) (by rw [← hd]; exact hAlt) (by rw [← hd]; exact hinvA)
  have hdB := card_double hμ (X := B) (by rw [← hd]; exact hBlt) (by rw [← hd]; exact hinvB)
  obtain ⟨e1, e2⟩ := stripMasks_fold S (show μ ∣ d from ⟨2, by omega⟩)
  rw [StripTmpl_iff, e1, e2, ← hA, ← hB]
  omega

end SkewRestorationClock.Compensation
