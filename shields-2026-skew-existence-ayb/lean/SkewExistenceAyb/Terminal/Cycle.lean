/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Cyclic facts used below the projected end

The loss used at the regular positions of `subsec:projected-grid`, and the bound on a blank
strip used in `subsec:negative-renewal`.
-/

namespace SkewExistenceAyb.Terminal

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- **The loss of `subsec:projected-grid`.**  Let `f` on `ℤ/d` be odd about `δ`
and let `i` not be a period of `f`.  Then there is `x` with `f x ≠ 0`, `f x ≠ f (x - i)` and
`x ≠ i + δ`.  A single loss at `i + δ` would be paired by reflection with a gain of the opposite
level, without a loss of that level. -/
theorem exists_loss {d : ℕ} [NeZero d] {f : ZMod d → K} {δ i : ZMod d}
    (odd : ∀ x, f (δ - x) = -f x) (notPer : ∃ x, f x ≠ f (x - i)) :
    ∃ x, f x ≠ 0 ∧ f x ≠ f (x - i) ∧ x ≠ i + δ := by
  classical
  by_contra h
  have only : ∀ x, f x ≠ 0 → f x ≠ f (x - i) → x = i + δ := fun x h1 h2 =>
    by_contra fun h3 => h ⟨x, h1, h2, h3⟩
  -- a level which is kept by every one of its points is also gained nowhere
  have card : ∀ c : K, (∀ x, f x = c → f (x - i) = c) → ∀ x, f (x - i) = c → f x = c := by
    intro c keep x hx
    let S := univ.filter fun x => f x = c
    let T := univ.filter fun x => f (x - i) = c
    have sub : S ⊆ T := fun x hx => by
      simp only [S, T, mem_filter, mem_univ, true_and] at hx ⊢
      exact keep x hx
    have eq : T.card ≤ S.card := by
      refine card_le_card_of_injOn (fun x => x - i) (fun x hx => ?_) fun a _ b _ h =>
        sub_left_injective h
      simpa [S, T] using hx
    have := eq_of_subset_of_card_le sub eq
    have hx' : x ∈ T := by simpa [T] using hx
    rw [← this] at hx'
    simpa [S] using hx'
  -- there is a loss at a nonzero level
  have loss : ∃ x, f x ≠ 0 ∧ f x ≠ f (x - i) := by
    by_contra none
    have keep : ∀ x, f x ≠ 0 → f (x - i) = f x := fun x hx =>
      (by_contra fun h => none ⟨x, hx, Ne.symm h⟩)
    obtain ⟨x, hx⟩ := notPer
    have x0 : f x = 0 := by_contra fun c => hx (keep x c).symm
    have y0 : f (x - i) ≠ 0 := fun c => hx (x0.trans c.symm)
    have := card (f (x - i)) (fun z hz => (keep z (hz ▸ y0)).trans hz) x rfl
    exact hx (this.symm ▸ rfl)
  obtain ⟨a, a0, ha⟩ := loss
  have ae := only a a0 ha
  set c := f a with hc
  have keepNeg : ∀ x, f x = -c → f (x - i) = -c := by
    intro x hx
    by_contra hne
    have x0 : f x ≠ 0 := by rw [hx]; exact neg_ne_zero.2 a0
    have := only x x0 (by rw [hx]; exact Ne.symm hne)
    rw [this, ← ae, ← hc] at hx
    exact a0 (CharZero.eq_neg_self_iff.1 hx)
  -- so no point gains `-c`, and by reflection no point loses `c`
  have keep : ∀ x, f x = c → f (x - i) = c := by
    intro x hx
    have h1 : f (δ + i - x - i) = -c := by
      rw [show δ + i - x - i = δ - x by ring, odd, hx]
    have h2 := card (-c) keepNeg (δ + i - x) h1
    rw [show δ + i - x = δ - (x - i) by ring, odd] at h2
    exact neg_injective h2
  exact ha (keep a rfl).symm

/-- A list of period `l` which vanishes on `l` consecutive integers is zero. -/
theorem eq_zero_of_consecutive {α : Type*} [Zero α] {f : ℤ → α} {l a : ℤ} (hl : 0 < l)
    (per : Function.Periodic f l) (blank : ∀ x, a ≤ x → x < a + l → f x = 0) (x : ℤ) :
    f x = 0 := by
  have h : f (a + (x - a) % l) = f x := by
    have h : a + (x - a) % l = x - ((x - a) / l) * l := by
      have := Int.emod_add_mul_ediv (x - a) l
      linarith
    rw [h]
    exact per.sub_int_mul_eq _
  rw [← h]
  exact blank _ (by have := Int.emod_nonneg (x - a) hl.ne'; omega)
    (by have := Int.emod_lt_of_pos (x - a) hl; omega)

/-- **The first test of `subsec:negative-renewal`.**  A nonzero list of period `l₁ ≤ e`, blank on
`[-e, -α - 1]`, forces `0 < α` and `e - α < l₁`. -/
theorem negative_renewal_age {α' : Type*} [Zero α'] {f : ℤ → α'} {l e α : ℤ} (hl : 0 < l)
    (le : l ≤ e) (per : Function.Periodic f l) (blank : ∀ x, -e ≤ x → x ≤ -α - 1 → f x = 0)
    (ne : ∃ x, f x ≠ 0) : 0 < α ∧ e - α < l := by
  have short : e - α < l := by
    by_contra h
    obtain ⟨x, hx⟩ := ne
    exact hx (eq_zero_of_consecutive hl per (a := -e) (fun x h1 h2 => blank x h1 (by omega)) x)
  exact ⟨by omega, short⟩

end SkewExistenceAyb.Terminal
