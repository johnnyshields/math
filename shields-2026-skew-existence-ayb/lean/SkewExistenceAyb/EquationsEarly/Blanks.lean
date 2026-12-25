/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Blank intervals of an odd cyclic list

Formalizes `shields-2026-skew-existence-ayb.tex`, `eq:outer-blank` (`subsec:two-boxes`) and the
period bounds of `eq:pulse-blanks` (`subsec:pulse-padding`), as statements on a list on `ℤ/d`
which is odd about a center.
-/

namespace SkewExistenceAyb.EquationsEarly

variable {K : Type*} [Field K] [CharZero K]

/-- A nonzero list on `ℤ/d`, odd about `c` and vanishing on an interval of length `len`, has
`len + 2 ≤ d`. -/
theorem odd_blank_le {d : ℕ} [NeZero d] {f : ZMod d → K} {c a : ZMod d} {len : ℕ}
    (odd : ∀ z, f (c - z) = -f z)
    (blank : ∀ k < len, f (a + k) = 0) (hf : ∃ z, f z ≠ 0) : len + 2 ≤ d := by
  classical
  obtain ⟨z, hz⟩ := hf
  have out : ∀ w, f w ≠ 0 → ∀ k < len, w ≠ a + (k : ℕ) := fun w hw k hk e =>
    hw (e ▸ blank k hk)
  have hlen : len < d := by
    by_contra h
    have := ZMod.val_lt (z - a)
    refine out z hz (z - a).val (by omega) ?_
    rw [ZMod.natCast_zmod_val]; ring
  have hne : c - z ≠ z := by
    intro e
    have h := odd z
    rw [e] at h
    exact hz (CharZero.eq_neg_self_iff.1 h)
  have hcz : f (c - z) ≠ 0 := by rw [odd]; exact neg_ne_zero.2 hz
  set S := (Finset.range len).image fun k : ℕ => a + (k : ZMod d) with hS
  have card : S.card = len := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    have := (ZMod.natCast_eq_natCast_iff' i j d).1 (add_left_cancel e)
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have notMem : ∀ w, f w ≠ 0 → w ∉ S := by
    intro w hw hm
    obtain ⟨k, hk, e⟩ := Finset.mem_image.1 hm
    exact out w hw k (Finset.mem_range.1 hk) e.symm
  have h2 : (insert z (insert (c - z) S)).card = len + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (notMem _ hcz), card]
    rw [Finset.mem_insert, not_or]
    exact ⟨hne.symm, notMem _ hz⟩
  have := Finset.card_le_univ (insert z (insert (c - z) S))
  rwa [h2, ZMod.card] at this

/-- **`eq:pulse-blanks`, first row** (`a = -δ`).  A nonzero list of period `d`, odd about `δ` and
blank on `[-e, δ + e]`, has `d ≥ 2e + δ + 3`. -/
theorem pulse_blanks_neg {d δ e : ℕ} [NeZero d] {f : ZMod d → K}
    (odd : ∀ z, f (δ - z) = -f z) (blank : ∀ k : ℤ, -(e : ℤ) ≤ k → k ≤ δ + e → f k = 0)
    (hf : ∃ z, f z ≠ 0) : 2 * e + δ + 3 ≤ d := by
  have := odd_blank_le (c := (δ : ZMod d)) (a := -(e : ZMod d)) (len := δ + 2 * e + 1) odd
    (fun k hk => by
      have := blank (-(e : ℤ) + k) (by omega) (by omega)
      simpa using this) hf
  omega

/-- **`eq:pulse-blanks`, second row at `d ∣ u`** (`a = u`).  A nonzero list of period `d`, odd
about `-u` and blank on `[-e, -u - 1]` and `[1, e - u]`, has `d ≥ 2 (e - u) + 3`. -/
theorem pulse_blanks_pos {d u e : ℕ} [NeZero d] {f : ZMod d → K} (hdu : d ∣ u) (hue : u ≤ e)
    (odd : ∀ z, f (-(u : ZMod d) - z) = -f z)
    (left : ∀ k : ℤ, -(e : ℤ) ≤ k → k ≤ -(u : ℤ) - 1 → f k = 0)
    (right : ∀ k : ℤ, 1 ≤ k → k ≤ (e : ℤ) - u → f k = 0)
    (hf : ∃ z, f z ≠ 0) : 2 * (e - u) + 3 ≤ d := by
  have hu : (u : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff u d).2 hdu
  have odd0 : ∀ z, f (0 - z) = -f z := fun z => by simpa [hu] using odd z
  have h0 : f 0 = 0 := by
    have := odd0 0
    rw [sub_zero] at this
    exact CharZero.eq_neg_self_iff.1 this
  have := odd_blank_le (c := (0 : ZMod d)) (a := -((e - u : ℕ) : ZMod d))
    (len := 2 * (e - u) + 1) odd0 (fun k hk => by
      have key : ∀ m : ℤ, -((e - u : ℕ) : ℤ) ≤ m → m ≤ (e - u : ℕ) → f m = 0 := by
        intro m h1 h2
        rcases lt_trichotomy m 0 with hm | hm | hm
        · have := left (m - u) (by omega) (by omega)
          simpa [hu] using this
        · rw [hm, Int.cast_zero]; exact h0
        · exact right m (by omega) (by omega)
      have := key (-((e - u : ℕ) : ℤ) + k) (by omega) (by omega)
      simpa only [Int.cast_add, Int.cast_neg, Int.cast_natCast] using this) hf
  omega

/-- **`eq:outer-blank`, the consequence at `B_0 ≠ 0`.**  A list on `ℤ/L` odd about `ρ < L`, blank
on `[-e, -1]` and `[ρ + 1, ρ + e]`, and nonzero at `0`, has `0 < ρ` and
`ρ + e < L`. -/
theorem outer_blank_center {L ρ e : ℕ} {B : ZMod L → K} (hρ : ρ < L)
    (odd : ∀ z, B (ρ - z) = -B z) (right : ∀ k : ℕ, 1 ≤ k → k ≤ e → B (ρ + k) = 0)
    (h0 : B 0 ≠ 0) : 0 < ρ ∧ ρ + e < L := by
  constructor
  · refine Nat.pos_of_ne_zero fun c => h0 ?_
    have := odd 0
    rw [c, Nat.cast_zero, sub_zero] at this
    exact CharZero.eq_neg_self_iff.1 this
  · by_contra c
    refine h0 ?_
    have := right (L - ρ) (by omega) (by omega)
    rwa [← Nat.cast_add, show ρ + (L - ρ) = L by omega, ZMod.natCast_self] at this

end SkewExistenceAyb.EquationsEarly
