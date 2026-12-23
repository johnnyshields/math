/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleBandDegree

/-!
# The weight count of a determinant term

A determinant term of a spliced board pairs each row position with a distinct column position.
Every entry `h_{x - y}` that is not a zero of the physical alphabet has `y ≤ x`, and carries the
weight `n` when `x - y = n p + w` with `n ≥ 1` and weight zero otherwise.  When the board has
one more terminal row than terminal column, the coarse positions sum to the number of
completed periods, and every terminal row sits below the overlap offset, no term has weight
above the number of completed periods minus one.
-/

namespace SkewRestorationBash

namespace PeriodBand

/-- The filtered weight of the entry `h_{x - y}` of the overlap raws `h_{n p + w}`, `n ≥ 1`. -/
def entryWeight (p w x y : ℕ) : ℕ :=
  if y ≤ x ∧ w + p ≤ x - y ∧ (x - y - w) % p = 0 then (x - y - w) / p else 0

theorem entryWeight_add_le {p w x y : ℕ} (hp : 0 < p) (hw : w < p) (hyx : y ≤ x) :
    entryWeight p w x y + y / p ≤ x / p := by
  unfold entryWeight
  split_ifs with h
  · have hn : x = y + ((x - y - w) / p * p + w) := by
      have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2.2)
      omega
    exact entry_weight_le hp hw hn
  · have := Nat.div_le_div_right (c := p) hyx
    omega

theorem entryWeight_add_lt {p w x y : ℕ} (hp : 0 < p) (hw : w < p) (hyx : y ≤ x)
    (hlt : x % p < w) (hb : y / p < x / p) : entryWeight p w x y + y / p < x / p := by
  unfold entryWeight
  split_ifs with h
  · have hn : x = y + ((x - y - w) / p * p + w) := by
      have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2.2)
      omega
    exact entry_weight_lt hp hw hn hlt
  · omega

/-- Every determinant term of the spliced board has weight at most the number of completed
periods minus one. -/
theorem permutation_weight_le {p w j : ℕ} (hp : 0 < p) (hw : w < p) {X Y : Finset ℕ}
    {σ : ℕ → ℕ} (hσ : Set.BijOn σ ↑X ↑Y) (hle : ∀ x ∈ X, σ x ≤ x)
    (hres : ∀ x ∈ X, j * p ≤ x → x % p < w)
    (hcard : (X.filter (j * p ≤ ·)).card = (Y.filter (j * p ≤ ·)).card + 1)
    (hsum : ∑ x ∈ X, x / p = ∑ y ∈ Y, y / p + j) :
    ∑ x ∈ X, entryWeight p w x (σ x) + 1 ≤ j := by
  -- a terminal row is paired with a column of an earlier period
  have hpig : ∃ x ∈ X, j * p ≤ x ∧ σ x < j * p := by
    by_contra hne
    push Not at hne
    have hmaps : ∀ x ∈ X.filter (j * p ≤ ·), σ x ∈ Y.filter (j * p ≤ ·) := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hσ.mapsTo hx'.1, hne x hx'.1 hx'.2⟩
    have hinj : Set.InjOn σ ↑(X.filter (j * p ≤ ·)) :=
      hσ.injOn.mono (fun x hx => (Finset.mem_filter.mp hx).1)
    have := Finset.card_le_card_of_injOn σ hmaps hinj
    omega
  obtain ⟨x₀, hx₀X, hx₀1, hx₀2⟩ := hpig
  have hterm : σ x₀ / p < x₀ / p := by
    have h1 : σ x₀ / p < j := (Nat.div_lt_iff_lt_mul hp).mpr hx₀2
    have h2 : j ≤ x₀ / p := (Nat.le_div_iff_mul_le hp).mpr hx₀1
    omega
  have hlt : ∑ x ∈ X, (entryWeight p w x (σ x) + σ x / p) < ∑ x ∈ X, x / p := by
    refine Finset.sum_lt_sum (fun x hx => entryWeight_add_le hp hw (hle x hx)) ⟨x₀, hx₀X, ?_⟩
    exact entryWeight_add_lt hp hw (hle x₀ hx₀X) (hres x₀ hx₀X hx₀1) hterm
  have hre : ∑ x ∈ X, σ x / p = ∑ y ∈ Y, y / p :=
    Finset.sum_nbij σ (fun a ha => hσ.mapsTo ha) hσ.injOn hσ.surjOn (fun _ _ => rfl)
  rw [Finset.sum_add_distrib, hre, hsum] at hlt
  omega

end PeriodBand

end SkewRestorationBash
