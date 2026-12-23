-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/ClippedRecord.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/ClippedRecord.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/ClippedRecord.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The clipped record of a denominator wave

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-gradient`, the paragraph on a denominator wave `G_ε = G + ε z^{(M-a) r + g}`.

In the record `z^{kr} G_ε` the wave column is `c = kr + e`.  Summing the record against the
quotient `H_ε = P / G_ε` over a finite set `Y` of source columns that contains every column of the
record of `G` below the row `N` gives
`∑_{y ∈ Y} [z^y](z^{kr} G_ε) h_{N - y}(ε) = [z^{N - kr}] P - ε [c ∉ Y, c ≤ N] h_{N - c}(ε)`.
When the row `N` lies below the wave column the omitted term is zero, so the clipped record of the
wave chart gives the same sum as the record of `P`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The coefficient of the shifted record `z^m F` at the column `y`. -/
theorem coeff_X_pow_mul_record (F : R⟦X⟧) (m y : ℕ) :
    coeff y (X ^ m * F) = if m ≤ y then coeff (y - m) F else 0 :=
  coeff_X_pow_mul' F m y

/-- **The full record sum.**  The untruncated sum of the record `z^m G'` against `H'` over the
columns `0 ≤ y ≤ N` is the coefficient of `z^N` in `z^m G' H'`. -/
theorem record_sum_full (G' H' P : R⟦X⟧) (hGH : G' * H' = P) (m N : ℕ) :
    ∑ y ∈ Finset.range (N + 1), (if m ≤ y then coeff (y - m) G' else 0) * coeff (N - y) H'
      = if m ≤ N then coeff (N - m) P else 0 := by
  have h1 : coeff N (X ^ m * G' * H') = if m ≤ N then coeff (N - m) P else 0 := by
    rw [mul_assoc, hGH, coeff_X_pow_mul']
  rw [← h1, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [coeff_X_pow_mul']

/-- **The clipped record identity.**  Let `G' = G + w z^e`, `G' H' = P`, and let `Y` be a finite set
of columns, all at most `N`, containing every column `y` with `m ≤ y ≤ N` and `[z^{y-m}] G ≠ 0`.
Then the record `z^m G'` clipped to `Y` and summed against `H'` is `[z^{N-m}] P` minus the
omitted wave column `w h_{N - m - e}`, which occurs exactly when the wave column `m + e ≤ N`
is not in `Y`. -/
theorem clipped_record (G H' P : R⟦X⟧) (w : R) (e : ℕ)
    (hGH : (G + monomial e w) * H' = P) (m N : ℕ) (Y : Finset ℕ) (hYN : ∀ y ∈ Y, y ≤ N)
    (hY : ∀ y, m ≤ y → y ≤ N → coeff (y - m) G ≠ 0 → y ∈ Y) :
    ∑ y ∈ Y, (if m ≤ y then coeff (y - m) (G + monomial e w) else 0) * coeff (N - y) H'
      = (if m ≤ N then coeff (N - m) P else 0)
        - (if m + e ∉ Y ∧ m + e ≤ N then w * coeff (N - (m + e)) H' else 0) := by
  classical
  have hfull := record_sum_full (G + monomial e w) H' P hGH m N
  have hsub : Y ⊆ Finset.range (N + 1) := fun y hy => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hYN y hy))
  have hsplit := Finset.sum_sdiff hsub
    (f := fun y => (if m ≤ y then coeff (y - m) (G + monomial e w) else 0) * coeff (N - y) H')
  rw [hfull] at hsplit
  have hrest : ∑ y ∈ Finset.range (N + 1) \ Y,
      (if m ≤ y then coeff (y - m) (G + monomial e w) else 0) * coeff (N - y) H'
      = if m + e ∉ Y ∧ m + e ≤ N then w * coeff (N - (m + e)) H' else 0 := by
    have hterm : ∀ y ∈ Finset.range (N + 1) \ Y,
        (if m ≤ y then coeff (y - m) (G + monomial e w) else 0) * coeff (N - y) H'
          = if y = m + e then w * coeff (N - (m + e)) H' else 0 := by
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_range] at hy
      by_cases hm : m ≤ y
      · have hG0 : coeff (y - m) G = 0 := by
          by_contra h
          exact hy.2 (hY y hm (by omega) h)
        rw [ite_eq_left hm, map_add, hG0, zero_add, coeff_monomial]
        by_cases hye : y = m + e
        · have : y - m = e := by omega
          rw [ite_eq_left this, ite_eq_left hye, hye]
        · have : ¬ (y - m = e) := by omega
          rw [ite_eq_right this, ite_eq_right hye]; simp
      · have : y ≠ m + e := by omega
        rw [ite_eq_right hm, ite_eq_right this]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases h : m + e ∈ Finset.range (N + 1) \ Y
    · rw [ite_eq_left h]
      rw [Finset.mem_sdiff, Finset.mem_range] at h
      rw [ite_eq_left ⟨h.2, by omega⟩]
    · rw [ite_eq_right h]
      rw [Finset.mem_sdiff, Finset.mem_range] at h
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact h ⟨by omega, h1⟩
  rw [hrest] at hsplit
  exact eq_sub_of_add_eq' hsplit

/-- **The omitted wave column vanishes below the wave.**  If the row `N` lies below the wave
column `m + e`, the clipped record of the wave chart gives the same sum as the record of `P`. -/
theorem clipped_record_below (G H' P : R⟦X⟧) (w : R) (e : ℕ)
    (hGH : (G + monomial e w) * H' = P) (m N : ℕ) (Y : Finset ℕ) (hYN : ∀ y ∈ Y, y ≤ N)
    (hY : ∀ y, m ≤ y → y ≤ N → coeff (y - m) G ≠ 0 → y ∈ Y) (hb : N < m + e) :
    ∑ y ∈ Y, (if m ≤ y then coeff (y - m) (G + monomial e w) else 0) * coeff (N - y) H'
      = if m ≤ N then coeff (N - m) P else 0 := by
  have h := clipped_record G H' P w e hGH m N Y hYN hY
  have hn : ¬ (m + e ∉ Y ∧ m + e ≤ N) := fun h2 => by have := h2.2; omega
  rwa [ite_eq_right hn, sub_zero] at h

end SkewRibbonRecognition.Comparison
