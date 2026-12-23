/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateRows.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateBracket
import SkewRestorationClock.Domino.PrivateStep

/-!
# `lem:two-input`: entry form and row reductions of the bracket

Formalizes the part of the proof of `lem:two-input` in `shields-2026-skew-restoration-clock.tex`
between `eq:private-bracket` and the Fourier tensor `eq:private-tensor`: the bracket
`[M_{Λ e_j}, P] e_l` as a sum over the outputs `k` of `Λ`, the vanishing of the upper reaches of a
list with a joint period divisible by `g`, and the restriction of the sum to `0 ≤ k ≤ b`, `g ∣ k`.

* `priv_reach_zero`, `posEntry_reach_zero`: an entry `P(a, b')` (output `a`, input `b'`) with `g ∤ a`
  and `b' - a ≥ c - 1` vanishes when `P` has a joint period `c` divisible by `g` at levels
  `v ≤ n`, `1 - c ≤ n` (translate the output to `[1 - c, -1]` and use the cut).
* `bracket_entry_form`: `[z^i](Y (P e_l) - P(Y e_l)) = ∑_k Y_k (P(i - k, l) - P(i, l + k))`, with
  negative rows zero.
* `bracket_restricted`: on a private row `i ≤ b` whose columns lie `c - 1` above `i` past `b`, the
  bracket identity of `bracket_identity` becomes a sum over `0 ≤ k ≤ b`, `g ∣ k`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- A level `v ≤ 1 - c`, `v ≤ n`, of a matrix with a joint period `c` (a multiple of `g`) vanishes at
every input whose output `y + v` is off the `g`-grid. -/
theorem priv_reach_zero {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g c : ℕ} {n : ℤ}
    (hgc : g ∣ c) (hc : 0 < c) (hJ : PrivJoint g c M n) {v : ℤ} (hv : v ≤ 1 - (c : ℤ)) (hvn : v ≤ n) :
    ∀ y : ℕ, ¬ (g : ℤ) ∣ ((y : ℤ) + v) → sLevel M v y = 0 := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hy
    by_cases hneg : (y : ℤ) + v < 0
    · unfold sLevel
      rw [if_neg]
      have : (y % p : ℕ) ≤ y := Nat.mod_le y p
      omega
    · have hne : (y : ℤ) + v ≠ 0 := fun h => hy (h ▸ dvd_zero _)
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + c := ⟨y - c, by omega⟩
      have hpriv : ¬ (g : ℤ) ∣ ((y' : ℤ) + v) := fun h =>
        hy (by
          push_cast
          rw [add_right_comm]
          exact dvd_add h (Int.natCast_dvd_natCast.2 hgc))
      rw [hJ v y' hvn hpriv]
      exact ih y' (by omega) hpriv

theorem posEntry_reach_zero {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g c : ℕ} {n : ℤ}
    (hp : 0 < p) (hgc : g ∣ c) (hc : 0 < c) (hJ : PrivJoint g c M n) (hn : 1 - (c : ℤ) ≤ n)
    {a b' : ℕ} (hab : a + c ≤ b' + 1) (ha : ¬ g ∣ a) :
    coeff a (cycApply M (X ^ b')) = 0 := by
  rw [coeff_cycApply_monomial hp]
  refine priv_reach_zero hgc hc hJ (by omega) (by omega) b' ?_
  intro h
  apply ha
  have e : (b' : ℤ) + ((a : ℤ) - b') = a := by ring
  rw [e] at h
  exact Int.natCast_dvd_natCast.1 h

/-- **Entry form of the bracket** on row `i`: with negative rows zero,
`[z^i](Y (P e_l) - P(Y e_l)) = ∑_k Y_k (P(i - k, l) - P(i, l + k))`. -/
theorem bracket_entry_form (hp : 0 < p) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (Y : LambdaField⟦X⟧) (l i N : ℕ) (hN : i + p ≤ N) :
    coeff i (Y * cycApply P (X ^ l) - cycApply P (Y * X ^ l)) =
      ∑ k ∈ Finset.range N, coeff k Y *
        ((if k ≤ i then coeff (i - k) (cycApply P (X ^ l)) else 0) -
          coeff i (cycApply P (X ^ (k + l)))) := by
  rw [map_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_cycApply_sum hp P Y (X ^ l) i]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.sum_subset (Finset.range_subset_range.2 (show i + 1 ≤ N by omega))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_pos (by simpa [Nat.lt_succ_iff] using hk)]
    · intro k _ hk
      rw [if_neg (by simpa using hk), mul_zero]
  · rw [← Finset.sum_subset (Finset.range_subset_range.2 hN)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add]
    · intro k _ hk
      have hk' : i + p ≤ k := by simpa using hk
      rw [coeff_cycApply_monomial hp]
      rw [sLevel_zero_of_le hp P (by omega), mul_zero]

/-- **The bracket restricted to the retained outputs** (`eq:private-bracket` before the Fourier step).
On a private row `i ≤ b` with `i + c ≤ j + b + 2` and `i + c ≤ l + b + 2`, where `P` has a joint period `c`, a multiple of `g`,
the two brackets of `bracket_identity` sum over the outputs `0 ≤ k ≤ b`, `g ∣ k` of `Λ` alone:
`∑_k Λ(k,j) (P(i-k,l) - P(i,l+k)) + Λ(k,l) (P(i-k,j) - P(i,j+k)) = 0`. -/
theorem bracket_restricted (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {b g c : ℕ}
    {n : ℤ} (j l : ℕ)
    (hpos : ∀ k i : ℕ, ¬ g ∣ i → i ≤ b → coeff i (cycApply P (X ^ k)) = coeff i (cycApply Q (X ^ k)))
    (hgc : g ∣ c) (hc : 0 < c) (hJ : PrivJoint g c P n) (hn : 1 - (c : ℤ) ≤ n)
    {i : ℕ} (hib : i ≤ b) (hig : ¬ g ∣ i) (hbj : i + c ≤ j + b + 2) (hbl : i + c ≤ l + b + 2)
    (hbi : coeff i ((cycApply P (X ^ j) - cycApply Q (X ^ j)) * cycApply P (X ^ l) -
        cycApply P ((cycApply P (X ^ j) - cycApply Q (X ^ j)) * X ^ l) +
      ((cycApply P (X ^ l) - cycApply Q (X ^ l)) * cycApply P (X ^ j) -
        cycApply P ((cycApply P (X ^ l) - cycApply Q (X ^ l)) * X ^ j))) = 0) :
    ∑ k ∈ (Finset.range (b + 1)).filter (fun k => g ∣ k),
      (coeff k (cycApply P (X ^ j) - cycApply Q (X ^ j)) *
          ((if k ≤ i then coeff (i - k) (cycApply P (X ^ l)) else 0) -
            coeff i (cycApply P (X ^ (k + l)))) +
        coeff k (cycApply P (X ^ l) - cycApply Q (X ^ l)) *
          ((if k ≤ i then coeff (i - k) (cycApply P (X ^ j)) else 0) -
            coeff i (cycApply P (X ^ (k + j))))) = 0 := by
  rw [map_add, bracket_entry_form hp P _ l i (i + p + b + 1) (by omega),
    bracket_entry_form hp P _ j i (i + p + b + 1) (by omega), ← Finset.sum_add_distrib] at hbi
  refine Eq.trans ?_ hbi
  refine Finset.sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
  · have := (Finset.mem_filter.1 hk).1
    simp only [Finset.mem_range] at this ⊢
    omega
  · have hk1 : k < i + p + b + 1 := Finset.mem_range.1 hk
    have hΛ' : ∀ m a : ℕ, a ≤ b → ¬ g ∣ a →
        coeff a (cycApply P (X ^ m) - cycApply Q (X ^ m)) = 0 := fun m a ha hga => by
      rw [map_sub, hpos m a hga ha, sub_self]
    by_cases hkb : k ≤ b
    · have hgk : ¬ g ∣ k := fun h => hk' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩)
      rw [hΛ' j k hkb hgk, hΛ' l k hkb hgk]
      ring
    · have e1 : coeff i (cycApply P (X ^ (k + l))) = 0 :=
        posEntry_reach_zero hp hgc hc hJ hn (by omega) hig
      have e2 : coeff i (cycApply P (X ^ (k + j))) = 0 :=
        posEntry_reach_zero hp hgc hc hJ hn (by omega) hig
      rw [e1, e2, if_neg (by omega), if_neg (by omega)]
      ring

/-- The cost arithmetic of the proof of `lem:two-input`: at cost `C = i - j - l ≤ T` with `j, l < m`
and `b ≥ 2m - 2 + T`, every output `k > b` has the column `l + k` (and `j + k`) at least `m - 1`
above the row `i`. -/
theorem reach_arith {i j l C T m b : ℕ} (hi : i = C + j + l) (hC : C ≤ T) (hj : j < m) (hl : l < m)
    (hb : 2 * m - 2 + T ≤ b) : i + m ≤ j + b + 2 ∧ i + m ≤ l + b + 2 := by
  omega

end SkewRestorationClock.Domino
