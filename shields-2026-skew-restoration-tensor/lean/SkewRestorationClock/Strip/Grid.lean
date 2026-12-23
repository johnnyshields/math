/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Grid.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Grid shifts of a series

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`): "Grid shifts preserve every fixed zero of either signal.  At the ports the trial
signals are `a_0 l_j` and `b_0 [cl]_j`, using ordinary series multiplication in the coarse
variable."

`gridExpand p l` is the series `l(z^p)`.  The coefficient of `G · l(z^p)` at `j p + r`, `r < p`, is
the convolution of the coarse series `l` with the residue class `r` of `G`
(`coeff_mul_gridExpand`).  Three consequences used for the zero conditions of a trial signal:

* `coeff_mul_gridExpand_eq_zero`: a residue class of `G` vanishing up to `j` gives zero;
* `coeff_mul_gridExpand_first`: a residue class of `G` vanishing except at the index `0` (the
  first sequence `a_0, 0, …` of a row strip) gives `G_r · l_j`;
* `coeff_mul_gridExpand_second`: a residue class normalized as `b_0 c_j` (the second sequence)
  gives `b_0 [c l]_j`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open PowerSeries Finset

variable {K : Type*} [Field K]

/-- The series `l(z^p)`: the coefficient `l_i` sits at the degree `i p`. -/
noncomputable def gridExpand (p : ℕ) (l : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk fun n => if p ∣ n then coeff (n / p) l else 0

/-- `gridExpand` is Mathlib's `PowerSeries.expand`, an algebra homomorphism. -/
theorem gridExpand_eq_expand {p : ℕ} (hp : p ≠ 0) (l : K⟦X⟧) :
    gridExpand p l = PowerSeries.expand p hp l := by
  ext n
  simp [gridExpand, PowerSeries.coeff_expand, coeff_mk]

theorem coeff_gridExpand_mul_left {p : ℕ} (hp : 0 < p) (l : K⟦X⟧) (i : ℕ) :
    coeff (i * p) (gridExpand p l) = coeff i l := by
  simp [gridExpand, coeff_mk, Nat.mul_div_cancel _ hp]

theorem coeff_gridExpand_of_not_dvd {p : ℕ} (l : K⟦X⟧) {n : ℕ} (h : ¬ p ∣ n) :
    coeff n (gridExpand p l) = 0 := by
  simp [gridExpand, coeff_mk, h]

/-- **The coefficient of `G · l(z^p)` at `j p + r`** is the convolution of `l` with the residue
class `r` of `G`. -/
theorem coeff_mul_gridExpand {p : ℕ} (hp : 0 < p) (G l : K⟦X⟧) (j r : ℕ) (hr : r < p) :
    coeff (j * p + r) (G * gridExpand p l) =
      ∑ i ∈ range (j + 1), coeff i l * coeff ((j - i) * p + r) G := by
  classical
  rw [mul_comm G (gridExpand p l), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a (gridExpand p l) * coeff b G) (j * p + r)]
  have hsub : ∑ a ∈ (range (j + 1)).image (· * p),
      coeff a (gridExpand p l) * coeff (j * p + r - a) G =
      ∑ a ∈ range (j * p + r + 1), coeff a (gridExpand p l) * coeff (j * p + r - a) G := by
    refine Finset.sum_subset ?_ ?_
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      have := Finset.mem_range.mp hi
      simp only [Finset.mem_range]
      nlinarith
    · intro a ha hna
      by_cases hd : p ∣ a
      · obtain ⟨i, rfl⟩ := hd
        have hi : i ≤ j := by
          by_contra hij
          have h1 : (j + 1) * p ≤ i * p := Nat.mul_le_mul_right p (by omega)
          have h2 := Finset.mem_range.mp ha
          rw [mul_comm p i] at h2
          nlinarith
        exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), by ring⟩) hna
      · rw [coeff_gridExpand_of_not_dvd _ hd, zero_mul]
  rw [← hsub, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hp h)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := by have := Finset.mem_range.mp hi; omega
  rw [coeff_gridExpand_mul_left hp]
  have : j * p + r - i * p = (j - i) * p + r := by
    have : j * p = (j - i) * p + i * p := by rw [← Nat.add_mul]; congr 1; omega
    omega
  rw [this]

/-- A residue class of `G` that vanishes up to the index `j` gives a zero coefficient. -/
theorem coeff_mul_gridExpand_eq_zero {p : ℕ} (hp : 0 < p) (G l : K⟦X⟧) (j r : ℕ) (hr : r < p)
    (hG : ∀ i ≤ j, coeff (i * p + r) G = 0) : coeff (j * p + r) (G * gridExpand p l) = 0 := by
  rw [coeff_mul_gridExpand hp G l j r hr]
  exact Finset.sum_eq_zero fun i hi => by rw [hG (j - i) (Nat.sub_le _ _), mul_zero]

/-- **First sequence.**  If the residue class `r` of `G` vanishes at the indices `1, …, j`, then
the coefficient at `j p + r` is `G_r l_j`. -/
theorem coeff_mul_gridExpand_first {p : ℕ} (hp : 0 < p) (G l : K⟦X⟧) (j r : ℕ) (hr : r < p)
    (hG : ∀ i, 1 ≤ i → i ≤ j → coeff (i * p + r) G = 0) :
    coeff (j * p + r) (G * gridExpand p l) = coeff r G * coeff j l := by
  rw [coeff_mul_gridExpand hp G l j r hr, Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro i hi hne
    have hij : i < j := lt_of_le_of_ne (by have := Finset.mem_range.mp hi; omega) hne
    rw [hG (j - i) (by omega) (Nat.sub_le _ _), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) h

/-- **Second sequence.**  If the residue class `r` of `G` is `σ_i = G_{ip+r}` with `σ_0 ≠ 0` and
`H_c` is the series with coefficients `σ_i / σ_0`, then the coefficient at `j p + r` is
`σ_0 [H_c l]_j`. -/
theorem coeff_mul_gridExpand_second {p : ℕ} (hp : 0 < p) (G l Hc : K⟦X⟧) (j r : ℕ) (hr : r < p)
    (hσ : coeff r G ≠ 0) (hHc : ∀ i, coeff i Hc = coeff (i * p + r) G / coeff r G) :
    coeff (j * p + r) (G * gridExpand p l) = coeff r G * coeff j (Hc * l) := by
  rw [coeff_mul_gridExpand hp G l j r hr, mul_comm Hc l, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a l * coeff b Hc) j,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hHc]
  field_simp

end SkewRestorationClock.Strip
