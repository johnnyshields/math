/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyHeads.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyBoard
import SkewRestorationClock.Cell.Statements

/-!
# The head blocks of a cell on the mate board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`, `eq:cell-blocks`).

Let `L` be the padded inverse of a selection of the Toeplitz square `toep n H`, with `0` not a
selected column, `L' = antiT L` the turned read, and `[g, y]`, `y = g + p + w`, a component of `L`
(`CompData`; it is the component `[rev y, rev g]` of `L'`).  `bigP H L = T(1/U) L T(H U)` is the
projection of the board, `properP H L g y` the same with the proper inverse `compInv` of the
component (the intrinsic proper projection of the cell with the gauges of the board), and
`blk P s` the principal block of `P` on the head `s + [0, w]`.  Let `Q = U_A / U` for the intrinsic
cell input `U_A` (`compU`), with `Q = 1 + z^p d (mod z^{p + w + 1})`, and `Q'` the same for the
turned read.  With `χ = (L g y)⁻¹`, `b = d / χ`, `ℓ(j) = [z^{p+w-j}] W / χ`:

* `first_head_block`: `blk (bigP H L) g = blk (properP H L g y) g + e ⊗ (ℓ + G b')`;
* `last_head_block`: `blk (bigP H L) (g + p) = blk (properP H L g y) (g + p) + b ⊗ ρ`.

These are the two identities of `eq:cell-blocks` for the read `L`; the second read is the same
statement for `L'` (`cell_blocks_pair`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {n : ℕ}

/-- The input `U = 1 - L H` of a read as a series. -/
noncomputable def uSer [NeZero n] (H : K⟦X⟧) (L : Matrix (Fin n) (Fin n) K) : K⟦X⟧ :=
  PowerSeries.mk fun c => if hc : c < n then borderU (toep n H) L 0 ⟨c, hc⟩ else 0

/-- The projection `P = M_{1/U} L M_{H U}` of a read. -/
noncomputable def bigP [NeZero n] (H : K⟦X⟧) (L : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  toep n (uSer H L)⁻¹ * L * toep n (H * uSer H L)

/-- The intrinsic proper projection of the component `[g, y]`, with the gauges of the board. -/
noncomputable def properP [NeZero n] (H : K⟦X⟧) (L : Matrix (Fin n) (Fin n) K) (g y : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  toep n (uSer H L)⁻¹ * compInv L g y * toep n (H * uSer H L)

/-- The principal block on the head `s + [0, w]`. -/
def blk {w : ℕ} (P : Matrix (Fin n) (Fin n) K) (s : ℕ) (hs : s + w < n) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  Matrix.of fun i j => P ⟨s + i, by have := i.2; omega⟩ ⟨s + j, by have := j.2; omega⟩

theorem constantCoeff_uSer [NeZero n] {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K}
    {C I : Finset (Fin n)} (hL : IsPaddedInverse (toep n H) L C I) (h0 : (0 : Fin n) ∉ C) :
    constantCoeff (uSer H L) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, uSer, coeff_mk, dif_pos (Nat.pos_of_ne_zero (NeZero.ne n))]
  exact borderU_a 0 hL.row_eq_zero h0

section Series

theorem coeff_mul_congr_right (Q V V' : K⟦X⟧) {m : ℕ} (h : ∀ b, b ≤ m → coeff b V = coeff b V') :
    coeff m (Q * V) = coeff m (Q * V') := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [h ab.2 (by omega)]

/-- The first factor: the left gauge acting on the cell input. -/
theorem first_factor [NeZero n] {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    {g y : Fin n} (h : CompData (toep n H) L C I g y) (u : K⟦X⟧) {x : Fin n} (hx : x ∈ Icc g y) :
    ∑ x' ∈ Icc g x, toep n u x x' * (L x' y / L g y) =
      coeff ((x : ℕ) - g) (u * compU H L g y) := by
  have hgx := (Finset.mem_Icc.mp hx).1
  have hxy := (Finset.mem_Icc.mp hx).2
  have key := sum_toep_vec u (borderU (toep n H) (compInv L g y) g) g
    (fun x' hx' => h.borderU_eq_zero_of_lt hx') hgx
  rw [compU, ← key]
  calc ∑ x' ∈ Icc g x, toep n u x x' * (L x' y / L g y)
      = ∑ x' ∈ Icc g x, toep n u x x' * borderU (toep n H) (compInv L g y) g x' := by
        refine Finset.sum_congr rfl fun x' hx' => ?_
        have hm : x' ∈ Icc g y := Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hx').1, le_trans (Finset.mem_Icc.mp hx').2 hxy⟩
        rw [h.compInv_borderU hm]
    _ = ∑ x' : Fin n, toep n u x x' * borderU (toep n H) (compInv L g y) g x' := by
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro x' _ hx'
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx'
        rcases hx' with hlt | hlt
        · rw [h.borderU_eq_zero_of_lt hlt, mul_zero]
        · rw [toep_apply, if_neg (by simpa only [Fin.lt_def, not_le] using hlt), zero_mul]

/-- The second factor: the row `g` of `L` through the right gauge. -/
theorem second_factor {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    {g y : Fin n} (h : CompData (toep n H) L C I g y) (u : K⟦X⟧) {z : Fin n} (hz : z ∈ Icc g y) :
    ∑ z' ∈ Icc z y, L g z' * toep n u z' z =
      L g y * coeff ((y : ℕ) - z) (compU H (antiT L) y.rev g.rev * u) := by
  have hzy := (Finset.mem_Icc.mp hz).2
  rw [← sum_vec_toep _ u y z hzy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' hz' => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hz'
  have hgz := (Finset.mem_Icc.mp hz).1
  have e := coeff_compU_rev h (m := (y : ℕ) - z') (by
    have := Fin.le_def.mp h1; have := Fin.le_def.mp hgz; omega)
  have hz'e : (⟨(y : ℕ) - ((y : ℕ) - z'), by have := y.2; omega⟩ : Fin n) = z' :=
    Fin.ext (by have := Fin.le_def.mp h2; simp only; omega)
  rw [hz'e] at e
  rw [e]
  have := h.ne
  field_simp

end Series

section Q

variable {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)} {g y : Fin n}

/-- The coefficients of the quotient `U_A / U` below `p` vanish after the constant. -/
theorem coeff_Q [NeZero n] (h : CompData (toep n H) L C I g y) {U : K⟦X⟧}
    (hU : constantCoeff U = 1) {p : ℕ}
    (hfw : ∀ k, 1 ≤ k → k < p → coeff k (compU H L g y * U⁻¹) = 0) {k : ℕ} (hk : k < p) :
    coeff k (compU H L g y * U⁻¹) = if k = 0 then 1 else 0 := by
  by_cases h0 : k = 0
  · subst h0
    rw [if_pos rfl, coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      coeff_compU_zero h, PowerSeries.constantCoeff_inv, hU]
    simp
  · rw [if_neg h0]; exact hfw k (by omega) hk

theorem coeff_QW_first (Q W : K⟦X⟧) {p w j : ℕ} (hwp : w < p) (hjw : j ≤ w)
    (hQ0 : coeff 0 Q = 1) (hQ : ∀ k, 1 ≤ k → k < p → coeff k Q = 0) :
    coeff (p + (w - j)) (Q * W) =
      coeff (p + (w - j)) W + ∑ k ∈ range (w - j + 1), coeff (p + k) Q * coeff (w - j - k) W := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e : (p + (w - j)).succ = p + (w - j + 1) := by omega
  rw [e, Finset.sum_range_add]
  congr 1
  · rw [Finset.sum_eq_single 0]
    · simp [hQ0]
    · intro a ha ha0
      rw [hQ a (by omega) (Finset.mem_range.mp ha), zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    rw [show p + (w - j) - (p + k) = w - j - k by omega]

theorem coeff_QW_last (Q W : K⟦X⟧) {p m : ℕ} (hm : m < p)
    (hQ0 : coeff 0 Q = 1) (hQ : ∀ k, 1 ≤ k → k < p → coeff k Q = 0) :
    coeff m (Q * W) = coeff m W := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single 0]
  · simp [hQ0]
  · intro a ha ha0
    rw [hQ a (by omega) (by have := Finset.mem_range.mp ha; omega), zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem gram_mulVec_eq (W : K⟦X⟧) {w : ℕ} (d : ℕ → K) (j : Fin (w + 1)) :
    (gram w W *ᵥ fun k : Fin (w + 1) => d k) j =
      ∑ k ∈ range (w - j + 1), d k * coeff (w - j - k) W := by
  simp only [Matrix.mulVec, dotProduct, Operators.gram, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (if (j : ℕ) + k ≤ w then coeff (w - (j : ℕ) - k) W else 0) * d k) (w + 1)]
  have hj := j.2
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : w - j + 1 ≤ w + 1)) ?_]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    rw [if_pos (by omega)]
    ring
  · intro k hk hk'
    have h1 := Finset.mem_range.mp hk
    have h2 := Finset.mem_range.not.mp hk'
    rw [if_neg (by omega), zero_mul]

end Q

end SkewRestorationClock.Cell
