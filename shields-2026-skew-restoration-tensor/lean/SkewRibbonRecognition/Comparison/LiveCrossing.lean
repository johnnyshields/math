-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LiveCrossing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LiveCrossing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LiveCrossing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.RecordCrossing
import SkewRibbonRecognition.Comparison.PulseVariation

/-!
# The live crossing on a source of a quotient series

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:effective-current` and the live
crossing in the proof of `ph:finite-block`).

A source of the series `H = P / G` is a Jacobi--Trudi matrix `(h_{x - y})` on row values `x` and
column values `y`, split into coarse rows and columns (indexed by `m`) and fixed ones (indexed by
`n`).  The raised matrix is `(h_{Q + x - y})` on the same values.

* `sum_columns_shift`: if the shifted record `z^c G` has coefficient `[k = k₀]` at the coarse
  columns, then on the whole column set it is the column combination `(e_{k₀}; u)` with fixed part
  `u_q = [z^{y_q}](z^c G)`, and against any row `N` it returns the numerator coefficient
  `P_{N - c}`.
* `column_record`: the column `k₀` of the compression `W K_Q U` is the row record read against the
  shifted numerator, `P_{Q + x_j - c} - ∑_p (B D⁻¹)_{j p} P_{Q + x_p - c}`, whenever `z^c G` sits
  on the source columns and `P` vanishes at every shifted fixed row `x_p - c`.  This is the
  identification of the column record with `U e_{k₀}`.
* `pulse_record`, `pulse_raised`: under a numerator pulse `∂P = z^e`, `∂G = 0`, the raised values
  vary by the indicator of the single row the pulse meets, `∂ P_{Q + x - c} = [Q + x - c = e]`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Columns

variable {K : Type*} [CommRing K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- The column values of a source, coarse then fixed. -/
def colVal (yc : m → ℕ) (yf : n → ℕ) : m ⊕ n → ℕ := Sum.elim yc yf

omit [DecidableEq n] in
/-- **A shifted record on the source columns.**  If the column values are distinct, the shifted
record `z^c G` has coefficient `[k = k₀]` at the coarse columns, and every position `c + m' ≤ N`
of the support of `z^c G` is a column value, then the column combination `(e_{k₀}; u)` with
`u_q = [z^{y_q}](z^c G)` returns `P_{N - c}` against the row `N`, where `P = G H`. -/
theorem sum_columns_shift (G H : K⟦X⟧) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (c N : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ m', c + m' ≤ N → coeff m' G ≠ 0 → ∃ z, colVal yc yf z = c + m') :
    hEntry H N (yc k₀) + ∑ q, hEntry H N (yf q) * shiftCoeff G c (yf q)
      = if c ≤ N then coeff (N - c) (G * H) else 0 := by
  classical
  have h := sum_shift_mul_coeff G H (Finset.univ.image (colVal yc yf)) c N
    (fun m' h1 h2 => by
      obtain ⟨z, hz⟩ := hY m' h1 h2
      exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩)
  rw [Finset.sum_image (fun a _ b _ hab => hinj hab), Fintype.sum_sum_type] at h
  rw [← h]
  simp only [colVal, Sum.elim_inl, Sum.elim_inr, hcoarse]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun q _ => mul_comm _ _

/-- **The column record is `U e_{k₀}`.**  On a source of `H` with `G H = P`, if the shifted
record `z^c G` sits on the source columns with coarse part `e_{k₀}` and the numerator vanishes at
every shifted fixed row (`P_{x_p - c} = 0`, or `x_p < c`), then the column `k₀` of the compression
of the raised matrix is the row record `B D⁻¹` read against the shifted numerator:
`(W K_Q U)_{j,k₀} = π_j - ∑_p (B D⁻¹)_{j,p} π_p` with `π_x = [c ≤ Q + x] P_{Q + x - c}`. -/
theorem column_record (G H P : K⟦X⟧) (hP : G * H = P) (xc : m → ℕ) (xf : n → ℕ) (yc : m → ℕ)
    (yf : n → ℕ) (hinj : Function.Injective (colVal yc yf)) (Q c : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ m', coeff m' G ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hfix : ∀ p, c ≤ xf p → coeff (xf p - c) P = 0)
    (D' : Matrix n n K) (hD : (Matrix.of fun p q => hEntry H (xf p) (yf q)) * D' = 1) (j : m) :
    compress (Matrix.of fun j q => hEntry H (xc j) (yf q))
        (Matrix.of fun p k => hEntry H (xf p) (yc k)) D'
        (Matrix.of fun j k => hEntry H (Q + xc j) (yc k))
        (Matrix.of fun j q => hEntry H (Q + xc j) (yf q))
        (Matrix.of fun p k => hEntry H (Q + xf p) (yc k))
        (Matrix.of fun p q => hEntry H (Q + xf p) (yf q)) j k₀
      = (if c ≤ Q + xc j then coeff (Q + xc j - c) P else 0)
        - ∑ p, ((Matrix.of fun j q => hEntry H (xc j) (yf q)) * D') j p
            * (if c ≤ Q + xf p then coeff (Q + xf p - c) P else 0) := by
  have hrow : ∀ N, hEntry H N (yc k₀) + ∑ q, hEntry H N (yf q) * shiftCoeff G c (yf q)
      = if c ≤ N then coeff (N - c) P else 0 := fun N => by
    rw [← hP]
    exact sum_columns_shift G H yc yf hinj c N k₀ hcoarse fun m' _ h => hY m' h
  refine compress_record _ _ _ D' hD _ _ _ _ j k₀ (fun q => shiftCoeff G c (yf q)) ?_ _ _ ?_ ?_
  · intro p
    simp only [Matrix.of_apply]
    rw [hrow]
    split_ifs with h
    · exact hfix p h
    · rfl
  · simp only [Matrix.of_apply]
    exact hrow _
  · intro p
    simp only [Matrix.of_apply]
    exact hrow _

end Columns

section Pulse

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- **A numerator pulse meets one raised row.**  If `∂P = z^e` coefficientwise, then
`∂ ([c ≤ N] P_{N - c}) = [c ≤ N ∧ N - c = e]`. -/
theorem pulse_raised (d : Derivation ℚ K K) (P : K⟦X⟧) (e : ℕ)
    (hP : ∀ m, d (coeff m P) = if m = e then 1 else 0) (c N : ℕ) :
    d (if c ≤ N then coeff (N - c) P else 0) = if c ≤ N ∧ N - c = e then 1 else 0 := by
  by_cases h : c ≤ N
  · simp [h, hP]
  · simp [h]

/-- **The one-wave live crossing on a source.**  At a point `ev` where the numerator vanishes at
every shifted raised fixed row (the neutral cancellation), a numerator pulse `∂P = z^e` with fixed
row record varies the column `k₀` of the compression by the row record at the single row it meets:
`ev ∂ (W K_Q U)_{j,k₀} = [Q + x_j - c = e] - ∑_p ev((B D⁻¹)_{j,p}) [Q + x_p - c = e]`. -/
theorem pulse_record {n : Type*} [Fintype n] [DecidableEq n] {β : Type*} [CommRing β] (ev : K →+* β)
    (d : Derivation ℚ K K) (P : K⟦X⟧) (e : ℕ)
    (hP : ∀ m, d (coeff m P) = if m = e then 1 else 0) (c : ℕ) (xj : ℕ) (xf : n → ℕ)
    (X : n → K)
    (h0 : ∀ p, ev (if c ≤ xf p then coeff (xf p - c) P else 0) = 0) :
    ev (d ((if c ≤ xj then coeff (xj - c) P else 0)
        - ∑ p, X p * (if c ≤ xf p then coeff (xf p - c) P else 0)))
      = (if c ≤ xj ∧ xj - c = e then 1 else 0)
        - ∑ p, ev (X p) * (if c ≤ xf p ∧ xf p - c = e then 1 else 0) := by
  rw [record_crossing_one ev d X _ _ h0, pulse_raised d P e hP]
  simp only [pulse_raised d P e hP, apply_ite ev, map_one, map_zero]

end Pulse

end SkewRibbonRecognition.Comparison
