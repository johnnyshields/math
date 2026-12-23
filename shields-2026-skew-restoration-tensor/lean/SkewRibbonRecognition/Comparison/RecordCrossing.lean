-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/RecordCrossing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/RecordCrossing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/RecordCrossing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.EffectiveCurrent
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# The compressed raised current read through the column records

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:effective-current` and the live crossing in the proof of
`ph:finite-block`).

On the actual chart `H = P / G`, the source-clipped record `z^{k r} G` of a coarse column is a
column combination of the source killing every fixed row, so it is the column `U e_k` of the
compression.  Against the raised matrix `K_Q = (h_{Q + x - y})` it returns the numerator:
`(K_Q z^{k r} G)_x = P_{Q + x - k r}`.  Hence the compressed raised current is the row record
read against the shifted numerator,
`(W K_Q U)_{j,k} = ∑_x W_{j,x} P_{Q + x - k r}`,
and a numerator pulse `α z^e` adds `α W_{j, e + k r - Q}`: the pulse meets the single row
`e + k r - Q`, with the row record as its coefficient.

* `sum_shift_mul_coeff`: `∑_{y ∈ Y} G_{y - c} h_{N - y} = P_{N - c}` when `Y` contains every
  shifted position `c + m ≤ N` of the support of `G`, and `0` when `N < c`.
* `compress_apply_of_null`: the column `k` of `W K U` through any column combination with coarse
  part `e_k` that kills the fixed rows.
* `compress_record`: `(W K U)_{j,k} = π_j - ∑_p (B D⁻¹)_{j,p} π_p` for the raised values `π` of
  the column record.
* `record_crossing_one`, `record_crossing_two`: at a point where the raised values vanish on the
  fixed rows (the neutral cancellation), the first variation of the current is the row record
  read against the variation of the raised values, and the second variation pairs each wave's
  raised variation with the other wave's variation of the row record.

The identification of the column record with `U e_k` on the actual flags, and of the row record
with the coefficients of `Λ`, is not carried out here.  `scripts/check_live_crossing.py` checks
the resulting crossing on the actual source: it holds at the point where every outside coordinate
and every positive coarse return vanishes, on boards satisfying `ph:UM`, and fails off that point.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Shift

variable {K : Type*} [CommRing K]

/-- The source entry `h_{x - y}`, zero below the diagonal of indices. -/
noncomputable def hEntry (H : K⟦X⟧) (x y : ℕ) : K := if y ≤ x then coeff (x - y) H else 0

/-- The coefficient of the shifted record `z^c G` at the column `y`. -/
noncomputable def shiftCoeff (G : K⟦X⟧) (c y : ℕ) : K := if c ≤ y then coeff (y - c) G else 0

/-- **A shifted record against a row.**  If every position `c + m ≤ N` of the support of `G`
shifted by `c` lies in `Y`, then `∑_{y ∈ Y} [z^y](z^c G) h_{N - y} = [z^{N - c}](G H)` for
`c ≤ N`, and the sum is zero for `N < c`. -/
theorem sum_shift_mul_coeff (G H : K⟦X⟧) (Y : Finset ℕ) (c N : ℕ)
    (hY : ∀ m, c + m ≤ N → coeff m G ≠ 0 → c + m ∈ Y) :
    ∑ y ∈ Y, shiftCoeff G c y * hEntry H N y
      = if c ≤ N then coeff (N - c) (G * H) else 0 := by
  classical
  split_ifs with hcN
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsupp : ∀ y, shiftCoeff G c y * hEntry H N y ≠ 0 → c ≤ y ∧ y ≤ N := by
      intro y hne
      simp only [shiftCoeff, hEntry] at hne
      by_cases h1 : c ≤ y
      · by_cases h2 : y ≤ N
        · exact ⟨h1, h2⟩
        · simp [h2] at hne
      · simp [h1] at hne
    refine Finset.sum_bij_ne_zero (fun y _ _ => y - c) ?_ ?_ ?_ ?_
    · intro y _ hne
      have := hsupp y hne
      rw [Finset.mem_range]; omega
    · intro y _ hne y' _ hne' he
      have := hsupp y hne
      have := hsupp y' hne'
      omega
    · intro m hm hne
      rw [Finset.mem_range] at hm
      have hG : coeff m G ≠ 0 := left_ne_zero_of_mul hne
      refine ⟨c + m, hY m (by omega) hG, ?_, by simp⟩
      simp only [shiftCoeff, hEntry]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), show c + m - c = m by omega,
        show N - (c + m) = N - c - m by omega]
      exact hne
    · intro y _ hne
      obtain ⟨h1, h2⟩ := hsupp y hne
      simp only [shiftCoeff, hEntry]
      rw [ite_eq_left h1, ite_eq_left h2, show N - y = N - c - (y - c) by omega]
  · refine Finset.sum_eq_zero fun y _ => ?_
    simp only [shiftCoeff, hEntry]
    split_ifs <;> first | simp | omega

end Shift

section Compress

variable {α : Type*} [CommRing α] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- **A column of the compression through a null column combination.**  If the column
combination with coarse part `e_k` and fixed part `u` kills the fixed rows, `C e_k + D u = 0`,
then the column `k` of `W K U` is `W` applied to `K (e_k; u)`. -/
theorem compress_apply_of_null (B : Matrix m n α) (C : Matrix n m α) (D D' : Matrix n n α)
    (hD : D * D' = 1) (K11 : Matrix m m α) (K12 : Matrix m n α) (K21 : Matrix n m α)
    (K22 : Matrix n n α) (j k : m) (u : n → α) (hu : ∀ p, C p k + ∑ q, D p q * u q = 0) :
    compress B C D' K11 K12 K21 K22 j k
      = (K11 j k + ∑ q, K12 j q * u q)
        - ∑ p, (B * D') j p * (K21 p k + ∑ q, K22 p q * u q) := by
  have hD' : D' * D = 1 := mul_eq_one_comm.mp hD
  have hu' : ∀ q, u q = -(D' * C) q k := by
    have h1 : D *ᵥ u = -fun p => C p k := by
      funext p
      simp only [mulVec, dotProduct, Pi.neg_apply]
      exact eq_neg_of_add_eq_zero_right (hu p)
    have := congrArg (fun v => D' *ᵥ v) h1
    simp only [mulVec_mulVec, hD', one_mulVec, mulVec_neg] at this
    intro q
    rw [this]
    simp [mulVec, dotProduct, mul_apply]
  have e1 : (B * D' * K22 * D' * C) j k = ∑ p, (B * D') j p * ∑ q, K22 p q * (D' * C) q k := by
    rw [show B * D' * K22 * D' * C = (B * D') * (K22 * (D' * C)) by
      simp only [Matrix.mul_assoc]]
    simp only [mul_apply]
  have e2 : (B * D' * K21) j k = ∑ p, (B * D') j p * K21 p k := mul_apply
  have e3 : (K12 * D' * C) j k = ∑ q, K12 j q * (D' * C) q k := by
    rw [Matrix.mul_assoc, mul_apply]
  simp only [compress, Matrix.add_apply, Matrix.sub_apply, e1, e2, e3, hu']
  simp only [mul_neg, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib]
  ring

/-- **The compressed current through the column record.**  If the column combination `(e_k; u)`
kills the fixed rows and its raised values are `π`, then
`(W K U)_{j,k} = π_j - ∑_p (B D⁻¹)_{j,p} π_p`. -/
theorem compress_record (B : Matrix m n α) (C : Matrix n m α) (D D' : Matrix n n α)
    (hD : D * D' = 1) (K11 : Matrix m m α) (K12 : Matrix m n α) (K21 : Matrix n m α)
    (K22 : Matrix n n α) (j k : m) (u : n → α) (hu : ∀ p, C p k + ∑ q, D p q * u q = 0)
    (πc : α) (πf : n → α) (hπc : K11 j k + ∑ q, K12 j q * u q = πc)
    (hπf : ∀ p, K21 p k + ∑ q, K22 p q * u q = πf p) :
    compress B C D' K11 K12 K21 K22 j k = πc - ∑ p, (B * D') j p * πf p := by
  rw [compress_apply_of_null B C D D' hD K11 K12 K21 K22 j k u hu, hπc]
  simp only [hπf]

/-- **The one-wave crossing through the records.**  At a point `ev` where the raised values `π`
of the column record vanish at every fixed row, a derivation of the coefficients varies the
compressed current only through the raised values: at that point
`d(π_j - ∑_p X_{j p} π_p) = d π_j - ∑_p X_{j p} d π_p`, the row record read against `d π`. -/
theorem record_crossing_one [Algebra ℚ α] {β : Type*} [CommRing β] (ev : α →+* β)
    (d : Derivation ℚ α α) (X : n → α) (πc : α) (πf : n → α) (h0 : ∀ p, ev (πf p) = 0) :
    ev (d (πc - ∑ p, X p * πf p)) = ev (d πc) - ∑ p, ev (X p) * ev (d (πf p)) := by
  simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, h0, zero_mul,
    add_zero]

/-- **The two-wave crossing through the records.**  For two derivations, at a point where the
raised values vanish at every fixed row and `d' d π = 0` (the raised values are linear in the
numerator), the second variation is `-∑_p (d' X_{j p} d π_p + d X_{j p} d' π_p)` plus the second
variation of the coarse raised value. -/
theorem record_crossing_two [Algebra ℚ α] {β : Type*} [CommRing β] (ev : α →+* β)
    (d d' : Derivation ℚ α α) (X : n → α) (πc : α) (πf : n → α) (h0 : ∀ p, ev (πf p) = 0)
    (h2 : ∀ p, d' (d (πf p)) = 0) :
    ev (d' (d (πc - ∑ p, X p * πf p)))
      = ev (d' (d πc)) - ∑ p, (ev (d' (X p)) * ev (d (πf p)) + ev (d (X p)) * ev (d' (πf p))) := by
  simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, h0, h2,
    zero_mul, mul_zero, add_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun p _ => by ring

end Compress

end SkewRibbonRecognition.Comparison
