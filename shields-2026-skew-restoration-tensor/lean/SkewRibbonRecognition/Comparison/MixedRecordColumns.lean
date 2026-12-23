-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedRecordColumns.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedRecordColumns.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedRecordColumns.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ClippedCurrent
import SkewRibbonRecognition.Comparison.MixedColumnTrace

/-!
# The coarse columns of a mixed source through the baseline inverse

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart` (mixed case) and
`ph:mixed-baseline-entry`: the actual mixed source replaces the baseline columns `j r + s`
(`j` a row flag of `V`) by the coarse columns `k r + t` (`k` a column flag of `V`).  The clipped
null record of the denominator `G_full` against a coarse column `k r + t` meets only baseline
columns, with coefficient `[z^{j r + s - k r}] G`; so the coarse column is minus the baseline
matrix applied to that record.

* `mixed_cols_record`: `T = - D g`, where `D = (H_{rv a, cv b})` is the baseline matrix and
  `g_{b, k} = [z^{cv b - c k}] G`.
* `mixed_inv_cols`: `D⁻¹ T = - g`.
* `mixed_coarse_eq`: the coarse matrix `(D⁻¹ T)_{inl, ·}` of the source with the replaced
  baseline columns listed first is the image `ψ(A_V)` of the coherent matrix, when
  `[z^{d r + s}] G = - ψ(letter d)`.

The listings are abstract: rows `rv`, baseline columns `cv` over one index type, coarse column
values `tv`.  The clipping hypotheses are those of `schur_record_clip`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix SkewGluing PowerSeries Endpoints

section Record

variable {K : Type*} [CommRing K] {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq ι]
  [DecidableEq m]

/-- The baseline matrix `(H_{rv a, cv b})`. -/
noncomputable def mixedBase (H : K⟦X⟧) (rv cv : ι → ℕ) : Matrix ι ι K :=
  Matrix.of fun a b => hEntry H (rv a) (cv b)

/-- The coarse columns `(H_{rv a, tv k})`. -/
noncomputable def mixedCols (H : K⟦X⟧) (rv : ι → ℕ) (tv : m → ℕ) : Matrix ι m K :=
  Matrix.of fun a k => hEntry H (rv a) (tv k)

/-- The record of the denominator against the coarse column `k`: `g_{b, k} = [z^{cv b - c k}] G`. -/
noncomputable def mixedRecord (G : K⟦X⟧) (cv : ι → ℕ) (c : m → ℕ) : Matrix ι m K :=
  Matrix.of fun b k => shiftCoeff G (c k) (cv b)

/-- **The coarse columns are minus the baseline applied to the clipped record.** -/
theorem mixed_cols_record (G H P : K⟦X⟧) (hP : G * H = P) (rv cv : ι → ℕ) (tv c : m → ℕ)
    (hinj : Function.Injective (colVal tv cv))
    (hcoarse : ∀ k₀ k, shiftCoeff G (c k₀) (tv k) = if k = k₀ then 1 else 0)
    (R : ℕ) (hR : ∀ a, rv a ≤ R)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → c k₀ + m' ≤ R → ∃ z, colVal tv cv z = c k₀ + m')
    (hfix : ∀ k₀ a, c k₀ ≤ rv a → coeff (rv a - c k₀) P = 0) :
    mixedCols H rv tv = -(mixedBase H rv cv * mixedRecord G cv c) := by
  ext a k₀
  have h := sum_columns_shift G H tv cv hinj (c k₀) (rv a) k₀ (hcoarse k₀)
    (fun m' h1 h2 => hY k₀ m' h2 (by have := hR a; omega))
  rw [hP] at h
  have h0 : (if c k₀ ≤ rv a then coeff (rv a - c k₀) P else 0) = 0 := by
    split_ifs with h1
    · exact hfix k₀ a h1
    · rfl
  rw [h0] at h
  simp only [mixedCols, mixedBase, mixedRecord, Matrix.neg_apply, mul_apply, of_apply]
  exact eq_neg_of_add_eq_zero_left h

/-- **The baseline inverse sends the coarse columns to minus the record.** -/
theorem mixed_inv_cols (G H P : K⟦X⟧) (hP : G * H = P) (rv cv : ι → ℕ) (tv c : m → ℕ)
    (hinj : Function.Injective (colVal tv cv))
    (hcoarse : ∀ k₀ k, shiftCoeff G (c k₀) (tv k) = if k = k₀ then 1 else 0)
    (R : ℕ) (hR : ∀ a, rv a ≤ R)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → c k₀ + m' ≤ R → ∃ z, colVal tv cv z = c k₀ + m')
    (hfix : ∀ k₀ a, c k₀ ≤ rv a → coeff (rv a - c k₀) P = 0)
    (D' : Matrix ι ι K) (hD : D' * mixedBase H rv cv = 1) :
    D' * mixedCols H rv tv = -mixedRecord G cv c := by
  rw [mixed_cols_record G H P hP rv cv tv c hinj hcoarse R hR hY hfix, Matrix.mul_neg,
    ← Matrix.mul_assoc, hD, Matrix.one_mul]

/-- **The coarse matrix of a mixed source is the coherent matrix.**  The baseline column `σ i`
has value `x_i r + s`; the coarse column `k` has value `y_k r + t`; and the denominator carries
`[z^{d r + s}] G = - ψ(letter d)` for `0 ≤ d ≤ M`.  Then `(D⁻¹ T)_{σ i, k}` is
`ψ` of the coherent letter at `x_i - y_k`. -/
theorem mixed_coarse_eq {n : ℕ} (G H P : K⟦X⟧) (hP : G * H = P) (rv cv : ι → ℕ)
    (ψ : GradedRing →+* K) (V : Profile n) (M r s t : ℕ) (hst : s < r)
    (xN yN : Fin (n + 1) → ℕ) (hxN : ∀ i, (xN i : ℤ) = V.xi i) (hyN : ∀ l, (yN l : ℤ) = V.zeta l)
    (hxM : ∀ i, xN i ≤ M) (σ : Fin (n + 1) → ι) (hσ : ∀ i, cv (σ i) = xN i * r + s)
    (hinj : Function.Injective (colVal (fun l => yN l * r + t) cv))
    (hcoarse : ∀ k₀ k, shiftCoeff G (yN k₀ * r) (yN k * r + t) = if k = k₀ then 1 else 0)
    (R : ℕ) (hR : ∀ a, rv a ≤ R)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → yN k₀ * r + m' ≤ R →
      ∃ z, colVal (fun l => yN l * r + t) cv z = yN k₀ * r + m')
    (hfix : ∀ k₀ a, yN k₀ * r ≤ rv a → coeff (rv a - yN k₀ * r) P = 0)
    (hlet : ∀ x y : ℕ, y ≤ x → x ≤ M → coeff ((x - y) * r + s) G = -ψ (coherentLetter ((x : ℤ) - y)))
    (D' : Matrix ι ι K) (hD : D' * mixedBase H rv cv = 1) (i l : Fin (n + 1)) :
    (D' * mixedCols H rv (fun l => yN l * r + t)) (σ i) l = ψ ((coherentMatrix V) i l) := by
  rw [mixed_inv_cols G H P hP rv cv (fun l => yN l * r + t) (fun l => yN l * r) hinj hcoarse R hR
    hY hfix D' hD]
  simp only [Matrix.neg_apply, mixedRecord, of_apply, hσ, shiftCoeff, coherentMatrix]
  by_cases hyx : yN l ≤ xN i
  · rw [if_pos (by nlinarith), show xN i * r + s - yN l * r = (xN i - yN l) * r + s by
      rw [Nat.sub_mul]; have : yN l * r ≤ xN i * r := Nat.mul_le_mul_right r hyx; omega,
      hlet _ _ hyx (hxM i), neg_neg, ← hxN, ← hyN]
  · rw [if_neg (by
      intro hh
      have : (xN i + 1) * r ≤ yN l * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul] at this; omega), ← hxN, ← hyN]
    have h0 : coherentLetter ((xN i : ℤ) - yN l) = 0 := by
      unfold coherentLetter; rw [dif_pos (by omega)]
    rw [h0, map_zero, neg_zero]

end Record

end SkewRibbonRecognition.Comparison
