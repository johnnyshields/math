-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedCompressRecord.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedCompressRecord.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedCompressRecord.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingBaselineCore
import SkewRibbonRecognition.Comparison.MixedKeyedCurrent

/-!
# The compression of a mixed source through the column record

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` and
`ph:ordinary-gradient` (the full denominator-return baseline), at a mixed finer: for the whole
chart `H = P / G` with the returned monomials `-R_ℓ z^{s + ℓ r}` in the denominator, the keyed
compression entry `(j, k₀)` is the row `(j, σ)` of the inverse of the actual baseline read against
the raised values of the clipped record.  The clipped record is `z^{k₀ r} (G + S)`, where `S` is the
sum of the returned monomials that fall beyond the source; it lies in the source columns, and
`(G + S) H = P + S H`.

* `mixedActualCompress_record`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {K : Type*} [CommRing K] {k' : ℕ} {m : Type*} [Fintype m] [DecidableEq m]

/-- **The mixed compression entry through the column record.** -/
theorem mixedActualCompress_record (H G S P : K⟦X⟧) (hGP : G * H = P) (M r v t : ℕ)
    (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hσ : B₀ σ ≤ v)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (Q : ℕ)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2))) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff (G + S) (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ N m', ky k₀ * r + m' ≤ N → coeff m' (G + S) ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + m')
    (hnull : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) (P + S * H) = 0) (j : m) :
    mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k₀
      = ∑ p : FixIdx M v B₀,
          (actualFixed H M r v B₀ C₀)⁻¹
            ⟨(⟨jx j, by have := hjx j; omega⟩, σ), Or.inr hσ⟩ p *
          (if ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) then
            coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) (P + S * H) else 0) := by
  classical
  set D := actualFixed H M r v B₀ C₀ with hDdef
  have hDD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul _ hD
  set u : FixIdx M v B₀ → K := fun q => shiftCoeff (G + S) (ky k₀ * r) (q.1.1.val * r + C₀ q.1.2)
    with hu
  have hscol : ∀ N, hEntry H N (ky k₀ * r + t) +
      ∑ q : FixIdx M v B₀, hEntry H N (q.1.1.val * r + C₀ q.1.2) * u q
        = if ky k₀ * r ≤ N then coeff (N - ky k₀ * r) (P + S * H) else 0 := fun N => by
    have := sum_columns_shift (G + S) H (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) hinj (ky k₀ * r) N k₀ hcoarse
      (fun m' h1 h2 => hY N m' h1 h2)
    rw [add_mul, hGP] at this
    exact this
  have hnullu : ∀ p : FixIdx M v B₀,
      coarseColsFix H M r v t 0 B₀ ky p k₀ + ∑ q, D p q * u q = 0 := by
    intro p
    simp only [hDdef, actualFixed, coarseColsFix, Matrix.of_apply, zero_add]
    rw [hscol]
    split_ifs with h
    · exact hnull p h
    · rfl
  have hrow : (mixedCoarseRow (K := K) M v B₀ σ *
      mixedCompress D⁻¹ (raisedFixed H M r v Q B₀ C₀) (coarseColsFix H M r v t 0 B₀ ky)
        (coarseColsFix H M r v t Q B₀ ky)) ⟨jx j, by have := hjx j; omega⟩ k₀ =
      mixedCompress D⁻¹ (raisedFixed H M r v Q B₀ C₀) (coarseColsFix H M r v t 0 B₀ ky)
        (coarseColsFix H M r v t Q B₀ ky) ⟨(⟨jx j, by have := hjx j; omega⟩, σ), Or.inr hσ⟩ k₀ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(⟨jx j, by have := hjx j; omega⟩, σ), Or.inr hσ⟩]
    · simp [mixedCoarseRow]
    · intro q _ hq
      simp only [mixedCoarseRow, Matrix.of_apply]
      rw [if_neg (fun h => hq (Subtype.ext h)), zero_mul]
    · simp
  unfold mixedActualCompress
  simp only [Matrix.of_apply]
  rw [dif_pos (by have := hjx j; omega), hrow]
  rw [mixedCompress_record D D⁻¹ (raisedFixed H M r v Q B₀ C₀) _ _ hDD k₀ u hnullu]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [coarseColsFix, raisedFixed, Matrix.of_apply, hu]
  exact hscol _

end SkewRibbonRecognition.Comparison
