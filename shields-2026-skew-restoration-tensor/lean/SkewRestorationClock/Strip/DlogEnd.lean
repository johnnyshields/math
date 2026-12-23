/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/DlogEnd.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Rows
import SkewRestorationClock.Strip.BoardRows
import SkewRestorationClock.Compensation.Comp2HeadDlog

/-!
# The logarithmic derivative of a source end on a head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:free-action`): "Differentiate it logarithmically by `f°_{a,v}`.  The two
source ends give `-(A' + B') v` on this shifted head.  In fact an incident child has strip
derivative by `eq:strip`."

For a board `L₁` whose signal is `γ l(z^p)` below `N` (`eq:strip`), `γ` the signal of the board
`L₂` of a row strip, the logarithmic derivative of `U₁` is that of `U₂` plus that of `l(z^p)`, a
series in `z^p`.  On the head degrees `a p + j` of a window with a cut at its end it is therefore
`-(P₂[J, J] x)_j` (`dlog_source_end`), the head block of the strip, for `j ≥ 1`, and also for
`j = 0` when `(l⁻¹ ∂l)_a = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Compensation PowerSeries Matrix

theorem coeff_logDeriv_gridExpand_mul {p : ℕ} (hp : 0 < p) (D : DerOn LambdaField)
    {l : LambdaField⟦X⟧} (hl : constantCoeff l ≠ 0) (a : ℕ) :
    coeff (a * p) ((gridExpand p l)⁻¹ * serD D (gridExpand p l)) = coeff a (l⁻¹ * serD D l) := by
  have hp' : p ≠ 0 := hp.ne'
  rw [gridExpand_eq_expand hp' l]
  have hinv : (PowerSeries.expand p hp' l)⁻¹ = PowerSeries.expand p hp' l⁻¹ := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simpa using hl), ← map_mul,
      PowerSeries.inv_mul_cancel l hl, map_one]
  have hD : serD D (PowerSeries.expand p hp' l) = PowerSeries.expand p hp' (serD D l) := by
    ext k
    rw [coeff_serD, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    split_ifs with h
    · rw [coeff_serD]
    · exact map_zero D
  rw [hinv, hD, ← map_mul, mul_comm a p, PowerSeries.coeff_expand_mul]

/-- **The strip derivative of a source end on a head** (`T1`). -/
theorem dlog_source_end {m₁ m₂ : ℕ} {L₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField}
    {L₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) LambdaField}
    {C₁ I₁ : Finset (Fin (m₁ + 1))} {C₂ I₂ : Finset (Fin (m₂ + 1))}
    (h₀₁ : (0 : Fin (m₁ + 1)) ∉ C₁) (h₀₂ : (0 : Fin (m₂ + 1)) ∉ C₂)
    (hL₁ : IsPaddedInverse (mulMat m₁ jtSeries) L₁ C₁ I₁)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂)
    (hlast₂ : Fin.last m₂ ∉ I₂) {p N : ℕ} (hp : 0 < p) {l : LambdaField⟦X⟧}
    (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < N → coeff n (unitU m₁ L₁ jtSeries) =
      coeff n (unitU m₂ L₂ jtSeries * gridExpand p l))
    {D : DerOn LambdaField} {f : LambdaField⟦X⟧} (hD : IsVariation D m₂ jtSeries f)
    {a w : ℕ} (hw : w < p) (hN : a * p + w < N) (hwin : a * p + (w + 1) ≤ m₂ + 1)
    (hcut : IsCut L₂ (a * p + (w + 1))) (hf : ∀ l', l' < a * p → coeff l' f = 0)
    (j : Fin (w + 1)) (hDl : (j : ℕ) = 0 → coeff a (l⁻¹ * serD D l) = 0) :
    coeff (a * p + (j : ℕ)) ((unitU m₁ L₁ jtSeries)⁻¹ * serD D (unitU m₁ L₁ jtSeries)) =
      -(Operators.blk (projOp m₂ L₂ jtSeries) (a * p) (a * p) (w + 1) *ᵥ
        fun i : Fin (w + 1) => coeff (a * p + (i : ℕ)) f) j := by
  have hc2 : constantCoeff (unitU m₂ L₂ jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL₂.row_eq_zero 0 h₀₂)]; exact one_ne_zero
  have hc1 : constantCoeff (unitU m₁ L₁ jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL₁.row_eq_zero 0 h₀₁)]; exact one_ne_zero
  have hl : constantCoeff l ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hl0]; exact one_ne_zero
  have hg : constantCoeff (gridExpand p l) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simpa [gridExpand] using hl
  have hjw : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.2
  have hcong := coeff_logDeriv_congr (m := N - 1) D (G := unitU m₁ L₁ jtSeries)
    (G' := unitU m₂ L₂ jtSeries * gridExpand p l) hc1 (by rw [map_mul]; exact mul_ne_zero hc2 hg)
    (fun n hn => hstrip n (by omega)) (a * p + (j : ℕ)) (by omega)
  rw [hcong, logDeriv_mul D hc2 hg, map_add]
  have hzero : coeff (a * p + (j : ℕ)) ((gridExpand p l)⁻¹ * serD D (gridExpand p l)) = 0 := by
    by_cases hj0 : (j : ℕ) = 0
    · rw [hj0, Nat.add_zero, coeff_logDeriv_gridExpand_mul hp D hl, hDl hj0]
    · refine coeff_logDeriv_gridExpand hp D hl ?_
      intro hdvd
      have := (Nat.dvd_add_right (Dvd.intro_left a rfl)).mp hdvd
      have := Nat.le_of_dvd (by omega) this
      omega
  rw [hzero, add_zero]
  exact dlog_head hL₂ h₀₂ hlast₂ hD hwin hcut hf j

end SkewRestorationClock.Strip
