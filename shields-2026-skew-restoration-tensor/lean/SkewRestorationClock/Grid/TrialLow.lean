/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TrialLow.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.LowCut
import SkewRestorationClock.Strip.Bounds
import SkewRestorationClock.Strip.Band

/-!
# The trial input has low coefficients

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "The trial has the same property: its large layout is unchanged and its
free pieces through `m` end below `t p`.  All ratio coefficients through `m` belong to
`ℚ(h_1, …, h_{S-1})`."

The trial input is `U_T = U_{R ∘ E} · l(z^p)` (`Strip.stripShape_of_strip`).  The row strip
`R ∘_ω E` of a row outer has a cut at every `(j + 1) p` (`heightB_compose_private`, `heightB_row`),
so its input has the low coefficients below the first multiple `(j + 1) p` of `p` above `m`
(`diagU_lowCoeffs_row`), provided `(j + 1) p ≤ S`.  The coarse factor `l(z^p)` has the low
coefficients through `m` if `l` has them through `m / p` (`gridExpand_lowCoeffs`).  Hence
`trial_lowCoeffs`.  The input `LowCoeffs S (m / p) l` is the statement that the coarse input is a
quotient in the letters below `S`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

variable {ω : MarkedInner} {p : ℕ}

/-- **The row strip's input has low coefficients through `m`.** -/
theorem diagU_lowCoeffs_row (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {R : Diagram}
    (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {m j : ℕ} (hj : j < N) (hmj : m < (j + 1) * p)
    {S : ℕ+} (hS : (j + 1) * p ≤ (S : ℕ)) : LowCoeffs S m (diagU (ω.compose R)) := by
  have hp0 : 0 < p := by omega
  have hC' := hω.isConnectedSkew_compose hR
  have hsR := span_compose_nat hω hp hR
  rw [hspR] at hsR
  have hjp : (j + 1) * p ≤ N * p := Nat.mul_le_mul_right p hj
  have hspan : Prof.span (cellProfile (ω.compose R)).2 = span (ω.compose R) := span_cellProfile hC'
  have hh : heightB (cellProfile (ω.compose R)).2.cells ((j + 1) * p - 1) = 1 := by
    rw [heightB_cellProfile hC' (by omega), heightB_compose_private hω hp hf hR (by omega),
      heightB_row hR hspR hRrow hj]
  have hcut := isCut_properPadded_generic (cellProfile (ω.compose R)).2
    (d := (j + 1) * p) (Nat.mul_pos (Nat.succ_pos j) hp0) (by omega) hh
  have hle : (j + 1) * p ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by omega
  have := lowCoeffs_of_isCut (Prof.isPaddedInverse_properPaddedInverse (cellProfile (ω.compose R)).2)
    (Prof.properPadded_zero_notMem _) (Nat.mul_pos (Nat.succ_pos j) hp0) hle hcut hS
  exact this.mono (Nat.le_sub_one_of_lt hmj)

/-- **`l(z^p)` has low coefficients through `m` when `l` has them through `m / p`.** -/
theorem gridExpand_lowCoeffs (hp : 0 < p) {S : ℕ+} {m : ℕ} {l : LambdaField⟦X⟧}
    (hl : LowCoeffs S (m / p) l) : LowCoeffs S m (gridExpand p l) := by
  intro k hk
  unfold gridExpand
  rw [coeff_mk]
  split_ifs with hd
  · exact hl _ (Nat.div_le_div_right hk)
  · exact LetterFree.zero

/-- **The trial input `U_{R ∘ E} · l(z^p)` has low coefficients through `m`.** -/
theorem trial_lowCoeffs (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {R : Diagram}
    (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {m : ℕ} (hmN : m / p < N)
    {S : ℕ+} (hS : (m / p + 1) * p ≤ (S : ℕ)) {l : LambdaField⟦X⟧}
    (hl : LowCoeffs S (m / p) l) :
    LowCoeffs S m (diagU (ω.compose R) * gridExpand p l) := by
  have hp0 : 0 < p := by omega
  have h3 : m < (m / p + 1) * p := by
    have := Nat.div_add_mod m p
    have := Nat.mod_lt m hp0
    rw [Nat.add_mul, one_mul]
    nlinarith
  exact (diagU_lowCoeffs_row hω hp hf hR hspR hRrow hmN h3 hS).mul (gridExpand_lowCoeffs hp0 hl)

end SkewRestorationClock.Grid
