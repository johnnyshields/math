/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LastHeadRows.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.RowConj
import SkewRestorationClock.Probes.CoveredResidual
import SkewRestorationClock.Probes.IntervalProjection
import SkewRestorationClock.Grid.FreeActionPairedDev

/-!
# The positive rows of a head inside a whole large interval are those of the trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`: "`P_H = M_{1/R} P_{T_K} M_R` using relative degrees through `s`") together with the
row bound of `lem:strip` for the trial.

`rows_eq_of_coveredBlock`: let `CoveredBlock P T S R p a' l w M` hold for the whole interval
`[a' p, (a' + l) p + w]` (the block formula and the strip rows of the trial), with `S`, `R` of constant
term `1` gridded through the span `l p + w` of the interval.  For every head `k0 ≤ l` of the interval
the positive rows `i = 1, …, w` of the block of `P` at `(a' + k0) p` are those of `T`: the nongrid row
`(a' + k0) p + i` of the trial has no entry in a later band, and the multipliers contribute only through
the grid.  For `k0 = l`, the last head of the interval, the gridding through `l p + w` is what is used;
`CoveredBlock` itself records the gridding below `l p` only.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators SkewRestorationClock.Probes PowerSeries Matrix

theorem rows_eq_of_coveredBlock {m p w M a' l k0 : ℕ}
    {P T : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {S R : LambdaField⟦X⟧}
    (hcb : CoveredBlock P T S R p a' l w M) (hS0 : coeff 0 S = 1) (hR0 : coeff 0 R = 1)
    (gS : GriddedBelow p (l * p + w + 1) S) (gR : GriddedBelow p (l * p + w + 1) R)
    (hk : k0 ≤ l) {i c : ℕ} (hi1 : 1 ≤ i) (hiw : i ≤ w) (hcw : c ≤ w) :
    Operators.ext P (a' * p + (k0 * p + i)) (a' * p + (k0 * p + c)) =
      Operators.ext T (a' * p + (k0 * p + i)) (a' * p + (k0 * p + c)) := by
  have hp := hcb.hp
  have hwp := hcb.hw
  have hk0 : k0 * p ≤ l * p := Nat.mul_le_mul_right p hk
  have hx : k0 * p + i < l * p + w + 1 := by omega
  have hy : k0 * p + c < l * p + w + 1 := by omega
  rw [← ext_blk_shift (X := P) (a := a' * p) (n := l * p + w) hx hy,
    ← ext_blk_shift (X := T) (a := a' * p) (n := l * p + w) hx hy, hcb.hproj]
  refine ext_conj_of_cross (p := p) (D := l * p + w + 1) _ S R (by omega) hS0 hR0 hx
    (by omega) (fun d hd hnd => gS d hd hnd) (fun d hd hnd => gR d hd hnd) ?_
  intro k c' hkx hyc hcm hne hdk hdc
  obtain ⟨α, hα⟩ := hdk
  obtain ⟨β, hβ⟩ := hdc
  have hkS : k < l * p + w + 1 := by omega
  have hcS : c' < l * p + w + 1 := by omega
  rw [ext_blk_shift hkS hcS]
  have hαk : α ≤ k0 := by
    by_contra hcon
    have h1 : (k0 + 1) * p ≤ α * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (k0 + 1) * p = k0 * p + p := by ring
    have h3 : p * α = α * p := mul_comm _ _
    omega
  have hαβ : 1 ≤ α + β := by
    rcases hne with h | h
    · have : 0 < p * α := by omega
      have : 0 < α := Nat.pos_of_mul_pos_left this
      omega
    · have : 0 < p * β := by omega
      have : 0 < β := Nat.pos_of_mul_pos_left this
      omega
  have e1 : (a' + k0 - α) * p + α * p = (a' + k0) * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have e2 : (a' + k0) * p = a' * p + k0 * p := by ring
  have e3 : p * α = α * p := mul_comm _ _
  have e4 : p * β = β * p := mul_comm _ _
  have hAk : a' * p + k = (a' + k0 - α) * p + i := by omega
  have hdiv : (a' * p + k) / p = a' + k0 - α := by
    rw [hAk]
    apply Nat.div_eq_of_lt_le
    · omega
    · have : (a' + k0 - α + 1) * p = (a' + k0 - α) * p + p := by ring
      omega
  refine hcb.H1 (a' * p + k) (a' * p + c') ?_ ?_ ?_
  · have := hcb.hTM
    omega
  · intro hd
    have h1 : p ∣ a' * p + k := hd
    have h2 : p ∣ (a' + k0 - α) * p := Dvd.intro_left _ rfl
    rw [hAk] at h1
    have h3 : p ∣ i := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd (by omega) h3
    omega
  · rw [hdiv]
    have h5 : (a' + k0 - α + 1) * p ≤ (a' + k0 + β) * p := Nat.mul_le_mul_right p (by omega)
    have h6 : (a' + k0 + β) * p = (a' + k0) * p + β * p := by ring
    omega

/-- **The deviation of the last head of a covered interval vanishes in the turned read.**  The deviation at
the first head `a'` of the interval vanishes, the heads `a'` and `a' + l` of the trial have the initial
rows, and the whole-interval block formula holds with the multiplier gridded through the span of the
interval: then the positive rows of the head `a' + l` of the mate are those of its head `a'`, hence the
initial ones. -/
theorem headDev_of_coveredBlock {m p w M a' l : ℕ} (L LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    {R : LambdaField⟦X⟧}
    (hcb : CoveredBlock (projOp m (antiT L) jtSeries) (projOp m (antiT LT) jtSeries) R⁻¹ R p a' l w M)
    (hR0 : constantCoeff R ≠ 0) (hRc : coeff 0 R = 1)
    (gR : GriddedBelow p (l * p + w + 1) R) (gRi : GriddedBelow p (l * p + w + 1) R⁻¹)
    (hstart : Cell.headDev (antiT L) p w a' = 0)
    (hT1 : Cell.headDev (antiT LT) p w a' = 0) (hT2 : Cell.headDev (antiT LT) p w (a' + l) = 0) :
    Cell.headDev (antiT L) p w (a' + l) = 0 := by
  have hpw := hcb.hw
  have hSc : coeff 0 R⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, ← coeff_zero_eq_constantCoeff_apply,
      hRc]
    simp
  have hrow : ∀ (k0 : ℕ), k0 ≤ l → ∀ i : Fin (w + 1), i ≠ 0 → ∀ c : Fin (w + 1),
      Operators.blk (projOp m (antiT L) jtSeries) ((a' + k0) * p) ((a' + k0) * p) (w + 1) i c =
        Operators.blk (projOp m (antiT LT) jtSeries) ((a' + k0) * p) ((a' + k0) * p) (w + 1) i c := by
    intro k0 hk0 i hi c
    have hi1 : 1 ≤ (i : ℕ) := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · exact absurd (Fin.ext h) hi
      · exact h
    have := rows_eq_of_coveredBlock hcb hSc hRc gRi gR hk0 hi1 (by have := i.2; omega)
      (by have := c.2; omega : (c : ℕ) ≤ w)
    rw [blk_entry, blk_entry]
    have e : (a' + k0) * p = a' * p + k0 * p := by ring
    rw [e, add_assoc, add_assoc]
    exact this
  rw [headDev_zero_iff_rows] at hstart hT1 hT2 ⊢
  intro i hi c
  have h1 := hrow l le_rfl i hi c
  have h0 := hrow 0 (Nat.zero_le _) i hi c
  have a1 := hstart i hi c
  have a2 := hT1 i hi c
  have a3 := hT2 i hi c
  rw [Matrix.sub_apply] at a1 a2 a3 ⊢
  rw [add_zero] at h0
  rw [sub_eq_zero] at a1 a2 a3 ⊢
  rw [h1, a3, ← a2, ← h0, a1]

end SkewRestorationClock.Grid
