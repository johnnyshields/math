/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/SignalUnique.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Domino.StripData
import SkewRestorationClock.Operators.HeadBlocks

/-!
# A signal is determined through a cut by its hole system

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`, proof): "The two actual outside cuts and invertibility of the full fine square
give uniqueness on the interval."

For the padded inverse `L` of the selected square `M_H[I, C]` with `0 ∉ C`, the signal
`U = 1 - L H` is the unique series with constant term one, supported on `C`, and with `H U`
vanishing on `I`.  If `L` has a cut at `e + 1` (no entry from an input after `e` to an output at
most `e`), the same holds through degree `e`: a series `S` with `S(0) = 1`, supported on `C` in
the degrees `≤ e` and with `H S` vanishing on the rows of `I` that are `≤ e`, agrees with `U` in
every degree `≤ e` (`coeff_eq_unitU_of_cut`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators SkewRestorationClock.Domino PowerSeries Matrix Finset

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
  {C I : Finset (Fin (m + 1))}

/-- **A series with the hole system of the selected square, through degree `e`, agrees with the
signal `U = 1 - L H` through degree `e`**, when `L` has a cut at `e + 1`. -/
theorem coeff_eq_unitU_of_cut (hL : IsPaddedInverse (mulMat m H) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) {e : ℕ} (hcut : IsCut L (e + 1)) {S : K⟦X⟧}
    (hS0 : constantCoeff S = 1)
    (hsupp : ∀ k : Fin (m + 1), (k : ℕ) ≤ e → k ≠ 0 → k ∉ C → coeff (k : ℕ) S = 0)
    (hvan : ∀ i ∈ I, (i : ℕ) ≤ e → coeff (i : ℕ) (H * S) = 0) :
    ∀ k, k ≤ e → k ≤ m → coeff k S = coeff k (unitU m L H) := by
  classical
  have hU := isStripSignal_smul_unitU hL h0 (a := (1 : K)) one_ne_zero
  rw [map_one, one_mul] at hU
  have hU0 : constantCoeff (unitU m L H) = 1 := constantCoeff_unitU L H (hL.row_eq_zero 0 h0)
  set f : K⟦X⟧ := S - unitU m L H with hf
  let w : Fin (m + 1) → K := fun k => if (k : ℕ) ≤ e then coeff (k : ℕ) f else 0
  have hwC : ∀ c ∉ C, w c = 0 := by
    intro c hc
    simp only [w]
    split_ifs with hce
    · by_cases hc0 : c = 0
      · subst hc0
        simp [hf, coeff_zero_eq_constantCoeff_apply, hS0, hU0]
      · simp only [hf, map_sub]
        rw [hsupp c hce hc0 hc, hU.supp c hc0 hc, sub_zero]
    · rfl
  -- the equations on the selected rows up to degree `e`
  have hMw : ∀ i ∈ I, (i : ℕ) ≤ e → (mulMat m H *ᵥ w) i = 0 := by
    intro i hi hie
    have h1 : (mulMat m H *ᵥ w) i = (mulMat m H *ᵥ coeffVec m f) i := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : (k : ℕ) ≤ i
      · simp only [w, coeffVec_apply, show (k : ℕ) ≤ e by omega, ↓reduceIte]
      · simp [mulMat_apply, hk]
    rw [h1, mulMat_mulVec, coeffVec_apply, hf, mul_sub, map_sub, hvan i hi hie, hU.vanish i hi,
      sub_zero]
  have hw : L *ᵥ (mulMat m H *ᵥ w) = w := mulVec_eq_of_supp hL hwC
  intro k hke hkm
  have hk0 : w ⟨k, by omega⟩ = 0 := by
    rw [← hw]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hiI : i ∈ I
    · by_cases hie : (i : ℕ) ≤ e
      · have := hMw i hiI hie
        simp only [Matrix.mulVec, dotProduct] at this
        rw [this, mul_zero]
      · have hc : ext L k i = 0 := hcut k i (by omega) (by omega)
        have : L ⟨k, by omega⟩ i = 0 := by
          rw [← ext_fin L ⟨k, by omega⟩ i]; exact hc
        rw [this, zero_mul]
    · rw [hL.col_eq_zero _ i hiI, zero_mul]
  simp only [w, hke, ↓reduceIte] at hk0
  rw [hf, map_sub, sub_eq_zero] at hk0
  exact hk0

end SkewRestorationClock.Grid
