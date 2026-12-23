/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionDirComp.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionTermAction
import SkewRestorationClock.Grid.FreeActionChiDef

/-!
# The strip direction with the terminal value of the prime's own board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, proof): "`∂_{f°_{a,v}} f = 0` for the selected monic `f` by `eq:strip`" and
"the multiplier is needed only through `(t-1)p+w`".

`hD_of_gridded_tm` takes the terminal value `χ = f / c` and the gridded ratio `G Γ_E⁻¹` below
`m - a p + 1` for the board of the MATE, of span `m` larger than the top letter `S` of `f`;
`chi_ne_properPadded` shows that the terminal value of such a board is not `f / c`.  The board
whose terminal value is `f / c` is a profile `Q` with Schur function `f` and span `S`, for example
the occurrence component of the prime (`chi_properPadded_eq`).

`hD_of_gridded_comp`: the conclusion of `hD_of_gridded_tm` (the directions along the strip driver
`f°` built from the Gram series of the mate board `LH`), with `χ` and the gridded ratio taken on
the board of `Q`, `m = S`, the hypotheses `a p + w ≤ S`, `p ∣ S - a p - w`, and `G_Q Γ_E⁻¹` gridded
below `S - a p + 1`.  The regularity `hreg` is that of the coefficients of `Γ_E` through `mv - a p`
as before.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- `∂_{h_S}` of `c h_S + r` is `c`. -/
theorem pderiv_of_form {f c r : Lambda} {S : ℕ+} (hfe : f = c * MvPolynomial.X S + r)
    (hcS : S ∉ c.vars) (hr : S ∉ r.vars) : MvPolynomial.pderiv S f = c := by
  rw [hfe, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_eq_zero_of_notMem_vars hcS,
    MvPolynomial.pderiv_eq_zero_of_notMem_vars hr, MvPolynomial.pderiv_X_self]
  simp

/-- The terminal value for a single row (`Profile 0`): `h_S / 1`. -/
theorem chi_properPadded_eq_zero (Q : Profile 0) {f c r : Lambda} {S : ℕ+}
    (hfe : f = c * MvPolynomial.X S + r) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hQ : Q.schur = f) (hS : (S : ℕ) = SkewGluing.span Q.cells) :
    coeff (Prof.span Q) (valueV (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) =
      algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c := by
  classical
  have hspan : Prof.span Q = (S : ℕ) := (Prof.span_cells (P := Q)).symm.trans hS.symm
  have hx0 : Q.zeta 0 = 0 := Q.zeta_last
  have hx : (Q.xi 0) = ((S : ℕ) : ℤ) := by
    have h1 := Q.xi_pos 0
    have h2 : (Q.xi 0).toNat = (S : ℕ) := hspan
    omega
  have hf1 : f = MvPolynomial.X S := by
    rw [← hQ]
    change (jtMatrix Q.xi Q.zeta).det = _
    rw [Matrix.det_fin_one]
    simp only [jtMatrix, Matrix.of_apply]
    rw [hx0, sub_zero, hx, SkewGluing.hh_natCast]
    exact hPos_pnat S
  have hc1 : c = 1 := by
    rw [← pderiv_of_form hfe hcS hr, hf1]
    exact MvPolynomial.pderiv_X_self S
  have hL : Prof.properPaddedInverse Q = 0 := by
    ext x y
    have : x ∉ Finset.univ.image (Prof.properCol Q) := by simp
    simp only [Prof.properPaddedInverse, paddedInv, Matrix.of_apply, Matrix.zero_apply]
    rw [dif_neg this]
  rw [hL, hc1, hf1]
  have hU : unitU (Prof.span Q) (0 : Matrix (Fin (Prof.span Q + 1)) (Fin (Prof.span Q + 1)) LambdaField)
      jtSeries = 1 := by
    unfold unitU
    simp [Matrix.zero_mulVec, ofVec]
    ext n
    simp
  unfold valueV
  rw [hU, mul_one, hspan]
  simp only [map_one, div_one]
  unfold jtSeries
  rw [coeff_mk]
  rw [SkewGluing.hh_natCast]
  congr 1
  exact (hPos_pnat S)

/-- **The terminal value of the board of a profile with Schur function `f = c h_S + r` of span `S`
is `f / c`.** -/
theorem chi_properPadded_eq {q : ℕ} (Q : Profile q) {f c r : Lambda} {S : ℕ+}
    (hfe : f = c * MvPolynomial.X S + r) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hQ : Q.schur = f) (hS : (S : ℕ) = SkewGluing.span Q.cells) :
    coeff (Prof.span Q) (valueV (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) =
      algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c := by
  cases q with
  | zero => exact chi_properPadded_eq_zero Q hfe hcS hr hQ hS
  | succ q' =>
    rw [chi_eq_schur_div_pderiv Q S hS, hQ, pderiv_of_form hfe hcS hr]

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

variable {p a : ℕ} {fpr : Lambda}

/-- **`hD_of_gridded_tm` with `χ` and the gridded ratio on the board of the prime.**  `Q` has Schur
function `fpr` and span `S`; the Gram series of the driver is that of the board `LH` of the mate. -/
theorem hD_of_gridded_comp {S : ℕ+} {c r : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hSf : S ∈ fpr.vars) {m mv l q : ℕ} (hmv : S ≤ mv) (EL : EndData p a ⊕ TermData fpr p a)
    (hl : 1 ≤ l) (hlN : l ≤ span (childR EL)) (hS1 : l * p ≤ (S : ℕ))
    (hw : a * p + ((childω EL).width + 1) ≤ m + 1)
    (hmod : p ∣ (S : ℕ) - a * p - (childω EL).width)
    (haw : a * p + (childω EL).width ≤ (S : ℕ))
    (hreg : StripGammaReg fpr (childω EL) (childR EL) p l a mv)
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (hLowL : LowEnds CH IH (childω EL) p (childR EL))
    (Q : Profile q) (hQ : Q.schur = fpr) (hQS : (S : ℕ) = SkewGluing.span Q.cells)
    (hgrid : GriddedBelow p ((S : ℕ) - a * p + 1)
      (gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹)) :
    ∀ x : Fin ((childω EL).width + 1) → Lambda,
      rhoRow (childω EL).width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr mv (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) (childω EL).width a p
          (lamVec x)) := by
  intro x hρ
  obtain ⟨sL, tL, NL, hωL, hpL, hf2L, hphL, hAL, hRL, hspL, hRrowL, ha1L, haNL⟩ := childStrip EL
  have hwL := W_low_eq_of_lowEnds hLH h0H lH hωL hpL hf2L hRL (by omega) hLowL
  have hQs : Prof.span Q = (S : ℕ) := (Prof.span_cells (P := Q)).symm.trans hQS.symm
  have hχ := chi_properPadded_eq Q hfe hcS hr hQ hQS
  have hgrid' : GriddedBelow p (Prof.span Q - a * p + 1)
      (gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹) := by
    have e : Prof.span Q - a * p + 1 = (S : ℕ) - a * p + 1 := by omega
    rw [e]; exact hgrid
  exact direction_of_strip_gridded_ext hωL hpL hf2L hRL hspL hRrowL hl (by rw [← hspL]; exact hlN)
    (width_lt_of_legal hωL hpL) hS1 ha1L hwL x hf hfe hc hcS hr hSf (Prof.span Q) mv
    (by omega) (by omega) (by rw [hQs]; exact hmod) hreg
    (Prof.isPaddedInverse_properPaddedInverse Q) hχ hgrid' hρ

/-- **The strip direction for a general Gram series `W`, with `χ` and the gridded ratio on the board
of the prime.**  `W` agrees through degree `w` with `𝓗 Γ_E`; `hρ` is the test-vector condition. -/
theorem direction_of_strip_gridded_comp {S : ℕ+} {c r : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hSf : S ∈ fpr.vars) {mv l q : ℕ} (hmv : (S : ℕ) ≤ mv) (EL : EndData p a ⊕ TermData fpr p a)
    (hl : 1 ≤ l) (hlN : l ≤ span (childR EL)) (hS1 : l * p ≤ (S : ℕ))
    (hmod : p ∣ (S : ℕ) - a * p - (childω EL).width)
    (haw : a * p + (childω EL).width ≤ (S : ℕ))
    (hreg : StripGammaReg fpr (childω EL) (childR EL) p l a mv) {W : LambdaField⟦X⟧}
    (hW : ∀ n, n ≤ (childω EL).width →
      coeff n W = coeff n (jtSeries * gammaPair ((childω EL).compose (childR EL))))
    (Q : Profile q) (hQ : Q.schur = fpr) (hQS : (S : ℕ) = SkewGluing.span Q.cells)
    (hgrid : GriddedBelow p ((S : ℕ) - a * p + 1)
      (gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹))
    (x : Fin ((childω EL).width + 1) → Lambda) (hρ : rhoRow (childω EL).width W ⬝ᵥ lamVec x = 0) :
    ∃ D : DerOn LambdaField, Direction fpr mv (a * p) (lamVec x) D
      (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL))) W (childω EL).width a p
        (lamVec x)) := by
  obtain ⟨sL, tL, NL, hωL, hpL, hf2L, hphL, hAL, hRL, hspL, hRrowL, ha1L, haNL⟩ := childStrip EL
  have hQs : Prof.span Q = (S : ℕ) := (Prof.span_cells (P := Q)).symm.trans hQS.symm
  have hχ := chi_properPadded_eq Q hfe hcS hr hQ hQS
  have hgrid' : GriddedBelow p (Prof.span Q - a * p + 1)
      (gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹) := by
    have e : Prof.span Q - a * p + 1 = (S : ℕ) - a * p + 1 := by omega
    rw [e]; exact hgrid
  exact direction_of_strip_gridded_ext hωL hpL hf2L hRL hspL hRrowL hl (by rw [← hspL]; exact hlN)
    (width_lt_of_legal hωL hpL) hS1 ha1L hW x hf hfe hc hcS hr hSf (Prof.span Q) mv
    (by omega) (by omega) (by rw [hQs]; exact hmod) hreg
    (Prof.isPaddedInverse_properPaddedInverse Q) hχ hgrid' hρ

end SkewRestorationClock.Grid
