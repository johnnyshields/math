/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairNonspan.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairIncl
import SkewRestorationClock.Compensation.Comp2NonspanFlags

/-!
# `lem:native-pair`: a nonspanning head has no pole in the matrix `K`

A head whose flags omit the corner seat or carry a square cut has `-twoSided` regular at every `α`
(`nonspanning_flags_residue_zero`).  `nonspanning_K_residue_zero`: the same for `-K`, the right
factor `M_{1/U} M_{1/U'}` being the image of a series over the polynomial ring.  This is the
no-pole statement for the other reading of the mate and for the nonspanning neutral choice.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction

theorem nonspanning_K_residue_zero {w : ℕ} (hw : 0 < w)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    (hfl : (0 : Fin (w + 1)) ∉ Cset ∨ Fin.last w ∉ Iset)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    {m' : ℕ} {Lb' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) PhysicalCoframeField}
    {C' I' : Finset (Fin (m' + 1))} (hLb' : IsPaddedInverse (mulMat m' jtSeries) Lb' C' I')
    (h0' : (0 : Fin (m' + 1)) ∉ C') (hwm' : w + 1 ≤ m' + 1) (hcut' : IsCut Lb' (w + 1))
    (α : markedCapLowerField w) :
    HasClearedLiveMatrix (markedCapRawEval w) α
      (-(twoSided w (unitU m Lb jtSeries) Lwin *
        (mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w (unitU m' Lb' jtSeries)⁻¹))) 0 := by
  classical
  obtain ⟨g, hg1, hg⟩ := exists_gauge_lift hw hLb h0 hwm hcut
  obtain ⟨g', hg'1, hg'⟩ := exists_gauge_lift hw hLb' h0' hwm' hcut'
  have hU0 : PowerSeries.constantCoeff (unitU m Lb jtSeries) ≠ 0 := by
    rw [unitU_const hLb h0]; exact one_ne_zero
  have hU' : PowerSeries.constantCoeff (unitU m' Lb' jtSeries) ≠ 0 := by
    rw [unitU_const hLb' h0']; exact one_ne_zero
  have h := nonspanning_flags_residue_zero hw hL hfl hLb h0 hwm hcut α
  let e := markedCapRawEval w
  let c : PowerSeries (markedCapLowerField w)[X] := (↑g⁻¹ : PowerSeries _) * (↑g'⁻¹ : PowerSeries _)
  have hmat : (powerSeriesToeplitz w c).map e =
      mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w (unitU m' Lb' jtSeries)⁻¹ := by
    have hg1' := (liveGauge_eq_of_coeffs hU0 g hg).2
    have hg2' := (liveGauge_eq_of_coeffs hU' g' hg').2
    rw [coe_liveGauge_inv] at hg1' hg2'
    change (powerSeriesToeplitz w ((↑g⁻¹ : PowerSeries _) * (↑g'⁻¹ : PowerSeries _))).map e = _
    rw [map_mul, Matrix.map_mul, hg1', hg2']
  have h1 := hasClearedLiveMatrix_mul_right e α h (powerSeriesToeplitz w c)
  rw [hmat, Matrix.neg_mul, zero_mul] at h1
  exact h1

end SkewRestorationClock.Compensation
