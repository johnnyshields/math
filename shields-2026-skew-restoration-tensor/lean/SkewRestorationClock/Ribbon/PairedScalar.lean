/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PairedScalar.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.PairedDet
import SkewRestorationClock.Ribbon.BoardsEqual
import SkewRestorationClock.Ribbon.LogDerivKernel

/-!
# The paired determinant product is common up to a rational scalar

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`, last paragraph): "the paired product of the two weak
determinants ... [is] determined".

The determinant `d` of a selected square of `M_H`, `H = jtSeries`, is the image of a polynomial in
the letters (`det_square_jt_eq_algebraMap`).  The letter derivations `∂_{h_j}` are variations
`D h = H f` on the proper letters for `f = z^j H^{-1}` (`isVariation_letterDer`); so
`paired_logDeriv_common` gives equal logarithmic derivatives for every letter, and
`proportional_of_logDeriv` gives `d^+ d^-` of the source equal to a nonzero rational multiple of
`d^+ d^-` of the mate (`paired_det_scalar`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries MvPolynomial

/-- The determinant of a selected square of `M_H` is the image of a polynomial in the letters. -/
theorem det_square_jt_eq_algebraMap {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I) :
    ∃ A : Lambda, (squareOf (mulMat m jtSeries) e).det = algebraMap Lambda LambdaField A := by
  let M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) Lambda :=
    mulMat m (PowerSeries.mk fun i => hh (i : ℤ))
  have hM : mulMat m jtSeries = M0.map (algebraMap Lambda LambdaField) := by
    ext i j
    simp only [mulMat_apply, Matrix.map_apply, M0, jtSeries, coeff_mk]
    split_ifs <;> simp
  refine ⟨(squareOf M0 e).det, ?_⟩
  have : squareOf (mulMat m jtSeries) e = (squareOf M0 e).map (algebraMap Lambda LambdaField) := by
    ext c c'
    simp only [squareOf, Matrix.of_apply, Matrix.map_apply]
    rw [hM]; rfl
  rw [this]
  exact (RingHom.map_det (algebraMap Lambda LambdaField) _).symm

theorem letterDer_eq_pderiv (k : ℕ+) (a : Lambda) : letterDer k a = pderiv k a := by
  change (MvPolynomial.mkDerivation ℚ (fun j : ℕ+ => if (j : ℕ) = k then (1 : Lambda) else 0)) a =
    pderiv k a
  rw [pderiv_def]
  congr
  funext j
  simp [Pi.single_apply, PNat.coe_inj]

/-- The letter derivation `∂_{h_j}` is the variation of the input `z^j H^{-1}`. -/
theorem isVariation_letterDer (j m : ℕ) (hj : 0 < j) :
    IsVariation (extendDer (letterDer j)) m jtSeries ((X : PowerSeries LambdaField) ^ j *
      jtSeries⁻¹) := by
  intro n _
  have h0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  rw [serD_letterDer j hj, mul_left_comm, PowerSeries.mul_inv_cancel _ h0, mul_one]

/-- **The paired determinant product is common up to a nonzero rational scalar.**  For two
proper boards of `M_H`, `H = jtSeries`, with the same terminal Schur complement, the products
`d^+ d^-` of the determinants of the selected squares of the board and of its turn agree up to a
rational factor. -/
theorem paired_det_scalar {m : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (eF : CF ≃ IF) (eF' : IF.map Fin.revPerm.toEmbedding ≃ CF.map Fin.revPerm.toEmbedding)
    (eH : CH ≃ IH) (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding) :
    ∃ κ : ℚ, κ ≠ 0 ∧
      (squareOf (mulMat m jtSeries) eF).det * (squareOf (mulMat m jtSeries) eF').det =
        algebraMap Lambda LambdaField (MvPolynomial.C κ) *
          ((squareOf (mulMat m jtSeries) eH).det * (squareOf (mulMat m jtSeries) eH').det) := by
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  obtain ⟨F1, hF1⟩ := det_square_jt_eq_algebraMap eF
  obtain ⟨F2, hF2⟩ := det_square_jt_eq_algebraMap eF'
  obtain ⟨H1, hH1⟩ := det_square_jt_eq_algebraMap eH
  obtain ⟨H2, hH2⟩ := det_square_jt_eq_algebraMap eH'
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have nF1 := det_square_ne_zero hF eF
  have nF2 := det_square_ne_zero hF' eF'
  have nH1 := det_square_ne_zero hH eH
  have nH2 := det_square_ne_zero hH' eH'
  have hA : F1 * F2 ≠ 0 := by
    intro h0
    have := congrArg (algebraMap Lambda LambdaField) h0
    rw [map_mul, ← hF1, ← hF2, map_zero] at this
    exact mul_ne_zero nF1 nF2 this
  have hB : H1 * H2 ≠ 0 := by
    intro h0
    have := congrArg (algebraMap Lambda LambdaField) h0
    rw [map_mul, ← hH1, ← hH2, map_zero] at this
    exact mul_ne_zero nH1 nH2 this
  have hlog : ∀ i : ℕ+, (H1 * H2) * pderiv i (F1 * F2) = (F1 * F2) * pderiv i (H1 * H2) := by
    intro i
    have h := paired_logDeriv_common hF hH h0F h0H hlastF hlastH hH0 hχ
      (exists_letter_derivation m) (exists_variation m) eF eF' eH eH'
      (isVariation_letterDer (i : ℕ) m i.pos)
    have hPF : (squareOf (mulMat m jtSeries) eF).det * (squareOf (mulMat m jtSeries) eF').det =
        algebraMap Lambda LambdaField (F1 * F2) := by rw [hF1, hF2, map_mul]
    have hPH : (squareOf (mulMat m jtSeries) eH).det * (squareOf (mulMat m jtSeries) eH').det =
        algebraMap Lambda LambdaField (H1 * H2) := by rw [hH1, hH2, map_mul]
    rw [hPF, hPH, extendDer_algebraMap, extendDer_algebraMap, letterDer_eq_pderiv,
      letterDer_eq_pderiv] at h
    have hFne : algebraMap Lambda LambdaField (F1 * F2) ≠ 0 := by
      rw [← hPF]; exact mul_ne_zero nF1 nF2
    have hHne : algebraMap Lambda LambdaField (H1 * H2) ≠ 0 := by
      rw [← hPH]; exact mul_ne_zero nH1 nH2
    rw [div_eq_div_iff hFne hHne, ← map_mul, ← map_mul] at h
    apply IsFractionRing.injective Lambda LambdaField
    rw [mul_comm (H1 * H2), mul_comm (F1 * F2)]
    exact h
  obtain ⟨κ, hκ, hκe⟩ := proportional_of_logDeriv (F1 * F2) (H1 * H2) hA hB hlog
  refine ⟨κ, hκ, ?_⟩
  rw [hF1, hF2, hH1, hH2, ← map_mul, ← map_mul, ← map_mul, hκe]

end SkewRestorationClock.Ribbon
