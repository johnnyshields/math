/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WindowPaired.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WindowTrace
import SkewRestorationClock.Ribbon.PairedScalar
import SkewRestorationClock.Ribbon.EdgeCommon
import SkewRestorationClock.Ribbon.ColorCounts
import SkewRestorationClock.Ribbon.LogDerivKernel

/-!
# The paired product of the local determinants of a cut square

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "On any common cut square the paired product of the two weak
determinants and the sum of their ranks are determined, hence also the total multiplicity in the two
readings of each connected whole function and of the isolated units."

`window_paired`: for two boards with the same terminal Schur complement (a source and a mate), a window
with cuts at both ends in the four readings, and increasing pairings of the local selected squares,
the product of the local determinants of the two readings of the source equals a nonzero rational
multiple of that of the mate, and the sums of the local column counts agree.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators SkewGluing

theorem div_leibniz {K : Type*} [Field K] (x y dx dy : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * dy + y * dx) / (x * y) = dx / x + dy / y := by
  field_simp
  ring

section Paired

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧}

/-- The logarithmic variation of the local determinant of a reading. -/
theorem local_logDeriv {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last m ∉ I) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a)
    (hc2 : IsCut L (a + (w + 1)))
    (e : (Finset.univ.filter fun j => winEmb a w hw j ∈ C) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ I))
    {D : Derivation ℤ K K} {f : K⟦X⟧} (hD : IsVariation D m H f) :
    D (squareOf (mulMat w H) e).det / (squareOf (mulMat w H) e).det =
      Matrix.trace (mulMat w f * blk (projOp m L H) a a (w + 1)) := by
  have hU : constantCoeff (unitU m L H) ≠ 0 := by
    rw [constantCoeff_unitU L H (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hloc := isPaddedInverse_blk hL hw hc1 hc2
  rw [window_logDeriv D hL hw hc1 hc2 (unitU m L H) hU hD ?_ e]
  · exact mul_div_cancel_left₀ _ (det_square_ne_zero hloc e)
  · intro i hi _ _
    have : i ≠ Fin.last m := fun h => hlast (h ▸ hi)
    exact Fin.val_lt_last this

/-- **The paired logarithmic variation of the local determinants is common.** -/
theorem window_paired_logDeriv {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, IsVariation D m H (X ^ k))
    {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hF1 : IsCut LF a) (hF2 : IsCut LF (a + (w + 1)))
    (hF3 : IsCut (antiT LF) a) (hF4 : IsCut (antiT LF) (a + (w + 1)))
    (hH1 : IsCut LH a) (hH2 : IsCut LH (a + (w + 1)))
    (hH3 : IsCut (antiT LH) a) (hH4 : IsCut (antiT LH) (a + (w + 1)))
    (eF : (Finset.univ.filter fun j => winEmb a w hw j ∈ CF) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ IF))
    (eF' : (Finset.univ.filter fun j => winEmb a w hw j ∈ IF.map Fin.revPerm.toEmbedding) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ CF.map Fin.revPerm.toEmbedding))
    (eH : (Finset.univ.filter fun j => winEmb a w hw j ∈ CH) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ IH))
    (eH' : (Finset.univ.filter fun j => winEmb a w hw j ∈ IH.map Fin.revPerm.toEmbedding) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ CH.map Fin.revPerm.toEmbedding))
    {D : Derivation ℤ K K} {f : K⟦X⟧} (hD : IsVariation D m H f) :
    D ((squareOf (mulMat w H) eF).det * (squareOf (mulMat w H) eF').det) /
        ((squareOf (mulMat w H) eF).det * (squareOf (mulMat w H) eF').det) =
      D ((squareOf (mulMat w H) eH).det * (squareOf (mulMat w H) eH').det) /
        ((squareOf (mulMat w H) eH).det * (squareOf (mulMat w H) eH').det) := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have n1 := det_square_ne_zero (isPaddedInverse_blk hF hw hF1 hF2) eF
  have n2 := det_square_ne_zero (isPaddedInverse_blk hF' hw hF3 hF4) eF'
  have n3 := det_square_ne_zero (isPaddedInverse_blk hH hw hH1 hH2) eH
  have n4 := det_square_ne_zero (isPaddedInverse_blk hH' hw hH3 hH4) eH'
  have l1 := local_logDeriv hF h0F hlastF hw hF1 hF2 eF hD
  have l2 := local_logDeriv hF' h0F' hlF' hw hF3 hF4 eF' hD
  have l3 := local_logDeriv hH h0H hlastH hw hH1 hH2 eH hD
  have l4 := local_logDeriv hH' h0H' hlH' hw hH3 hH4 eH' hD
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ hder hvar
  have hblk := congrArg (fun X => blk X a a (w + 1)) hsum
  simp only [blk_add] at hblk
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    div_leibniz _ _ _ _ n1 n2, div_leibniz _ _ _ _ n3 n4, l1, l2, l3, l4]
  have h := congrArg (fun X => Matrix.trace (mulMat w f * X)) hblk
  simp only [Matrix.mul_add, Matrix.trace_add] at h
  exact h

/-- The trace of the principal block of `P` is the number of selected columns of the window. -/
theorem window_trace_card {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : 0 ∉ C) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) :
    Matrix.trace (blk (projOp m L H) a a (w + 1)) =
      ((Finset.univ.filter fun j => winEmb a w hw j ∈ C).card : K) := by
  have hU : constantCoeff (unitU m L H) ≠ 0 := by
    rw [constantCoeff_unitU L H (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hloc := isPaddedInverse_blk hL hw hc1 hc2
  have := trace_projOpOf (blk L a a (w + 1)) H (unitU m L H) 1 hU
  rw [mulMat_one, Matrix.one_mul, mul_one, hloc.trace_mul] at this
  have e := blk_projOpOf L H (unitU m L H) hw hc1 hc2
  change (blk (projOpOf L H (unitU m L H)) a a (w + 1)).trace = _
  rw [e]
  exact this

/-- **The sum of the local ranks is common.** -/
theorem window_rank_common [CharZero K] {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, IsVariation D m H (X ^ k))
    {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hF1 : IsCut LF a) (hF2 : IsCut LF (a + (w + 1)))
    (hF3 : IsCut (antiT LF) a) (hF4 : IsCut (antiT LF) (a + (w + 1)))
    (hH1 : IsCut LH a) (hH2 : IsCut LH (a + (w + 1)))
    (hH3 : IsCut (antiT LH) a) (hH4 : IsCut (antiT LH) (a + (w + 1))) :
    (Finset.univ.filter fun j => winEmb a w hw j ∈ CF).card +
      (Finset.univ.filter fun j => winEmb a w hw j ∈ IF.map Fin.revPerm.toEmbedding).card =
    (Finset.univ.filter fun j => winEmb a w hw j ∈ CH).card +
      (Finset.univ.filter fun j => winEmb a w hw j ∈ IH.map Fin.revPerm.toEmbedding).card := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ hder hvar
  have hblk := congrArg (fun X => Matrix.trace (blk X a a (w + 1))) hsum
  simp only [blk_add, Matrix.trace_add] at hblk
  rw [window_trace_card hF h0F hw hF1 hF2, window_trace_card hF' h0F' hw hF3 hF4,
    window_trace_card hH h0H hw hH1 hH2, window_trace_card hH' h0H' hw hH3 hH4] at hblk
  exact_mod_cast hblk

end Paired

section Scalar

variable {m : ℕ}

/-- **The paired product of the local determinants is common up to a nonzero rational scalar.** -/
theorem window_paired_scalar
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hF1 : IsCut LF a) (hF2 : IsCut LF (a + (w + 1)))
    (hF3 : IsCut (antiT LF) a) (hF4 : IsCut (antiT LF) (a + (w + 1)))
    (hH1 : IsCut LH a) (hH2 : IsCut LH (a + (w + 1)))
    (hH3 : IsCut (antiT LH) a) (hH4 : IsCut (antiT LH) (a + (w + 1)))
    (eF : (Finset.univ.filter fun j => winEmb a w hw j ∈ CF) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ IF))
    (eF' : (Finset.univ.filter fun j => winEmb a w hw j ∈ IF.map Fin.revPerm.toEmbedding) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ CF.map Fin.revPerm.toEmbedding))
    (eH : (Finset.univ.filter fun j => winEmb a w hw j ∈ CH) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ IH))
    (eH' : (Finset.univ.filter fun j => winEmb a w hw j ∈ IH.map Fin.revPerm.toEmbedding) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ CH.map Fin.revPerm.toEmbedding)) :
    ∃ κ : ℚ, κ ≠ 0 ∧ detΛ eF * detΛ eF' = MvPolynomial.C κ * (detΛ eH * detΛ eH') := by
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have nF1 := det_square_ne_zero (isPaddedInverse_blk hF hw hF1 hF2) eF
  have nF2 := det_square_ne_zero (isPaddedInverse_blk hF' hw hF3 hF4) eF'
  have nH1 := det_square_ne_zero (isPaddedInverse_blk hH hw hH1 hH2) eH
  have nH2 := det_square_ne_zero (isPaddedInverse_blk hH' hw hH3 hH4) eH'
  rw [det_square_jt_eq] at nF1 nF2 nH1 nH2
  have hA : detΛ eF * detΛ eF' ≠ 0 := by
    intro h0
    have := congrArg (algebraMap Lambda LambdaField) h0
    rw [map_mul, map_zero] at this
    exact mul_ne_zero (fun h => nF1 h) (fun h => nF2 h) this
  have hB : detΛ eH * detΛ eH' ≠ 0 := by
    intro h0
    have := congrArg (algebraMap Lambda LambdaField) h0
    rw [map_mul, map_zero] at this
    exact mul_ne_zero (fun h => nH1 h) (fun h => nH2 h) this
  have hlog : ∀ i : ℕ+, (detΛ eH * detΛ eH') * MvPolynomial.pderiv i (detΛ eF * detΛ eF') =
      (detΛ eF * detΛ eF') * MvPolynomial.pderiv i (detΛ eH * detΛ eH') := by
    intro i
    have h := window_paired_logDeriv hF hH h0F h0H hlastF hlastH hH0 hχ
      (exists_letter_derivation m) (exists_variation m) hw hF1 hF2 hF3 hF4 hH1 hH2 hH3 hH4
      eF eF' eH eH' (isVariation_letterDer (i : ℕ) m i.pos)
    have hPF : (squareOf (mulMat w jtSeries) eF).det * (squareOf (mulMat w jtSeries) eF').det =
        algebraMap Lambda LambdaField (detΛ eF * detΛ eF') := by
      rw [det_square_jt_eq, det_square_jt_eq, map_mul]
    have hPH : (squareOf (mulMat w jtSeries) eH).det * (squareOf (mulMat w jtSeries) eH').det =
        algebraMap Lambda LambdaField (detΛ eH * detΛ eH') := by
      rw [det_square_jt_eq, det_square_jt_eq, map_mul]
    rw [hPF, hPH, extendDer_algebraMap, extendDer_algebraMap, letterDer_eq_pderiv,
      letterDer_eq_pderiv] at h
    have hFne : algebraMap Lambda LambdaField (detΛ eF * detΛ eF') ≠ 0 := by
      rw [← hPF]; rw [hPF]; exact fun h => hA (IsFractionRing.injective Lambda LambdaField
        (by rw [h, map_zero]))
    have hHne : algebraMap Lambda LambdaField (detΛ eH * detΛ eH') ≠ 0 := by
      exact fun h => hB (IsFractionRing.injective Lambda LambdaField (by rw [h, map_zero]))
    rw [div_eq_div_iff hFne hHne, ← map_mul, ← map_mul] at h
    apply IsFractionRing.injective Lambda LambdaField
    rw [mul_comm (detΛ eH * detΛ eH'), mul_comm (detΛ eF * detΛ eF')]
    exact h
  exact proportional_of_logDeriv _ _ hA hB hlog

/-- **The total multiplicity of a prime in the local determinants is common.**  The sum over the two
readings of the multiplicity of a prime `s` in the local determinant of the window is the same for
the source and the mate. -/
theorem window_mult_common
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hF1 : IsCut LF a) (hF2 : IsCut LF (a + (w + 1)))
    (hF3 : IsCut (antiT LF) a) (hF4 : IsCut (antiT LF) (a + (w + 1)))
    (hH1 : IsCut LH a) (hH2 : IsCut LH (a + (w + 1)))
    (hH3 : IsCut (antiT LH) a) (hH4 : IsCut (antiT LH) (a + (w + 1)))
    (eF : (Finset.univ.filter fun j => winEmb a w hw j ∈ CF) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ IF))
    (eF' : (Finset.univ.filter fun j => winEmb a w hw j ∈ IF.map Fin.revPerm.toEmbedding) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ CF.map Fin.revPerm.toEmbedding))
    (eH : (Finset.univ.filter fun j => winEmb a w hw j ∈ CH) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ IH))
    (eH' : (Finset.univ.filter fun j => winEmb a w hw j ∈ IH.map Fin.revPerm.toEmbedding) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ CH.map Fin.revPerm.toEmbedding))
    {s : Lambda} (hs : Prime s) :
    emultiplicity s (detΛ eF) + emultiplicity s (detΛ eF') =
      emultiplicity s (detΛ eH) + emultiplicity s (detΛ eH') := by
  obtain ⟨κ, hκ, h⟩ := window_paired_scalar hF hH h0F h0H hlastF hlastH hχ hw hF1 hF2 hF3 hF4
    hH1 hH2 hH3 hH4 eF eF' eH eH'
  rw [← emultiplicity_mul hs, ← emultiplicity_mul hs, h]
  have hu : IsUnit (MvPolynomial.C κ : Lambda) := (isUnit_iff_ne_zero.mpr hκ).map MvPolynomial.C
  exact emultiplicity_eq_of_associated_right (associated_isUnit_mul_left_iff hu |>.mpr
    (Associated.refl _) |>.symm.symm) |>.symm ▸ rfl

end Scalar

end SkewRestorationClock.Ribbon
