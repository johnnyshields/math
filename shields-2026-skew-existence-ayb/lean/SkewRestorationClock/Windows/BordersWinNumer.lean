/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinNumer.lean (cited clock)
import SkewRestorationClock.Operators.Specialize

/-!
# The numerator coordinates are nonzero at the actual letters

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): the numerator coefficients `[H G]_i`, `0 < i < M`, of a connected
diagram vanish exactly at the interior rows, also at the actual letters `h_k`.

The numerator coefficient at `i` is `h_i + ∑_j [s_j ≤ i] G_j h_{i - s_j}` (`numeratorOf_coeff`).  Over
the actual letters, `det T` times it is the image of a polynomial in `Λ`; the map `h_k ↦ H_k / ϑ`
takes that polynomial to `ϑ^{-(n+1)}` times the coherent value, which is nonzero off the rows
(`numeratorOf_letters_ne_zero`).  `BordersWinSupp` reads this on `V = H U`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe Matrix PowerSeries
  SkewRestorationClock.Operators

theorem numeratorOf_coeff {L : Type*} [Field L] {n : ℕ} (h : ℕ → L) (D : BetaDiagram (n + 1))
    {i : ℕ} (hi : i < SkewCoframeRigidity.Coframe.span D) :
    (numeratorOf h D).coeff i = h i + ∑ j : Fin n,
      if colPos D j ≤ i then coframeVecOf h D j * h (i - colPos D j) else 0 := by
  classical
  unfold numeratorOf seriesOf coframeOf
  rw [PowerSeries.coeff_trunc, if_pos hi]
  have hcoe : ((1 + ∑ j : Fin n, Polynomial.C (coframeVecOf h D j) * Polynomial.X ^ colPos D j :
      Polynomial L) : PowerSeries L) =
      1 + ∑ j : Fin n, PowerSeries.C (coframeVecOf h D j) * PowerSeries.X ^ colPos D j := by
    have hs : ((∑ j : Fin n, Polynomial.C (coframeVecOf h D j) * Polynomial.X ^ colPos D j :
        Polynomial L) : PowerSeries L) =
        ∑ j : Fin n, ((Polynomial.C (coframeVecOf h D j) * Polynomial.X ^ colPos D j :
          Polynomial L) : PowerSeries L) := by
      have := map_sum (Polynomial.coeToPowerSeries.ringHom (R := L))
        (fun j : Fin n => Polynomial.C (coframeVecOf h D j) * Polynomial.X ^ colPos D j)
        Finset.univ
      exact this
    rw [Polynomial.coe_add, Polynomial.coe_one, hs]
    simp [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  rw [hcoe, mul_add, mul_one, Finset.mul_sum, map_add, map_sum]
  simp only [PowerSeries.coeff_mk]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, mul_comm (PowerSeries.mk h), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  split_ifs <;> simp

theorem numeratorOf_letters_ne_zero {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.Connected)
    {i : ℕ} (h0 : 0 < i) (hM : i < SkewCoframeRigidity.Coframe.span D) (hi : i ∉ rowSet D) :
    (numeratorOf Prof.letters D).coeff i ≠ 0 := by
  classical
  set c : CohField := (cohLetters 0)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero cohLetters_zero_ne_zero
  set TΛ : Matrix (Fin n) (Fin n) Lambda :=
    Matrix.of fun i j => hh (D.row i.succ - D.col j.castSucc) with hTΛ
  set topΛ : Fin n → Lambda := fun i => hh (D.row i.succ - D.col (Fin.last n)) with htopΛ
  have hT : properMatrixOf Prof.letters D = TΛ.map (algebraMap Lambda LambdaField) := by
    ext i j
    simp only [properMatrixOf, Matrix.of_apply, Matrix.map_apply, hTΛ]
    exact Prof.letterOf_letters _
  have htop : topVecOf Prof.letters D = fun i => algebraMap Lambda LambdaField (topΛ i) := by
    ext i
    simp only [topVecOf, htopΛ]
    exact Prof.letterOf_letters _
  have hTE : TΛ.map thetaMap = c • properMatrixOf cohLetters D := by
    ext i j
    simp only [hTΛ, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      properMatrixOf, thetaMap_hh, hc]
  have htE : (thetaMap ∘ topΛ) = c • topVecOf cohLetters D := by
    ext i
    simp only [Function.comp_apply, htopΛ, Pi.smul_apply, smul_eq_mul, topVecOf, thetaMap_hh, hc]
  have hdetE : thetaMap TΛ.det = c ^ n * (properMatrixOf cohLetters D).det := by
    have := RingHom.map_det thetaMap TΛ
    rw [RingHom.mapMatrix_apply, hTE, Matrix.det_smul, Fintype.card_fin] at this
    exact this
  have hdetne : TΛ.det ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hdetE
    exact mul_ne_zero (pow_ne_zero n hc0) (properDet_cohLetters_ne_zero hD) hdetE.symm
  have hne : (numeratorOf cohLetters D).coeff i ≠ 0 :=
    (numerator_coeff_eq_zero_iff hD h0 hM).not.mpr hi
  -- the polynomial over `Λ`
  have hlet : ∀ k : ℕ, Prof.letters k = algebraMap Lambda LambdaField (hh k) := fun k =>
    (letterOf_natCast Prof.letters k).symm.trans (Prof.letterOf_letters k)
  have hcoh : ∀ k : ℕ, thetaMap (hh k) = c * cohLetters k := fun k => by
    rw [thetaMap_hh, letterOf_natCast]
  set P : Lambda := TΛ.det * hh i - ∑ j : Fin n,
      if colPos D j ≤ i then (TΛ.adjugate *ᵥ topΛ) j * hh ((i - colPos D j : ℕ) : ℤ) else 0
    with hP
  -- the image of `P` over the actual letters
  have hdetE' : algebraMap Lambda LambdaField TΛ.det ≠ 0 := fun h =>
    hdetne ((IsFractionRing.injective Lambda LambdaField) (by simpa using h))
  have hadj : (TΛ.map (algebraMap Lambda LambdaField)).adjugate =
      TΛ.adjugate.map (algebraMap Lambda LambdaField) := by
    have := RingHom.map_adjugate (algebraMap Lambda LambdaField) TΛ
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    exact this.symm
  have hdet' : (TΛ.map (algebraMap Lambda LambdaField)).det =
      algebraMap Lambda LambdaField TΛ.det := by
    have := RingHom.map_det (algebraMap Lambda LambdaField) TΛ
    rw [RingHom.mapMatrix_apply] at this
    exact this.symm
  have hGl : ∀ j : Fin n, coframeVecOf Prof.letters D j =
      -(algebraMap Lambda LambdaField TΛ.det)⁻¹ *
        algebraMap Lambda LambdaField ((TΛ.adjugate *ᵥ topΛ) j) := fun j => by
    rw [coframeVecOf_eq_adjugate, hT, htop, hadj, hdet']
    have := RingHom.map_mulVec (algebraMap Lambda LambdaField) TΛ.adjugate topΛ j
    rw [show (TΛ.adjugate.map (algebraMap Lambda LambdaField) *ᵥ
        fun i => algebraMap Lambda LambdaField (topΛ i)) j =
        algebraMap Lambda LambdaField ((TΛ.adjugate *ᵥ topΛ) j) from this.symm]
    ring
  have hPmap : algebraMap Lambda LambdaField P =
      algebraMap Lambda LambdaField TΛ.det * (numeratorOf Prof.letters D).coeff i := by
    rw [numeratorOf_coeff _ _ hM, mul_add, Finset.mul_sum, hP, map_sub, map_mul, map_sum, hlet i,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : colPos D j ≤ i
    · simp only [hj, ite_true, map_mul, hGl j, hlet (i - colPos D j)]
      field_simp
    · simp [hj]
  -- the image of `P` under `θ`
  have hdetc : (properMatrixOf cohLetters D).det ≠ 0 := properDet_cohLetters_ne_zero hD
  have hadjE : TΛ.adjugate.map thetaMap = (TΛ.map thetaMap).adjugate := by
    have := RingHom.map_adjugate thetaMap TΛ
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    exact this
  have hAj : ∀ j : Fin n, thetaMap ((TΛ.adjugate *ᵥ topΛ) j) =
      c ^ n * ((properMatrixOf cohLetters D).adjugate *ᵥ topVecOf cohLetters D) j := fun j => by
    rw [RingHom.map_mulVec, hadjE, hTE, htE, Matrix.adjugate_smul, Matrix.smul_mulVec,
      Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Fintype.card_fin]
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ j).elim0
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  have hcf : ∀ j : Fin n, coframeVecOf cohLetters D j =
      -((properMatrixOf cohLetters D).det)⁻¹ *
        ((properMatrixOf cohLetters D).adjugate *ᵥ topVecOf cohLetters D) j := fun j => by
    rw [coframeVecOf_eq_adjugate]; ring
  have hsum : thetaMap (∑ j : Fin n, if colPos D j ≤ i then
      (TΛ.adjugate *ᵥ topΛ) j * hh ((i - colPos D j : ℕ) : ℤ) else 0) =
      ∑ j : Fin n, if colPos D j ≤ i then
        c ^ n * ((properMatrixOf cohLetters D).adjugate *ᵥ topVecOf cohLetters D) j *
          (c * cohLetters (i - colPos D j)) else 0 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : colPos D j ≤ i
    · simp only [hj, ite_true, map_mul, hAj j, hcoh]
    · simp [hj]
  have hPθ : thetaMap P = c ^ (n + 1) * (properMatrixOf cohLetters D).det *
      (numeratorOf cohLetters D).coeff i := by
    rw [numeratorOf_coeff _ _ hM, hP, map_sub, map_mul, hsum, hdetE, hcoh i, mul_add,
      Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have key : ∀ j : Fin n, c ^ (n + 1) * (properMatrixOf cohLetters D).det *
        (if colPos D j ≤ i then coframeVecOf cohLetters D j * cohLetters (i - colPos D j)
          else 0) =
        -(if colPos D j ≤ i then
          c ^ n * ((properMatrixOf cohLetters D).adjugate *ᵥ topVecOf cohLetters D) j *
            (c * cohLetters (i - colPos D j)) else 0) := fun j => by
      by_cases hj : colPos D j ≤ i
      · simp only [hj, ite_true, hcf j]
        field_simp
        ring
      · simp [hj]
    simp only [key]
    ring
  intro h0'
  rw [h0', mul_zero] at hPmap
  have hPz : P = 0 := (IsFractionRing.injective Lambda LambdaField) (by simpa using hPmap)
  rw [hPz, map_zero] at hPθ
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc0) (properDet_cohLetters_ne_zero hD)) hne
    hPθ.symm

end SkewRestorationClock.Windows
