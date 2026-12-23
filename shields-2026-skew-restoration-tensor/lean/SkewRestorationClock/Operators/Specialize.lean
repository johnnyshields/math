/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Specialize.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Operators.CoframeIdent

/-!
# The coherent unit `ϑ = 1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): the coframe coordinates of a connected diagram are nonzero at the actual
letters `h_k` (`h_0 = 1`), not only at the generic coherent letters `ϑ, H_1, H_2, …`.

The ring map `E : Λ → Frac ℚ[ϑ, H_1, …]`, `h_k ↦ H_k/ϑ`, takes the proper matrix and the right-hand
side of the actual letters to `ϑ⁻¹` times those of the coherent letters.  The numerator
`(adj T · top)_j` of a coframe coefficient scales by the nonzero factor `ϑ^{-n}`, so it vanishes at
the actual letters only if it vanishes at the coherent ones (`coframeVecOf_letters_ne_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe Matrix PowerSeries

/-- The map `Λ → Frac ℚ[ϑ, H_1, …]`, `h_k ↦ H_k / ϑ`. -/
noncomputable def thetaMap : Lambda →+* CohField :=
  (MvPolynomial.aeval (fun k : ℕ+ => cohLetters (k : ℕ) * (cohLetters 0)⁻¹) :
    Lambda →ₐ[ℚ] CohField).toRingHom

theorem cohLetters_zero_ne_zero : cohLetters 0 ≠ 0 := by
  unfold cohLetters
  exact (map_ne_zero_iff (algebraMap CohRing CohField)
    (IsFractionRing.injective CohRing CohField)).2 (MvPolynomial.X_ne_zero 0)

theorem thetaMap_hh (z : ℤ) : thetaMap (hh z) = (cohLetters 0)⁻¹ * letterOf cohLetters z := by
  have h0 := cohLetters_zero_ne_zero
  by_cases hz : z < 0
  · simp [hh_of_neg hz, letterOf, hz]
  · simp only [hh, hz, if_false, hPos, letterOf]
    split_ifs with hk
    · have : thetaMap (MvPolynomial.X ⟨z.toNat, hk⟩) =
          cohLetters z.toNat * (cohLetters 0)⁻¹ := by
        exact MvPolynomial.aeval_X (fun k : ℕ+ => cohLetters (k : ℕ) * (cohLetters 0)⁻¹)
          ⟨z.toNat, hk⟩
      rw [this]; ring
    · have : z.toNat = 0 := by omega
      simp [this, h0]

/-- The coframe coefficient of a diagram, in terms of the adjugate numerator. -/
theorem coframeVecOf_eq_adjugate {L : Type*} [Field L] {n : ℕ} (h : ℕ → L) (D : BetaDiagram (n + 1))
    (j : Fin n) : coframeVecOf h D j =
      -((properMatrixOf h D).det⁻¹ * ((properMatrixOf h D).adjugate *ᵥ topVecOf h D) j) := by
  unfold coframeVecOf
  rw [Pi.neg_apply, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul]

theorem coframeVecOf_letters_ne_zero {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.Connected)
    (j : Fin n) : coframeVecOf Prof.letters D j ≠ 0 := by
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
  -- the coherent coefficient is nonzero
  have hne : coframeVecOf cohLetters D j ≠ 0 := by
    have h1 := (coframe_coeff_ne_zero_iff hD (colPos_pos D j)).mpr
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rwa [coframe_coeff_colPos] at h1
  intro h0
  rw [coframeVecOf_eq_adjugate, hT, htop] at h0
  have hadj : (TΛ.map (algebraMap Lambda LambdaField)).adjugate =
      TΛ.adjugate.map (algebraMap Lambda LambdaField) := by
    have := RingHom.map_adjugate (algebraMap Lambda LambdaField) TΛ
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    exact this.symm
  have hdet' : (TΛ.map (algebraMap Lambda LambdaField)).det = algebraMap Lambda LambdaField TΛ.det := by
    have := RingHom.map_det (algebraMap Lambda LambdaField) TΛ
    rw [RingHom.mapMatrix_apply] at this
    exact this.symm
  have hnum : (TΛ.adjugate *ᵥ topΛ) j = 0 := by
    rw [hadj, hdet'] at h0
    have h1 : algebraMap Lambda LambdaField ((TΛ.adjugate *ᵥ topΛ) j) = 0 := by
      rw [RingHom.map_mulVec]
      have hdne : algebraMap Lambda LambdaField TΛ.det ≠ 0 := fun h =>
        hdetne ((IsFractionRing.injective Lambda LambdaField) (by simpa using h))
      have := neg_eq_zero.mp h0
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (inv_eq_zero.mp h) hdne
      · exact h
    exact (IsFractionRing.injective Lambda LambdaField) (by simpa using h1)
  have h2 : thetaMap ((TΛ.adjugate *ᵥ topΛ) j) = 0 := by rw [hnum, map_zero]
  have hadjE : TΛ.adjugate.map thetaMap = (TΛ.map thetaMap).adjugate := by
    have := RingHom.map_adjugate thetaMap TΛ
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    exact this
  rw [RingHom.map_mulVec, hadjE, hTE, htE, Matrix.adjugate_smul, Matrix.smul_mulVec,
    Matrix.mulVec_smul] at h2
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  have h3 : ((properMatrixOf cohLetters D).adjugate *ᵥ topVecOf cohLetters D) j = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (pow_ne_zero _ hc0)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hc0
      · exact h
  apply hne
  rw [coframeVecOf_eq_adjugate, h3, mul_zero, neg_zero]

namespace Prof

variable {n : ℕ} (P : Profile n)

/-- **`hsup` for a board**: the coefficient of `U_B` at `s > 0` is nonzero exactly at the selected
columns of the proper square. -/
theorem coeff_unitU_ne_zero_iff {s : Fin (span P + 1)} (hs : 0 < (s : ℕ)) :
    coeff (s : ℕ) (unitU (span P) (properPaddedInverse P) jtSeries) ≠ 0 ↔
      ∃ j : Fin n, properCol P j = s := by
  constructor
  · intro h
    by_contra hnot
    apply h
    have hL := isPaddedInverse_properPaddedInverse P
    have h1 : coeff (s : ℕ) (unitU (span P) (properPaddedInverse P) jtSeries) =
        borderU (mulMat (span P) jtSeries) (properPaddedInverse P) 0 s := by
      rw [borderU_eq_unitU]; rfl
    rw [h1]
    refine borderU_eq_zero 0 hL.row_eq_zero ?_ (fun h0 => by rw [h0] at hs; simp at hs)
    intro hc
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hc
    exact hnot ⟨j, hj⟩
  · rintro ⟨j, rfl⟩
    rw [coeff_unitU_eq_coframeVec]
    exact coframeVecOf_letters_ne_zero (toBeta P) (toBeta_connected P) j

end Prof

end SkewRestorationClock.Operators
