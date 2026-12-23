-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedMatrixPowersFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedMatrixPowersFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedMatrixPowersFinal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedAtlasBridgeProof
import SkewRibbonRecognition.Cofaces.MatrixPowersOutcome
import SkewRibbonRecognition.Children.SplLandingDichotomy

/-!
# The consumer of the crossed-assignment dichotomy

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: the landing dichotomy
`(G = G' ∧ A = A') ∨ (G = A' ∧ A = G')` with `A = [H̄^p C]_{<M}` and `p = m` the exponent of the
clock series, yields `MatrixPowersOutcome L` for every integer `m`: `m = 0` through the coframes
(`matrixPowersOutcome_of_dichotomy_p0`), `m ≥ 1` through `AtlasBridgeRow2` and `outcome_row`,
`m ≤ -1` through `AtlasBridgeCol2` and `outcome_column`; the first alternative gives equal flags.

* `tprod_cancel`, `mixedOutcome_of_dichotomy`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap
  SkewCofactorIndependence SkewRibbonRecognition PowerSeries

theorem tprod_cancel {K : Type*} [Field K] (M : ℕ) (Sx : PowerSeries K)
    (hc : PowerSeries.coeff 0 Sx ≠ 0) (C C' : Polynomial K)
    (hC : ∀ k, M ≤ k → C.coeff k = 0) (hC' : ∀ k, M ≤ k → C'.coeff k = 0)
    (h : tprod M (fun k => PowerSeries.coeff k Sx / PowerSeries.coeff 0 Sx) C =
      tprod M (fun k => PowerSeries.coeff k Sx / PowerSeries.coeff 0 Sx) C') : C = C' := by
  set c := PowerSeries.coeff 0 Sx with hcdef
  set S : PowerSeries K := c⁻¹ • Sx with hS
  have hS0 : PowerSeries.constantCoeff S = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hS, map_smul, smul_eq_mul,
      inv_mul_cancel₀ hc]
  rw [tprod_smul, tprod_smul, tprod_eq_trunc, tprod_eq_trunc] at h
  have hcong : Cong M (S * (C : PowerSeries K)) (S * (C' : PowerSeries K)) := by
    refine cong_iff.mpr fun j hj => ?_
    have := congrArg (fun q => Polynomial.coeff q j) h
    simp only [PowerSeries.coeff_trunc, if_pos hj] at this
    exact this
  have h2 := cong_mul (Cong.refl' S⁻¹) hcong
  have hSS : S⁻¹ * S = 1 := PowerSeries.inv_mul_cancel _ (by rw [hS0]; exact one_ne_zero)
  rw [← mul_assoc, ← mul_assoc, hSS, one_mul, one_mul] at h2
  ext k
  by_cases hk : k < M
  · have := cong_iff.mp h2 k hk
    simpa [Polynomial.coeff_coe] using this
  · rw [hC k (by omega), hC' k (by omega)]

theorem constantCoeff_atlasC (PC : Finset ℕ) (h : ∀ m ∈ PC, m ≠ 0) :
    PowerSeries.constantCoeff (atlasC PC) = 1 := by
  unfold atlasC
  simp only [map_add, map_one, map_sum, map_mul, PowerSeries.constantCoeff_C, map_pow,
    PowerSeries.constantCoeff_X]
  rw [Finset.sum_eq_zero fun m hm => by rw [zero_pow (h m hm), mul_zero], add_zero]

theorem constantCoeff_atlasQ (NR : Finset ℕ) (h : ∀ m ∈ NR, m ≠ 0) :
    PowerSeries.constantCoeff (atlasQ NR) = 1 := by
  unfold atlasQ
  simp only [map_add, map_one, map_sum, map_mul, PowerSeries.constantCoeff_C, map_pow,
    PowerSeries.constantCoeff_X]
  rw [Finset.sum_eq_zero fun m hm => by rw [zero_pow (h m hm), mul_zero], add_zero]

theorem exists_T_row (NR PC : Finset ℕ) (hPC : ∀ m ∈ PC, m ≠ 0) (p : ℕ) :
    ∃ T : PowerSeries (MvPolynomial (ℕ ⊕ ℕ) ℚ), atlasC PC ^ p * T = atlasQ NR ^ (p + 1) := by
  have h : PowerSeries.constantCoeff (atlasC PC ^ p) = ((1 : (MvPolynomial (ℕ ⊕ ℕ) ℚ)ˣ) :
      MvPolynomial (ℕ ⊕ ℕ) ℚ) := by
    rw [map_pow, constantCoeff_atlasC PC hPC, one_pow]; rfl
  refine ⟨PowerSeries.invOfUnit (atlasC PC ^ p) 1 * atlasQ NR ^ (p + 1), ?_⟩
  rw [← mul_assoc, PowerSeries.mul_invOfUnit _ _ h, one_mul]

theorem exists_T_col (NR PC : Finset ℕ) (hNR : ∀ m ∈ NR, m ≠ 0) (m : ℕ) :
    ∃ T : PowerSeries (MvPolynomial (ℕ ⊕ ℕ) ℚ), atlasQ NR ^ m * T = atlasC PC ^ (m + 1) := by
  have h : PowerSeries.constantCoeff (atlasQ NR ^ m) = ((1 : (MvPolynomial (ℕ ⊕ ℕ) ℚ)ˣ) :
      MvPolynomial (ℕ ⊕ ℕ) ℚ) := by
    rw [map_pow, constantCoeff_atlasQ NR hNR, one_pow]; rfl
  refine ⟨PowerSeries.invOfUnit (atlasQ NR ^ m) 1 * atlasC PC ^ (m + 1), ?_⟩
  rw [← mul_assoc, PowerSeries.mul_invOfUnit _ _ h, one_mul]

theorem leftCoframeOf_eq_rotate (L : LandingData) (s : ℕ) {n : ℕ} (P : Profile n) :
    leftCoframeOf (hMix L s) (betaDiagramOf P) = coframeOf (hMix L s) (betaDiagramOf P.rotate) := by
  have hT0 : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P)).det :=
    isUnit_iff_ne_zero.mpr (properDet_hMix_ne_zero s
      (SkewRibbonRecognition.Endpoints.betaDiagramOf_connected P))
  exact (leftCoframe_eq_leftCoframeOf (hMix L s) P hT0).symm

theorem leftCoframeOf_coeff_ge (L : LandingData) (s : ℕ) {n : ℕ} (P : Profile n) {k : ℕ}
    (hk : (P.xi 0).toNat ≤ k) :
    (leftCoframeOf (hMix L s) (betaDiagramOf P)).coeff k = 0 := by
  rw [leftCoframeOf_eq_rotate]
  have hx : P.rotate.xi 0 = P.xi 0 := by
    rw [Profile.xi_rotate, Fin.rev_zero, P.zeta_last, sub_zero]
  exact SkewRibbonRecognition.coframeOf_coeff_ge P.rotate _ (by rw [hx]; exact hk)

theorem mixedOutcome_of_dichotomy (L : LandingData) (s : ℕ) (m : ℤ)
    (h :
      let Hb : ℕ → CoordField (LandingCoords L) := fun k =>
        PowerSeries.coeff k (twistClockSeries L s m) / PowerSeries.coeff 0 (twistClockSeries L s m)
      let G := coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)
      let C := leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)
      let G' := coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2)
      let C' := leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2)
      (G = G' ∧ tprod L.M Hb C = tprod L.M Hb C') ∨ (G = tprod L.M Hb C' ∧ tprod L.M Hb C = G')) :
    MatrixPowersOutcome L := by
  classical
  dsimp only at h
  have hx0 : (cellProfile L.V).2.xi 0 = (L.M : ℤ) := span_profile_xi L
  have hx0' : (cellProfile L.V').2.xi 0 = (L.M : ℤ) := span_profile_xi' L
  have hCv : ∀ k, L.M ≤ k → (leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)).coeff k = 0 :=
    fun k hk => leftCoframeOf_coeff_ge L s _ (by rw [hx0]; simpa using hk)
  have hCv' : ∀ k, L.M ≤ k → (leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2)).coeff k = 0 :=
    fun k hk => leftCoframeOf_coeff_ge L s _ (by rw [hx0']; simpa using hk)
  have hc0 : PowerSeries.coeff 0 (twistClockSeries L s m) ≠ 0 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using twistClockSeries_zero_ne (L := L) s m
  have h3 : 3 ≤ L.M := L.span_ge
  have hM0 : 0 < L.M := by omega
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · -- `m ≤ -1`
    set q := (-m).toNat with hq
    have hq1 : 1 ≤ q := by omega
    have hSx : Cong L.M (twistClockSeries L s m) (((-PowerSeries.mk (hMix L s)) ^ q)⁻¹) :=
      cong_iff.mpr fun k hk => by
        have := twistClockSeries_coeff_eq (L := L) s m k hk.le
        unfold negRPow at this
        rw [if_neg (by omega)] at this
        exact this
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hCC := tprod_cancel L.M _ hc0 _ _ hCv hCv' h2
      exact matrixPowersOutcome_of_coframes L s (Or.inl ⟨h1, hCC⟩)
    · have hD := isConnectedSkew_rotate L.connV
      have hspan : span (SkewGluing.rotate L.V) = span L.V' := by
        rw [span_rotate]; exact L.span_eq
      obtain ⟨T, hT⟩ := exists_T_col (nonRows (SkewGluing.rotate L.V))
        (posCols (SkewGluing.rotate L.V))
        (fun m' hm' => by
          have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm').1).1
          omega) q
      have hG' := atlasBridgeCol2 L s q hq1 _ hSx h2.symm T hT
      exact Or.inr (Or.inr (Or.inl (outcome_column hD hspan q hq1 T hT hG')))
  · -- `m = 0`
    have hρ : (fun k => PowerSeries.coeff k (twistClockSeries L s 0) /
        PowerSeries.coeff 0 (twistClockSeries L s 0)) =
        fun k => if k = 0 then (1 : CoordField (LandingCoords L)) else 0 := by
      funext k
      rw [twistClockSeries_zero]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [PowerSeries.coeff_one, hk]
    rw [hρ] at h
    exact matrixPowersOutcome_of_dichotomy_p0 L s _ _ _ _ rfl rfl rfl rfl hCv hCv' h
  · -- `m ≥ 1`
    set p := m.toNat with hp
    have hp1 : 1 ≤ p := by omega
    have hSx : Cong L.M (twistClockSeries L s m) ((-PowerSeries.mk (hMix L s)) ^ p) :=
      cong_iff.mpr fun k hk => by
        have := twistClockSeries_coeff_eq (L := L) s m k hk.le
        unfold negRPow at this
        rw [if_pos hm.le] at this
        exact this
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hCC := tprod_cancel L.M _ hc0 _ _ hCv hCv' h2
      exact matrixPowersOutcome_of_coframes L s (Or.inl ⟨h1, hCC⟩)
    · have hD := isConnectedSkew_rotate L.connV
      have hspan : span (SkewGluing.rotate L.V) = span L.V' := by
        rw [span_rotate]; exact L.span_eq
      obtain ⟨T, hT⟩ := exists_T_row (nonRows (SkewGluing.rotate L.V))
        (posCols (SkewGluing.rotate L.V))
        (fun m' hm' => by
          have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm').1).1
          omega) p
      have hP' := atlasBridgeRow2 L s p hp1 _ hSx h2.symm T hT
      exact Or.inr (Or.inl (outcome_row hD hspan L.connV' p hp1 T hT hP'))

end SkewRibbonRecognition.Comparison
