-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/ProfileGlue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/ProfileGlue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/ProfileGlue.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.FlatCorner
import SkewRibbonPeriod.Aligned.Lift.Blocks
import SkewRibbonPeriod.Aligned.Conormal.ChainFlat
import SkewRibbonPeriod.Aligned.Conormal.NumeratorProfile
import SkewRibbonPeriod.Aligned.CornerBridge
import SkewRibbonPeriod.Empty.CornerKappa

/-!
# The proper corner of the whole parent is spectator-flat

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`, the flatness of
"its complete proper product" in the `y_j` over the low fraction field).

The proper determinant of a connected profile is the complete proper corner `s_{F^-}`
(`properWin_eq_interior`).  For a legal mark `η` and a connected outer `C` of span `K ≥ 1`, the corner
of `C ∘_η U` is spectator-flat above the period (`Dlt_interior_compose`): the top-pivot derivative of
`Φ_η(s_C)` is flat, and is the low normalizer times the derivative of `s_{C ∘_η U}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

/-- **The proper determinant is the proper corner.** -/
theorem properWin_eq_interior {F : Diagram} (hF : IsConnectedSkew F) :
    properWin (cellProfile F).2 0 (cellProfile F).1 =
      CornerGluing.cellSchur (CornerGluing.diagramInterior F)
        (CornerGluing.IsSkew.interior hF.1) := by
  obtain ⟨v, hv⟩ := hF.exists_translate_cells
  set Pc := toCornerProfile (cellProfile F).2 with hPc
  have h1 := CornerGluing.pderiv_cellSchur_eq_interiorSchur hF Pc v hv
  have h2 := CornerGluing.cellSchur_eq_profile hF Pc v hv
  rw [h2, Pc.pderiv_schur_eq_interiorSchur] at h1
  have h3 := mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h1
  rw [← h3, ← CornerGluing.Profile.minorDet_eq_interiorSchur]
  unfold properWin Chain.win CornerGluing.betaDet
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  have := jtFun_succ (cellProfile F).2 i j
  rw [Matrix.of_apply, Matrix.of_apply, add_comm 1 (i : ℕ), zero_add, this]
  simp only [jtMatrix, Matrix.of_apply, Function.comp_apply]
  rfl

/-- The proper corner of a fine composite is a sign times the top-pivot derivative of its
function. -/
theorem interior_compose_eq_pderiv {η : MarkedInner} (hη : η.IsLegal) {C : Diagram}
    (hC : IsConnectedSkew C) :
    CornerGluing.cellSchur (CornerGluing.diagramInterior (η.compose C))
        (CornerGluing.IsSkew.interior (hη.isConnectedSkew_compose hC).1) =
      (-1 : Lambda) ^ (numRows (η.compose C) - 1) *
        pderiv ((pivotSystemOfMark hη).x (span C)) (cellSchur (η.compose C)) := by
  set P := pivotSystemOfMark hη with hP
  have hCne : 1 ≤ span C := by have := SkewGluing.span_pos hC; omega
  have hGc := hη.isConnectedSkew_compose hC
  set K := span C with hK
  have hspan : span (η.compose C) = ((P.x K : ℕ+) : ℕ) := by
    rw [hP, pivotSystemOfMark_x hη hCne]
    have := MarkedInner.span_compose hC hη
    have hq := hη.period_pos
    have : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hq.le
    zify; nlinarith
  have hkap := kappa_eq_interior hGc (P.x K) hspan.symm
  have hQN : pderiv (P.x K) (QN (η.compose C)) =
      (-1 : Lambda) ^ (numRows (η.compose C) - 1) * pderiv (P.x K) (cellSchur (η.compose C)) := by
    unfold QN
    have hc : ((-1 : Lambda) ^ (numRows (η.compose C) - 1)) =
        MvPolynomial.C ((-1 : ℚ) ^ (numRows (η.compose C) - 1)) := by simp
    rw [hc, derivation_C_mul' (pderiv (P.x K))]
  rw [← hkap, hQN]

/-- **The top-pivot derivative of a fine composite is spectator-flat.** -/
theorem Dlt_pderiv_compose {η : MarkedInner} (hη : η.IsLegal) {C : Diagram}
    (hC : IsConnectedSkew C) {s : ℕ+} (hsq : η.period.toNat ≤ (s : ℕ))
    (hs : ∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i) {J : ℕ} (hJ : span C + 1 ≤ J) :
    (pivotSystemOfMark hη).Dlt s J
      (pderiv ((pivotSystemOfMark hη).x (span C)) (cellSchur (η.compose C))) = 0 := by
  set P := pivotSystemOfMark hη with hP
  have hCne : 1 ≤ span C := by have := SkewGluing.span_pos hC; omega
  set K := span C with hK
  have hF := compositionMap_mem_flatAlg hη (cellSchur_mem_smallGens hC.1)
  have hF' := PivotSystem.pderiv_pivot_mem_flatAlg (P := P) hCne hF
  have hNlow : pderiv (P.x K) (fullNormalizer η C) = 0 := by
    apply pderiv_eq_zero_of_mem_below (fullNormalizer_mem_supported hη C)
    exact P.q_le K hCne
  have hder : pderiv (P.x K) (compositionMap η (cellSchur C)) =
      fullNormalizer η C * pderiv (P.x K) (cellSchur (η.compose C)) := by
    rw [compositionMap_cellSchur hη hC, Derivation.leibniz, hNlow, smul_zero, add_zero,
      smul_eq_mul]
  have h0 := PivotSystem.Dlt_flat (P := P) hsq hs J (P.flatAlg_mono hJ hF')
  rw [hder] at h0
  exact PivotSystem.Dlt_eq_zero_of_low_mul (P := P) hsq (fullNormalizer_ne_zero hη C)
    (fun k hk => (mem_supported.mp (fullNormalizer_mem_supported hη C)) (Finset.mem_coe.mpr hk)) h0

/-- **The corner of a fine composite is spectator-flat.** -/
theorem Dlt_interior_compose {η : MarkedInner} (hη : η.IsLegal) {C : Diagram}
    (hC : IsConnectedSkew C) {s : ℕ+} (hsq : η.period.toNat ≤ (s : ℕ))
    (hs : ∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i) {J : ℕ} (hJ : span C + 1 ≤ J) :
    (pivotSystemOfMark hη).Dlt s J (CornerGluing.cellSchur
      (CornerGluing.diagramInterior (η.compose C))
      (CornerGluing.IsSkew.interior (hη.isConnectedSkew_compose hC).1)) = 0 := by
  rw [interior_compose_eq_pderiv hη hC]
  have := PivotSystem.Dlt_intCast_mul (P := pivotSystemOfMark hη) s J
    ((-1 : ℤ) ^ (numRows (η.compose C) - 1)) (Dlt_pderiv_compose hη hC hsq hs hJ)
  simpa using this

end SkewRibbonPeriod
