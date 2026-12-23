-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplLocalPackage.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplLocalPackage.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplLocalPackage.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplOrderOneBridge

/-!
# The localization package at the fine point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: a ring `R` with
injective `f : R → CoordField` and `φ : R → Frac Λ` carrying the chart letters below the span to
the letters of `Λ`, the polynomial ring to the fine point, and the determinant of the rotated
proper corner to nonzero elements on both sides (`exists_local_package`).  Every coframe
coordinate over the chart letters is then `f` of an adjugate expression over a fixed denominator
(`cofaceGK_eq_adj`), which is what moves an identity of first responses to the fine point.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
  (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

set_option maxHeartbeats 800000 in
/-- **The localization package at the fine point.** -/
theorem exists_local_package :
    ∃ (Gp : ℤ → FractionRing Lambda) (R : Type) (_ : CommRing R)
      (f : R →+* CoordField (LandingCoords L)) (φ : R →+* FractionRing Lambda)
      (ι : MvPolynomial (LandingCoords L) ℚ →+* R) (hR : ℤ → R),
      (∀ y, Gp y = gfullK hΛ (cellProfile L.μ.E).2 y / gfullK hΛ (cellProfile L.μ.E).2 0) ∧
      Function.Injective f ∧
      f.comp ι = algebraMap (MvPolynomial (LandingCoords L) ℚ) (CoordField (LandingCoords L)) ∧
      φ.comp ι = (MvPolynomial.aeval (finePoint L hΛ Gp)).toRingHom ∧
      (∀ m : ℤ, m < (cellProfile L.μ.E).2.xi 0 →
        f (hR m) = landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat m) ∧
      (∀ m : ℤ, m < (cellProfile L.μ.E).2.xi 0 → φ (hR m) = hΛK m) ∧
      f (jtR hR (properRows (cellProfile L.μ.E).2.rotate)
        (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 ∧
      φ (jtR hR (properRows (cellProfile L.μ.E).2.rotate)
        (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨Gp, hGp, hGt, hG0, hagree⟩ := fine_point_ordinary_Gp (L := L)
    (s := (L.μ.width : ℤ)) (t := 0) hc hW hph
  set P := (cellProfile L.μ.E).2 with hP
  set c := finePoint L hΛ Gp with hcdef
  set ev : MvPolynomial (LandingCoords L) ℚ →+* FractionRing Lambda :=
    (MvPolynomial.aeval c).toRingHom with hev
  have hevX : ∀ i, ev (MvPolynomial.X i) = c i := fun i => MvPolynomial.aeval_X c i
  have hcfun : (fun i => ev (MvPolynomial.X i)) = c := funext hevX
  have hwP : chartWavesP L c = 0 := by simp [chartWavesP, hcdef, finePoint]
  have hwG : chartWavesG L c = 0 := by simp [chartWavesG, hcdef, finePoint]
  have hGc : (chartG L (fun i => ev (MvPolynomial.X i)) (L.μ.width : ℤ).toNat
      (0 : ℤ).toNat).coeff 0 ≠ 0 := by
    rw [hcfun, chartG_eq_base_add, hwG, add_zero]; exact hG0
  obtain ⟨R, _, f, φ, ι, hR, hf, hfι, hφι, hfR, hφR, hunit, -⟩ :=
    chart_localization_waves (L := L) (L.μ.width : ℤ).toNat (0 : ℤ).toNat ev hGc
  have hspan : span L.μ.E = P.xi 0 := span_eq_xi_zero hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hN : P.xi 0 = (L.μ.period : ℤ) + L.μ.width := by rw [← hspan]; exact hsp
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  set Q := P.rotate with hQ
  have hQ0 : Q.xi 0 = P.xi 0 := by rw [hQ, Profile.xi_rotate]; simp [Profile.zeta_last]
  have hfletter : ∀ m : ℤ, m < P.xi 0 → f (hR m) = landingBaseAlphabet L (L.μ.width : ℤ).toNat
      (0 : ℤ).toNat m := fun m hm => by
    rw [hfR m]
    exact landingAlphabet_eq_base_low L _ _ m (by rw [hrz]; omega)
  have hφletter : ∀ m : ℤ, m < P.xi 0 → φ (hR m) = hΛK m := fun m hm => by
    rw [hφR m, hcfun]
    by_cases h0 : m < 0
    · simp only [pointAlphabetW, if_pos h0]; exact (hΛK_neg h0).symm
    · have : pointAlphabetW L c (L.μ.width : ℤ).toNat (0 : ℤ).toNat m
          = pointAlphabet c (L.μ.width : ℤ).toNat (0 : ℤ).toNat m := by
        unfold pointAlphabetW pointAlphabet
        rw [chartP_eq_base_add, hwP, add_zero, chartG_eq_base_add, hwG, add_zero]
      rw [this]
      exact hagree m (by omega) (by rw [hspan]; exact hm)
  set D := (jtR hR (properRows Q) (properCols Q)).det with hD
  have hDφ : φ D ≠ 0 := by
    have e : (jtR hR (properRows Q) (properCols Q)).map φ = jtK hΛK (properRows Q) (properCols Q) := by
      ext a b
      simp only [Matrix.map_apply, jtR, jtK, Matrix.of_apply]
      refine hφletter _ ?_
      have h1 : properRows Q a < Q.xi 0 := Q.xi_strictAnti (Fin.succ_pos a)
      have h2 : 0 ≤ properCols Q b := by
        simp only [properCols]
        have := Q.zeta_strictAnti.antitone (Fin.le_last b.castSucc)
        rw [Profile.zeta_last] at this; exact this
      omega
    rw [hD, ← det_map_eq, e]
    exact hΛK_detK (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => Q.zeta_le_xi_succ i)
  have hDf : f D ≠ 0 := (hunit D hDφ).map f |>.ne_zero
  exact ⟨Gp, R, inferInstance, f, φ, ι, hR, hGp, hf, hfι, hφι, hfletter, hφletter, hDf, hDφ⟩

end SkewRibbonRecognition
