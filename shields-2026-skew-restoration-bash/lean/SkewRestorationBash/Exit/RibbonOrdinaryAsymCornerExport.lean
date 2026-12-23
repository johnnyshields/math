/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowResidueReflected
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowC2
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHeadCount

/-!
# The corner of a head with a nonzero residue

A window head with a nonzero cleared residue at the selected pole has its extreme entry equal to
`-(noTailTopEval w (X - C α))⁻¹`, in both readings.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- The corner of a head with a nonzero cleared residue, forward. -/
theorem corner_value_export {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (R : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width))
    (hR : R ≠ 0)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q R) :
    oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹ := by
  obtain ⟨m, U, Qw, Rs, q, hQw, hRs, hq0, hcl', hLr, s, r, c, V0, top, bot, σ, hcard, hAV, hVA,
    hcbot, hrtop, hVc, hσt, hσb, hUc, hUr, hUc', hbandQ, hflags⟩ :=
    liveWindowClearedMatrixOneTailOfResidueReflected hω hp hD hI hH hWhole hNH hN α hj hjM hcap
      hlive Q hQ R hR hcl
  have hQQ : Qw = Q := Matrix.map_injective positiveRawEmbedding.injective (hQw.trans hQ.symm)
  subst hQQ
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  obtain ⟨cH, -⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hwp cf cfr
  have hp0 : 0 < ω.period.toNat := by omega
  have hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right ω.period.toNat (show j + 1 ≤ span D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hb : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j =
      (oneTailOriginalRead H hH hNH false).Q.submatrix (strideWindow hjb)
        (strideWindow hjb) := dite_eq_left hjb
  have h1 := congrFun (congrFun hbandQ 0) (Fin.last ω.width)
  rw [normalized_live_corner _ _ (liveCapPolynomialGauge_const' _)] at h1
  have h2 := embed_apply_flags r c V0 bot top
  rw [hcbot, hrtop] at h2
  have h3 := congrFun (congrFun hQ 0) (Fin.last ω.width)
  rw [hb] at h3
  simp only [Matrix.map_apply, Matrix.submatrix_apply] at h3 h1
  rw [hb]
  simp only [Matrix.submatrix_apply]
  rw [← h3, h1, h2, hVc]

/-- The corner of a head with a nonzero cleared residue, turned. -/
theorem corner_value_export_turned {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j)
    (R : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width))
    (hR : R ≠ 0)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q R) :
    oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹ := by
  obtain ⟨m, U, Qw, Rs, q, hQw, hRs, hq0, hcl', hLr, s, r, c, V0, top, bot, σ, hcard, hAV, hVA,
    hcbot, hrtop, hVc, hσt, hσb, hUc, hUr, hUc', hbandQ, hflags⟩ :=
    liveWindowClearedMatrixOneTailOfResidueReflectedTurned hω hp hD hI hH hWhole hNH hN α hj hjM hcap
      hlive Q hQ R hR hcl
  have hQQ : Qw = Q := Matrix.map_injective positiveRawEmbedding.injective (hQw.trans hQ.symm)
  subst hQQ
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  obtain ⟨-, cH⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hwp cf cfr
  have hp0 : 0 < ω.period.toNat := by omega
  have hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right ω.period.toNat (show j + 1 ≤ span D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hb : oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j =
      (oneTailOriginalRead H hH hNH true).Q.submatrix (strideWindow hjb)
        (strideWindow hjb) := dite_eq_left hjb
  have h1 := congrFun (congrFun hbandQ 0) (Fin.last ω.width)
  rw [normalized_live_corner _ _ (liveCapPolynomialGauge_const' _)] at h1
  have h2 := embed_apply_flags r c V0 bot top
  rw [hcbot, hrtop] at h2
  have h3 := congrFun (congrFun hQ 0) (Fin.last ω.width)
  rw [hb] at h3
  simp only [Matrix.map_apply, Matrix.submatrix_apply] at h3 h1
  rw [hb]
  simp only [Matrix.submatrix_apply]
  rw [← h3, h1, h2, hVc]

open Classical in
/-- At a pin, every occupied corner of the mate has the exact value, from the residue count. -/
theorem corner_value_pin {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcapF : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hcapT : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (Qf Qt : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQf : Qf.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hQt : Qt.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j)
    (Vf Vt : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width))
    (hclf : HasClearedLiveMatrix (markedCapRawEval ω.width) α Qf Vf)
    (hclt : HasClearedLiveMatrix (markedCapRawEval ω.width) α Qt Vt)
    (hcf : Vf ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (hct : Vt ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (hcard : (Finset.univ.filter fun σ : Bool =>
        oneTailBand (oneTailOriginalRead H hH hNH σ) ω.period.toNat ω.width j 0
          (Fin.last ω.width) ≠ 0).card ≤
      (Finset.univ.filter fun σ : Bool => (if σ then Vt else Vf) ≠ 0).card) :
    (oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
        (Fin.last ω.width) ≠ 0 →
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
        (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹) ∧
    (oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
        (Fin.last ω.width) ≠ 0 →
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
        (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹) := by
  have hsub : ∀ σ : Bool, (if σ then Vt else Vf) ≠ 0 →
      oneTailBand (oneTailOriginalRead H hH hNH σ) ω.period.toNat ω.width j 0
        (Fin.last ω.width) ≠ 0 := by
    intro σ
    cases σ
    · exact hcf
    · exact hct
  have hres := corner_ne_zero_iff_residue_ne_zero (fun σ : Bool =>
      oneTailBand (oneTailOriginalRead H hH hNH σ) ω.period.toNat ω.width j 0 (Fin.last ω.width))
    (fun σ : Bool => if σ then Vt else Vf) hsub (by convert hcard using 3)
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · have hV : Vf ≠ 0 := by simpa using hres false hl
    exact corner_value_export hω hp hD hI hH hWhole hNH hN α hj hjM hcapF hl Qf hQf Vf hV hclf
  · have hV : Vt ≠ 0 := by simpa using hres true hl
    exact corner_value_export_turned hω hp hD hI hH hWhole hNH hN α hj hjM hcapT hl Qt hQt Vt hV
      hclt

end SkewRestorationBash
