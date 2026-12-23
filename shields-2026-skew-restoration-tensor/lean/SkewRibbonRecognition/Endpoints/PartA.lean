-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/PartA.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/PartA.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/PartA.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.AreaBounds
import SkewRibbonRecognition.Endpoints.SpliceEquality
import SkewRibbonRecognition.Endpoints.CapsOfLanding
import SkewRibbonRecognition.Endpoints.CapLeftCoframe
import SkewRibbonRecognition.Endpoints.EndWindows

/-!
# Part A of the endpoint splice

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

Under the hypotheses of the lemma, and given the whole scalar identity of the proof read in the
fraction field of `Λ`, with the coframes of the caps written as truncations of the coframes of `W`,
the first part holds: the caps and the splices are connected, `s_S = s_T`, `κ_B = κ_D`, and both
splices have area below `|E|`, which is below the horizon `n`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewRibbonRecognition.Comparison Polynomial

theorem coframe_congr {L' : Type*} [Field L'] (h : ℕ → L') {X Y : Diagram} (hXY : X = Y) :
    coframeOf h (betaDiagramOf (cellProfile X).2) = coframeOf h (betaDiagramOf (cellProfile Y).2) := by
  subst hXY; rfl

theorem leftCoframe_congr {L' : Type*} [Field L'] (h : ℕ → L') {X Y : Diagram} (hXY : X = Y) :
    leftCoframeOf h (betaDiagramOf (cellProfile X).2) =
      leftCoframeOf h (betaDiagramOf (cellProfile Y).2) := by
  subst hXY; rfl

variable (L : LandingData) (hy : EndpointHyp L)

include hy

/-- **Part A of `ph:endpoint-splice`**, from the whole scalar identity. -/
theorem endpointSplice_partA (n : ℕ) (hn : L.E.card < n)
    (hscalar : PowerSeries.coeff ((span L.μ.E : ℤ) + L.δ).toNat (seriesOf fracLetters *
      ((coframeOf fracLetters (betaDiagramOf (cellProfile L.μ.E).2) *
          truncPoly (leftCoframeOf fracLetters (betaDiagramOf (cellProfile L.μ.W).2)) L.δ.toNat -
        leftCoframeOf fracLetters (betaDiagramOf (cellProfile L.μ.E).2) *
          truncPoly (coframeOf fracLetters (betaDiagramOf (cellProfile L.μ.W).2)) L.δ.toNat :
        (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) = 0) :
    EndpointSplicePartA L n := by
  obtain ⟨O, -⟩ := hy.upper
  have hWne := endpoint_nonempty L hy
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hWne⟩
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hEc : IsConnectedSkew L.μ.E := hl.isConnectedSkew_E
  have hwv : (L.w : ℤ) < L.μ.width := by exact_mod_cast hy.w_lt
  have hspan : (span L.μ.W : ℤ) = L.μ.width := rfl
  have hp : Pinches L (L.μ.width : ℤ) 0 :=
    pinches_of_original L hWne hy.contacts (by
      have : L.μ.widthZ = (L.μ.width : ℤ) := rfl
      omega) O
  obtain ⟨hBc, hBs⟩ := capB_connected L hWc hwv hspan hp
  obtain ⟨hDc, hDs⟩ := capD_connected L hWc hwv hspan hp
  have rJ : (betaDiagramOf (cellProfile L.μ.E).2).row 0 = (span L.μ.E : ℤ) := xi_zero_cellProfile hEc
  have rB : (betaDiagramOf (cellProfile (capB L)).2).row 0 = L.δ := by
    have := xi_zero_cellProfile hBc; rw [hBs] at this; exact this
  have rD : (betaDiagramOf (cellProfile (capD L)).2).row 0 = L.δ := by
    have := xi_zero_cellProfile hDc; rw [hDs] at this; exact this
  have cJ := betaDiagramOf_connected (cellProfile L.μ.E).2
  have cB := betaDiagramOf_connected (cellProfile (capB L)).2
  have cD := betaDiagramOf_connected (cellProfile (capD L)).2
  have cW := betaDiagramOf_connected (cellProfile L.μ.W).2
  -- the coframes of the caps are truncations of those of `W`
  have hWd0 : (betaDiagramOf (cellProfile L.μ.W).2).row 0 = L.μ.width := by
    have := xi_zero_cellProfile hWc; rw [hspan] at this; exact this
  by_cases h0 : L.w = 0
  · have hδ0 : L.δ = L.μ.width := by unfold LandingData.δ; rw [h0]; simp
    have hcB : capB L = L.μ.W := by simp [capB, h0]
    have hcD : capD L = L.μ.W := by simp [capD, h0]
    have eB : coframeOf fracLetters (betaDiagramOf (cellProfile (capB L)).2) =
        truncPoly (coframeOf fracLetters (betaDiagramOf (cellProfile L.μ.W).2)) L.δ.toNat := by
      rw [coframe_congr fracLetters hcB]
      ext k
      rw [coeff_truncPoly]
      split_ifs with hk
      · rfl
      · exact (coframeOf_coeff_ge fracLetters _ (betaDiagramOf_isNorm _) k (by
          rw [hWd0, hδ0] at *; omega)).symm ▸ rfl
    have eD : leftCoframeOf fracLetters (betaDiagramOf (cellProfile (capD L)).2) =
        truncPoly (leftCoframeOf fracLetters (betaDiagramOf (cellProfile L.μ.W).2)) L.δ.toNat := by
      rw [leftCoframe_congr fracLetters hcD]
      ext k
      rw [coeff_truncPoly]
      split_ifs with hk
      · rfl
      · exact (leftCoframeOf_coeff_ge fracLetters _ (betaDiagramOf_isNorm _) k (by
          rw [hWd0, hδ0] at *; omega)).symm ▸ rfl
    have hrow : (betaDiagramOf (cellProfile (capB L)).2).row 0 =
        (betaDiagramOf (cellProfile (capD L)).2).row 0 := by rw [rB, rD]
    have key := splice_schur_corner_eq (betaDiagramOf (cellProfile L.μ.E).2)
      (betaDiagramOf (cellProfile (capD L)).2) (betaDiagramOf (cellProfile (capB L)).2)
      (betaDiagramOf_isNorm _) (betaDiagramOf_isNorm _) (betaDiagramOf_isNorm _) cJ cD cB hrow (by
        rw [eB, eD, rJ, rD]; exact hscalar)
    obtain ⟨hsE, hcE⟩ := key
    obtain ⟨a1, a2⟩ := endpoint_area_lt L hy
    exact ⟨hBc, hDc, hBs, hDs, spliceS_connected L, spliceT_connected L, hsE, hcE, a1, a2, hn⟩
  · have hw0 : 0 < L.w := Nat.pos_of_ne_zero h0
    have eB : coframeOf fracLetters (betaDiagramOf (cellProfile (capB L)).2) =
        truncPoly (coframeOf fracLetters (betaDiagramOf (cellProfile L.μ.W).2)) L.δ.toNat := by
      ext k
      rw [coeff_truncPoly]
      exact capB_coframe_coeff L hWc hspan hw0 hwv hp fracLetters
        (properDet_frac_isUnit cW) (properDet_frac_isUnit cB) k
    have eD : leftCoframeOf fracLetters (betaDiagramOf (cellProfile (capD L)).2) =
        truncPoly (leftCoframeOf fracLetters (betaDiagramOf (cellProfile L.μ.W).2)) L.δ.toNat := by
      ext k
      rw [coeff_truncPoly]
      exact capD_coframe_coeff L hWc hspan hw0 hwv hp fracLetters
        (properDet_frac_isUnit cW) (properDet_frac_isUnit cD) k
    have hrow : (betaDiagramOf (cellProfile (capB L)).2).row 0 =
        (betaDiagramOf (cellProfile (capD L)).2).row 0 := by rw [rB, rD]
    have key := splice_schur_corner_eq (betaDiagramOf (cellProfile L.μ.E).2)
      (betaDiagramOf (cellProfile (capD L)).2) (betaDiagramOf (cellProfile (capB L)).2)
      (betaDiagramOf_isNorm _) (betaDiagramOf_isNorm _) (betaDiagramOf_isNorm _) cJ cD cB hrow (by
        rw [eB, eD, rJ, rD]; exact hscalar)
    obtain ⟨hsE, hcE⟩ := key
    obtain ⟨a1, a2⟩ := endpoint_area_lt L hy
    exact ⟨hBc, hDc, hBs, hDs, spliceS_connected L, spliceT_connected L, hsE, hcE, a1, a2, hn⟩

omit hy in
/-- **`ph:endpoint-splice`**, from the whole scalar identity. -/
theorem endpointSplice_statement (n : ℕ) (hn : L.E.card < n)
    (hscalar : PowerSeries.coeff ((span L.μ.E : ℤ) + L.δ).toNat (seriesOf fracLetters *
      ((coframeOf fracLetters (betaDiagramOf (cellProfile L.μ.E).2) *
          truncPoly (leftCoframeOf fracLetters (betaDiagramOf (cellProfile L.μ.W).2)) L.δ.toNat -
        leftCoframeOf fracLetters (betaDiagramOf (cellProfile L.μ.E).2) *
          truncPoly (coframeOf fracLetters (betaDiagramOf (cellProfile L.μ.W).2)) L.δ.toNat :
        (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) = 0) :
    EndpointSpliceStatement L n :=
  fun hy => ⟨endpointSplice_partA L hy n hn hscalar, endpointSplice_partB L hy⟩

end SkewRibbonRecognition.Endpoints
