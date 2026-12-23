-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedAtlasBridgeProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedAtlasBridgeProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedAtlasBridgeProof.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedAtlasImages
import SkewRibbonRecognition.Cofaces.MixedAtlasTranslate
import SkewRibbonRecognition.Cofaces.MixedAtlasBridge

/-!
# The row bridge for `p ≥ 1` in `ph:matrix-powers`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: from `G' = [H̄^p C]_{<M}`
at the landing letters, every nonzero coefficient of the atlas series `T = Q^{p+1} C^{-p}` of
`rotate V` is a nonzero numerator coefficient of `V'`, hence a non-row of `V'`.

* `AtlasBridgeRow2`, `atlasBridgeRow2`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap
  SkewCofactorIndependence SkewRibbonRecognition
  PowerSeries

/-- The row bridge, with the clock series as input. -/
def AtlasBridgeRow2 (L : LandingData) (s : ℕ) : Prop :=
  ∀ (p : ℕ), 1 ≤ p → ∀ Sx : PowerSeries (CoordField (LandingCoords L)),
    Cong L.M Sx ((-PowerSeries.mk (hMix L s)) ^ p) →
    coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2) =
      tprod L.M (fun k => PowerSeries.coeff k Sx / PowerSeries.coeff 0 Sx)
        (leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)) →
    ∀ T : (MvPolynomial (ℕ ⊕ ℕ) ℚ)⟦X⟧,
      atlasC (posCols (SkewGluing.rotate L.V)) ^ p * T =
        atlasQ (nonRows (SkewGluing.rotate L.V)) ^ (p + 1) →
      ∀ n : ℕ, 0 < n → n < span L.V' → PowerSeries.coeff n T ≠ 0 →
        cofaceP (cellProfile L.V').2 (n : ℤ) ≠ 0

/-- The column bridge, with the clock series as input. -/
def AtlasBridgeCol2 (L : LandingData) (s : ℕ) : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ Sx : PowerSeries (CoordField (LandingCoords L)),
    Cong L.M Sx (((-PowerSeries.mk (hMix L s)) ^ m)⁻¹) →
    coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2) =
      tprod L.M (fun k => PowerSeries.coeff k Sx / PowerSeries.coeff 0 Sx)
        (leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)) →
    ∀ T : (MvPolynomial (ℕ ⊕ ℕ) ℚ)⟦X⟧,
      atlasQ (nonRows (SkewGluing.rotate L.V)) ^ m * T =
        atlasC (posCols (SkewGluing.rotate L.V)) ^ (m + 1) →
      ∀ n : ℕ, 0 < n → n < span L.V' → PowerSeries.coeff n T ≠ 0 →
        gfullK hΛ (cellProfile L.V').2 (n : ℤ) ≠ 0

theorem atlasBridgeRow2 (L : LandingData) (s : ℕ) : AtlasBridgeRow2 L s := by
  classical
  intro p hp Sx hSx hdich T hT n hn0 hnS hTn
  have hMV : (span L.V : ℤ) = (cellProfile L.V).2.xi 0 := span_eq_xi_zero L.connV
  have hMV' : (span L.V' : ℤ) = (cellProfile L.V').2.xi 0 := span_eq_xi_zero L.connV'
  have hMM : (L.M : ℤ) = span L.V := rfl
  have hspan : span L.V = span L.V' := L.span_eq.symm ▸ rfl
  have hM0 : 0 < L.M := by have := L.span_ge; omega
  set P := (cellProfile L.V).2 with hPdef
  set P' := (cellProfile L.V').2 with hP'def
  set Pr := P.rotate with hPr
  have hx0r : Pr.xi 0 = P.xi 0 := by
    rw [hPr, Profile.xi_rotate, Fin.rev_zero, P.zeta_last, sub_zero]
  have hMr : (Pr.xi 0).toNat = L.M := by omega
  have hMp : (P'.xi 0).toNat = L.M := by omega
  have hD := SkewRibbonRecognition.Endpoints.betaDiagramOf_connected Pr
  have hspanD : span (betaDiagramOf Pr) = L.M := by
    rw [SkewRibbonRecognition.span_betaDiagramOf Pr, hMr]
  -- the left coframe of `V` is the right coframe of `rotate V`
  have hLC : leftCoframeOf (hMix L s) (betaDiagramOf P) = coframeOf (hMix L s) (betaDiagramOf Pr) := by
    have hT0 : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P)).det :=
      isUnit_iff_ne_zero.mpr (properDet_hMix_ne_zero s
        (SkewRibbonRecognition.Endpoints.betaDiagramOf_connected P))
    have := (leftCoframe_eq_leftCoframeOf (hMix L s) P hT0).symm
    exact this
  -- the index sets
  have hPC : posCols (SkewGluing.rotate L.V) = colSet (betaDiagramOf Pr) := by
    ext m
    rw [mem_posCols_rotate L.connV]
    constructor
    · rintro ⟨h0, h1, i, hi⟩
      rw [colSet_rotate_mem P m h0]
      exact ⟨i, hi⟩
    · intro hm
      have hmpos : 0 < m := by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
        have := SkewCoframeRigidity.Coframe.colPos_pos (betaDiagramOf Pr) j
        omega
      rw [colSet_rotate_mem P m hmpos] at hm
      obtain ⟨i, hi⟩ := hm
      have := P.xi_pos i.succ
      exact ⟨hmpos, by omega, i, hi⟩
  have hNR : nonRows (SkewGluing.rotate L.V) = (Finset.Ioo 0 (span (betaDiagramOf Pr))).filter
      (fun m => m ∉ SkewCoframeRigidity.Coframe.rowSet (betaDiagramOf Pr)) := by
    ext m
    rw [mem_nonRows_rotate L.connV, Finset.mem_filter, Finset.mem_Ioo, hspanD]
    constructor
    · rintro ⟨h0, h1, hnot⟩
      refine ⟨⟨h0, by omega⟩, fun hr => hnot ?_⟩
      exact (mem_rowSet_rotate P m h0).mp hr
    · rintro ⟨⟨h0, h1⟩, hnr⟩
      exact ⟨h0, by omega, fun hj => hnr ((mem_rowSet_rotate P m h0).mpr hj)⟩
  rw [hPC, hNR] at hT
  rw [hLC] at hdich
  obtain ⟨Ψ, hΨinj, hΨ⟩ := atlas_row_landing s Pr P' hMr hMp hM0 p Sx hSx hdich T hT
  have hnum : (numeratorOf (hMix L s) (betaDiagramOf P')).coeff n ≠ 0 := by
    rw [hΨ n (by omega)]
    exact mul_ne_zero (hMix_zero_ne s) ((map_ne_zero_iff Ψ hΨinj).mpr hTn)
  have hD' := SkewRibbonRecognition.Endpoints.betaDiagramOf_connected P'
  have hspanP : span (betaDiagramOf P') = L.M := by
    rw [SkewRibbonRecognition.span_betaDiagramOf P', hMp]
  have hnr := (coeff_numeratorOf_hMix_ne_zero_iff s hD' hn0 (by omega)).mp hnum
  rw [cofaceP_ne_zero_iff P' n (by exact_mod_cast hn0) (by omega)]
  intro i hi
  cases i using Fin.cases with
  | zero => omega
  | succ i =>
    apply hnr
    unfold SkewCoframeRigidity.Coframe.rowSet
    rw [Finset.mem_image]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp only [rowPos, betaDiagramOf]
    rw [Profile.zeta_last, sub_zero]
    omega

theorem atlasBridgeCol2 (L : LandingData) (s : ℕ) : AtlasBridgeCol2 L s := by
  classical
  intro p hp Sx hSx hdich T hT n hn0 hnS hTn
  have hMV : (span L.V : ℤ) = (cellProfile L.V).2.xi 0 := span_eq_xi_zero L.connV
  have hMV' : (span L.V' : ℤ) = (cellProfile L.V').2.xi 0 := span_eq_xi_zero L.connV'
  have hMM : (L.M : ℤ) = span L.V := rfl
  have hspan : span L.V = span L.V' := L.span_eq.symm ▸ rfl
  have hM0 : 0 < L.M := by have := L.span_ge; omega
  set P := (cellProfile L.V).2 with hPdef
  set P' := (cellProfile L.V').2 with hP'def
  set Pr := P.rotate with hPr
  have hx0r : Pr.xi 0 = P.xi 0 := by
    rw [hPr, Profile.xi_rotate, Fin.rev_zero, P.zeta_last, sub_zero]
  have hMr : (Pr.xi 0).toNat = L.M := by omega
  have hMp : (P'.xi 0).toNat = L.M := by omega
  have hD := SkewRibbonRecognition.Endpoints.betaDiagramOf_connected Pr
  have hspanD : span (betaDiagramOf Pr) = L.M := by
    rw [SkewRibbonRecognition.span_betaDiagramOf Pr, hMr]
  -- the left coframe of `V` is the right coframe of `rotate V`
  have hLC : leftCoframeOf (hMix L s) (betaDiagramOf P) = coframeOf (hMix L s) (betaDiagramOf Pr) := by
    have hT0 : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P)).det :=
      isUnit_iff_ne_zero.mpr (properDet_hMix_ne_zero s
        (SkewRibbonRecognition.Endpoints.betaDiagramOf_connected P))
    have := (leftCoframe_eq_leftCoframeOf (hMix L s) P hT0).symm
    exact this
  -- the index sets
  have hPC : posCols (SkewGluing.rotate L.V) = colSet (betaDiagramOf Pr) := by
    ext m
    rw [mem_posCols_rotate L.connV]
    constructor
    · rintro ⟨h0, h1, i, hi⟩
      rw [colSet_rotate_mem P m h0]
      exact ⟨i, hi⟩
    · intro hm
      have hmpos : 0 < m := by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
        have := SkewCoframeRigidity.Coframe.colPos_pos (betaDiagramOf Pr) j
        omega
      rw [colSet_rotate_mem P m hmpos] at hm
      obtain ⟨i, hi⟩ := hm
      have := P.xi_pos i.succ
      exact ⟨hmpos, by omega, i, hi⟩
  have hNR : nonRows (SkewGluing.rotate L.V) = (Finset.Ioo 0 (span (betaDiagramOf Pr))).filter
      (fun m => m ∉ SkewCoframeRigidity.Coframe.rowSet (betaDiagramOf Pr)) := by
    ext m
    rw [mem_nonRows_rotate L.connV, Finset.mem_filter, Finset.mem_Ioo, hspanD]
    constructor
    · rintro ⟨h0, h1, hnot⟩
      refine ⟨⟨h0, by omega⟩, fun hr => hnot ?_⟩
      exact (mem_rowSet_rotate P m h0).mp hr
    · rintro ⟨⟨h0, h1⟩, hnr⟩
      exact ⟨h0, by omega, fun hj => hnr ((mem_rowSet_rotate P m h0).mpr hj)⟩
  rw [hPC, hNR] at hT
  rw [hLC] at hdich
  obtain ⟨Ψ, hΨinj, hΨ⟩ := atlas_col_landing s Pr P' hMr hMp hM0 p Sx hSx hdich T hT
  have hcoef : (coframeOf (hMix L s) (betaDiagramOf P')).coeff n ≠ 0 := by
    rw [hΨ n (by omega)]
    exact (map_ne_zero_iff Ψ hΨinj).mpr hTn
  have hD' := SkewRibbonRecognition.Endpoints.betaDiagramOf_connected P'
  have hcs := (coeff_coframeOf_hMix_ne_zero_iff s hD' hn0).mp hcoef
  rw [colSet_mem P' n hn0] at hcs
  exact (gfullK_ne_zero_iff P' (n : ℤ) (by exact_mod_cast hn0)).mpr (by
    obtain ⟨j, hj⟩ := hcs
    exact ⟨j, by exact_mod_cast hj⟩)


end SkewRibbonRecognition.Comparison
