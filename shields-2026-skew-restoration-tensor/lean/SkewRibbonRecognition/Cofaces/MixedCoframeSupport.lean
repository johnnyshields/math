-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedCoframeSupport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedCoframeSupport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedCoframeSupport.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedLetterEval
import SkewRibbonRecognition.Endpoints.LeftCoframeBridge
import SkewCoframeRigidity.Coframe.Atlas
import SkewCoframeRigidity.Unshifted.Exclusion.Shift

/-!
# The support of the coframes at the mixed landing letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` ("the coefficients of
`G` and `C` are nonzero exactly at the flags"): the mixed letters `hMix L s k` are
algebraically independent coordinates (`landingEvMix_injective`), so the evaluation of the
generic coherent field at them is a field homomorphism `ψ̂`, injective, and the coframe at the
landing letters is the image of the generic coframe.  Its coefficient is nonzero exactly at the
columns.

* `cohEv`, `cohEvField`, `coframeOf_hMix_eq_map`, `coeff_coframeOf_hMix_ne_zero_iff`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap

variable {L : LandingData}

/-- The index of the coherent letter `k` in the coordinate ring of the landing letters. -/
def cohIdx : ℕ → Option ℕ+ := fun k => if h : k = 0 then none else some ⟨k, Nat.pos_of_ne_zero h⟩

theorem cohIdx_injective : Function.Injective cohIdx := by
  intro a b h
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · omega
  · simp [cohIdx, ha, hb] at h
  · simp [cohIdx, ha, hb] at h
  · simp only [cohIdx, dif_neg ha, dif_neg hb] at h
    exact congrArg PNat.val (Option.some.inj h)

/-- The evaluation of the coherent ring at the mixed landing letters. -/
noncomputable def cohEv (L : LandingData) (s : ℕ) :
    CohRing →+* CoordField (LandingCoords L) :=
  (landingEvMix L s).comp (MvPolynomial.rename cohIdx).toRingHom

theorem cohEv_injective (s : ℕ) : Function.Injective (cohEv L s) :=
  (landingEvMix_injective L s).comp (MvPolynomial.rename_injective _ cohIdx_injective)

theorem cohEv_X (s k : ℕ) : cohEv L s (MvPolynomial.X k) = hMix L s k := by
  unfold cohEv hMix
  by_cases hk : k = 0
  · subst hk
    simp [cohIdx, landingEvMix, rhoNeg, landingEvMixCoord]
    rfl
  · simp [cohIdx, hk, landingEvMix, rhoNeg, landingEvMixCoord, landingR]
    rfl

/-- The evaluation extended to the generic coherent field. -/
noncomputable def cohEvField (L : LandingData) (s : ℕ) : CohField →+* CoordField (LandingCoords L) :=
  IsFractionRing.lift (cohEv_injective (L := L) s)

theorem cohEvField_letters (s k : ℕ) : cohEvField L s (cohLetters k) = hMix L s k := by
  unfold cohEvField cohLetters
  rw [IsFractionRing.lift_algebraMap, cohEv_X]

theorem coframeOf_hMix_eq_map (s : ℕ) {n : ℕ} (D : BetaDiagram (n + 1)) :
    coframeOf (hMix L s) D = (coframeOf cohLetters D).map (cohEvField L s) := by
  have h : hMix L s = fun k => cohEvField L s (cohLetters k) := funext fun k =>
    (cohEvField_letters s k).symm
  rw [h]
  exact SkewCoframeRigidity.Unshifted.coframeOf_map (cohEvField L s) cohLetters D

/-- **The coefficient of the right coframe at the landing letters is nonzero exactly at a
column.** -/
theorem coeff_coframeOf_hMix_ne_zero_iff (s : ℕ) {n : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) {k : ℕ} (hk : 0 < k) :
    (coframeOf (hMix L s) D).coeff k ≠ 0 ↔ k ∈ colSet D := by
  rw [coframeOf_hMix_eq_map, Polynomial.coeff_map]
  rw [← coframe_coeff_ne_zero_iff hD hk]
  unfold coframe
  exact (map_ne_zero_iff _ (cohEvField L s).injective)

theorem properDet_hMix_ne_zero (s : ℕ) {n : ℕ} {D : BetaDiagram (n + 1)} (hD : D.Connected) :
    (properMatrixOf (hMix L s) D).det ≠ 0 := by
  have h : hMix L s = fun k => cohEvField L s (cohLetters k) := funext fun k =>
    (cohEvField_letters s k).symm
  rw [h, SkewCoframeRigidity.Unshifted.properMatrixOf_map (cohEvField L s) cohLetters D,
    show (properMatrixOf cohLetters D).map (cohEvField L s) =
      (cohEvField L s).mapMatrix (properMatrixOf cohLetters D) from rfl, ← RingHom.map_det]
  exact (map_ne_zero_iff _ (cohEvField L s).injective).2 (properDet_cohLetters_ne_zero hD)

/-- **The same for the left coframe**, whose columns are those of the half-turn. -/
theorem coeff_leftCoframeOf_hMix_ne_zero_iff (s : ℕ) {n : ℕ} (P : Profile n)
    (hD : (betaDiagramOf P).Connected) (hDr : (betaDiagramOf P.rotate).Connected) {k : ℕ}
    (hk : 0 < k) :
    (leftCoframeOf (hMix L s) (betaDiagramOf P)).coeff k ≠ 0 ↔
      k ∈ colSet (betaDiagramOf P.rotate) := by
  have hT : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P)).det :=
    isUnit_iff_ne_zero.mpr (properDet_hMix_ne_zero s hD)
  have h := (leftCoframe_eq_leftCoframeOf (hMix L s) P hT).symm
  unfold Comparison.leftCoframe at h
  rw [h]
  exact coeff_coframeOf_hMix_ne_zero_iff s hDr hk

/-- The numerator at the landing letters is the image of the generic numerator. -/
theorem numeratorOf_hMix_coeff (s : ℕ) {n : ℕ} (D : BetaDiagram (n + 1)) (i : ℕ) :
    (numeratorOf (hMix L s) D).coeff i = cohEvField L s ((numerator D).coeff i) := by
  unfold numerator
  rw [numeratorOf_coeff, numeratorOf_coeff]
  by_cases hi : i < span D
  · rw [if_pos hi, if_pos hi]
    set f := cohEvField L s
    have e1 : seriesOf (hMix L s) = PowerSeries.map f (seriesOf cohLetters) := by
      ext k; simp [seriesOf, PowerSeries.coeff_map]
      exact (cohEvField_letters s k).symm
    have e2 : ((coframeOf (hMix L s) D : Polynomial _) : PowerSeries (CoordField (LandingCoords L)))
        = PowerSeries.map f ((coframeOf cohLetters D : Polynomial _) : PowerSeries CohField) := by
      rw [coframeOf_hMix_eq_map]
      ext k
      simp [Polynomial.coeff_coe, PowerSeries.coeff_map, Polynomial.coeff_map]
      rfl
    rw [e1, e2, ← map_mul, PowerSeries.coeff_map]
  · rw [if_neg hi, if_neg hi, map_zero]

/-- **The numerator at the landing letters vanishes exactly at the rows.** -/
theorem coeff_numeratorOf_hMix_ne_zero_iff (s : ℕ) {n : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) {i : ℕ} (h0 : 0 < i) (hM : i < span D) :
    (numeratorOf (hMix L s) D).coeff i ≠ 0 ↔ i ∉ rowSet D := by
  rw [numeratorOf_hMix_coeff, ← numerator_coeff_eq_zero_iff hD h0 hM]
  exact (map_ne_zero_iff _ (cohEvField L s).injective)

end SkewRibbonRecognition.Comparison
