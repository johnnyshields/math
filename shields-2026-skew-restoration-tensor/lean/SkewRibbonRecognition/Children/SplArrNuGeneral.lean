-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplArrNuGeneral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplArrNuGeneral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplArrNuGeneral.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.HeqNu
import SkewRibbonRecognition.Children.HeqLetters
import SkewRibbonRecognition.Children.SplMatrixPowersGeneral
import SkewRibbonRecognition.Children.SplCoframeTop
import SkewRibbonRecognition.Children.SplQ1Specialize
import SkewRibbonRecognition.Cofaces.AdjugateCoeffs
import SkewRibbonRecognition.Comparison.SplAdjDiff

/-!
# The specialized difference array for a general pair of profiles

No half-turn is assumed.  At letters `h` for which the full determinants of two Schur-equal profiles
`P`, `P'` of the same top `M` vanish (the neutral letters), every adjugate entry in the box is
`κ G_k C_{M-j}` (`absAdjSpec_eq_coframes`), with the same corner `κ` for both, so the difference
array is `κ (G_k C_{M-j} - G'_k C'_{M-j})` (`absAdjSpec_diff_general`).  Applied at
`nuMap s t` this is the neutral array of the landing (`arr_nuMap_general`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewCofactorIndependence Endpoints Matrix

theorem corner_eq_of_schur_eq_gen {E : Type*} [Field E] [CharZero E] {n n' : ℕ} (P : Profile n)
    (P' : Profile n') (hs : P.schur = P'.schur) (h : ℕ → E) :
    cornerOf h (betaDiagramOf P) = cornerOf h (betaDiagramOf P') := by
  have hn := rows_eq_of_schur_eq hs
  subst hn
  exact corner_eq_of_schur_eq hs h

theorem absAdjSpec_diff_general {E : Type*} [Field E] [CharZero E] {n n' : ℕ} (P : Profile n)
    (P' : Profile n') (hs : P.schur = P'.schur) (h : ℕ → E)
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0)
    (hT' : IsUnit (properMatrixOf h (betaDiagramOf P')).det)
    (hdet' : (fullMatrixOf h (betaDiagramOf P')).det = 0) (M : ℕ) (hM : P.xi 0 = M)
    (hM' : P'.xi 0 = M) (j k : ℤ) (hj0 : 0 ≤ j) (hjM : j ≤ M) (hk0 : 0 ≤ k) :
    absAdjSpec h P j k - absAdjSpec h P' j k =
      cornerOf h (betaDiagramOf P) *
        ((coframeOf h (betaDiagramOf P)).coeff k.toNat *
            (leftCoframeOf h (betaDiagramOf P)).coeff (M - j).toNat -
          (coframeOf h (betaDiagramOf P')).coeff k.toNat *
            (leftCoframeOf h (betaDiagramOf P')).coeff (M - j).toNat) := by
  rw [absAdjSpec_eq_coframes P h hT hdet j k hj0 (by omega) hk0,
    absAdjSpec_eq_coframes P' h hT' hdet' j k hj0 (by omega) hk0,
    adjugate_last_zero_eq_corner, adjugate_last_zero_eq_corner,
    ← corner_eq_of_schur_eq_gen P P' hs h, hM, hM']
  ring

theorem neutral_general {E : Type*} [Field E] [CharZero E] {n n' : ℕ} (P : Profile n)
    (P' : Profile n') (hs : P.schur = P'.schur) (h : ℕ → E) (M : ℕ) (t : E)
    (hT : IsUnit (properMatrixOf (Function.update h M t) (betaDiagramOf P)).det)
    (hT' : IsUnit (properMatrixOf (Function.update h M t) (betaDiagramOf P')).det)
    (hdet : (fullMatrixOf (Function.update h M t) (betaDiagramOf P)).det = 0)
    (hM : P.xi 0 = M) (hM' : P'.xi 0 = M) (j k : ℤ) (hj0 : 0 ≤ j) (hjM : j ≤ M) (hk0 : 0 ≤ k) :
    absAdjSpec (Function.update h M t) P j k - absAdjSpec (Function.update h M t) P' j k =
      cornerOf (Function.update h M t) (betaDiagramOf P) *
        ((coframeOf (Function.update h M t) (betaDiagramOf P)).coeff k.toNat *
            (leftCoframeOf (Function.update h M t) (betaDiagramOf P)).coeff (M - j).toNat -
          (coframeOf (Function.update h M t) (betaDiagramOf P')).coeff k.toNat *
            (leftCoframeOf (Function.update h M t) (betaDiagramOf P')).coeff (M - j).toNat) := by
  have hn := rows_eq_of_schur_eq hs
  subst hn
  have hdet' := neutral_letter_schur_eq (betaDiagramOf P) (betaDiagramOf P')
    (cohSchur_eq_of_profile hs) h M t hdet
  exact absAdjSpec_diff_general P P' hs _ hT hdet hT' hdet' M hM hM' j k hj0 hjM hk0

variable {L : LandingData} (s : ℕ)

/-- **`ν ∘ arrPoly` is the neutral difference array of two arbitrary Schur-equal profiles.** -/
theorem arr_nuMap_general (hM : 1 ≤ L.M) (t : CoordField (BigCoords L))
    (hdet : (fullMatrixOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2)).det = 0)
    (j k : ℕ) (hjM : j ≤ L.M) :
    nuMap s t (arrPoly L s j k) =
      cornerOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2) *
        ((coframeOf (Function.update (hL L s) L.M t)
            (betaDiagramOf (cellProfile L.V).2)).coeff k *
            (leftCoframeOf (Function.update (hL L s) L.M t)
              (betaDiagramOf (cellProfile L.V).2)).coeff (L.M - j) -
          (coframeOf (Function.update (hL L s) L.M t)
            (betaDiagramOf (cellProfile L.V').2)).coeff k *
            (leftCoframeOf (Function.update (hL L s) L.M t)
              (betaDiagramOf (cellProfile L.V').2)).coeff (L.M - j)) := by
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV'] at this
  rw [specialize_arrPoly s (nuMap s t) j k]
  have hv : (fun m => if m = 0 then nuMap s t (MvPolynomial.C (-(coordElt (clockG L s))))
      else if h : 0 < m then nuMap s t (MvPolynomial.X ⟨m, h⟩) else 0) =
      Function.update (hL L s) L.M t := funext (hv_nuMap s hM t)
  rw [hv]
  have hT : IsUnit (properMatrixOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2)).det := by
    have := properDet_unit_update L s (betaDiagramOf_connected (cellProfile L.V).2) t
    rwa [span_betaDiagramOf, span_profile_xi L] at this
  have hT' : IsUnit (properMatrixOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V').2)).det := by
    have := properDet_unit_update L s (betaDiagramOf_connected (cellProfile L.V').2) t
    rwa [span_betaDiagramOf, span_profile_xi' L] at this
  have h := neutral_general (cellProfile L.V).2 (cellProfile L.V').2 hs (hL L s) L.M t hT hT' hdet
    (span_profile_xi L) (span_profile_xi' L) (j : ℤ) (k : ℤ) (by omega) (by exact_mod_cast hjM)
    (by omega)
  simpa [Int.toNat_natCast, show ((L.M : ℤ) - j).toNat = L.M - j by omega] using h

end SkewRibbonRecognition
