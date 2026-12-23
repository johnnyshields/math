-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplQ1Neutral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplQ1Neutral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplQ1Neutral.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplArrNuGeneral
import SkewRibbonRecognition.Cofaces.SqSpecialize
import SkewRibbonRecognition.Children.BigTwistAgree

/-!
# The `q = 1` identity at the neutral letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`.  The landing identity
`Q1Raw` for the array `mixedArray` and the twisted entries specializes, through the independence
of the returned letters (`q1Raw_specialize`), to the neutral letters `update (hL L s) M t`: the
array becomes `κ (G_k C_{M-j} - G'_k C'_{M-j})` (`arr_nuMap_general`, no half-turn) and the entries
below `M` become the images `landingToBig` of the landing entries (`nu_repPoly`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCofactorIndependence SkewCoframeRigidity.FixedCap Endpoints Finset Polynomial

theorem Q1Sum_congr_arr {T : Type*} [CommRing T] (M : ℕ) (A A' : ℕ → ℕ → T) (e₀ e₁ : ℕ → T)
    (a b : ℕ) (h : ∀ j k, 1 ≤ j → j ≤ M → k < M → A j k = A' j k) :
    Q1Sum M A e₀ e₁ a b = Q1Sum M A' e₀ e₁ a b := by
  unfold Q1Sum
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  have hj' := Finset.mem_Icc.mp hj
  rw [h j k hj'.1 hj'.2 (Finset.mem_range.mp hk)]

namespace Comparison

variable {L : LandingData}

/-- `ν` of the chosen representative of weight `p < M` is the landing coefficient. -/
theorem nu_repPoly (s : ℕ) (x : CoordField (FineCoords L)) (t : CoordField (BigCoords L))
    (hM : 1 ≤ L.M) (p : ℕ) (hp : p < L.M) :
    nuMap s t (repPoly L s x p) = landingToBig L (PowerSeries.coeff p (mixedTwistMap L s x)) := by
  obtain ⟨hP, hPe⟩ := repPoly_spec (L := L) s x p
  set P := repPoly L s x p
  have hνX : ∀ ℓ : ℕ+, (ℓ : ℕ) ≤ p →
      nuMap s t (MvPolynomial.X ℓ) = landingToBig L (landingR L ℓ) := by
    intro ℓ hℓ
    rw [nuMap_X, Function.update_of_ne (by have := ℓ.pos; omega)]
    exact hL_pos s (ℓ : ℕ) ℓ.pos (by omega)
  have hν : nuMap s t P = MvPolynomial.eval₂ (fineBigMap L)
      (fun ℓ => nuMap s t (MvPolynomial.X ℓ)) P := by
    have : nuMap s t = MvPolynomial.eval₂Hom (fineBigMap L)
        (fun ℓ => nuMap s t (MvPolynomial.X ℓ)) := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun ℓ => ?_)
      · simp [nuMap_C]
      · simp
    have h2 := congrArg (fun g => g P) this
    simp only [MvPolynomial.coe_eval₂Hom] at h2
    exact h2
  have hΦ : landingToBig L (MvPolynomial.eval₂ (fineMap L) (returnedLetters L) P) =
      MvPolynomial.eval₂ (fineBigMap L) (fun ℓ => landingToBig L (returnedLetters L ℓ)) P := by
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    ext a
    exact landingToBig_fineMap L a
  rw [← hPe, hν, hΦ]
  exact eval₂_eq_of_low _ _ _ hP (fun ℓ hℓ => by
    have := hνX ℓ hℓ
    simpa [returnedLetters, retWt] using this)

/-- **`q1Raw_neutral`**: the `q = 1` identity at the neutral letters, for two arbitrary
Schur-equal profiles.  The entries are the images under `landingToBig` of the landing entries. -/
theorem q1Raw_neutral (s : ℕ) (hM : 1 ≤ L.M) (t : CoordField (BigCoords L))
    (hdet : (fullMatrixOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2)).det = 0)
    (x₀ x₁ : CoordField (FineCoords L)) (a b : ℕ) (haM : a ≤ L.M) (hbM : b ≤ L.M)
    (h0 : Q1Raw L.M (fun j k => mixedArray L s j k)
      (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
      (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) a b) :
    Q1Raw L.M
      (adjArr2 (cornerOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2))
        L.M
        (coframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2))
        (leftCoframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2))
        (coframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V').2))
        (leftCoframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V').2)))
      (fun n => landingToBig L (PowerSeries.coeff n (mixedTwistMap L s x₀)))
      (fun n => landingToBig L (PowerSeries.coeff n (mixedTwistMap L s x₁))) a b := by
  have hsp := q1Raw_specialize s x₀ x₁ a b h0 (nuMap s t)
  have e1 := Q1Sum_congr_arr L.M (fun j k => nuMap s t (arrPoly L s j k))
    (adjArr2 (cornerOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2))
    L.M
    (coframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2))
    (leftCoframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2))
    (coframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V').2))
    (leftCoframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V').2)))
    (fun n => nuMap s t (repPoly L s x₀ n)) (fun n => nuMap s t (repPoly L s x₁ n)) a b
    (fun j k hj1 hjM hk => by
      rw [arr_nuMap_general s hM t hdet j k hjM]
      unfold adjArr2
      rw [outerArr_nat L.M _ _ hjM hk.le, outerArr_nat L.M _ _ hjM hk.le])
  rw [e1] at hsp
  have e2 := Q1Sum_congr_lt L.M
    (adjArr2 (cornerOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2))
      L.M (coframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2))
      (leftCoframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2))
      (coframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V').2))
      (leftCoframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V').2)))
    (fun n => nuMap s t (repPoly L s x₀ n)) (fun n => nuMap s t (repPoly L s x₁ n))
    (fun n => landingToBig L (PowerSeries.coeff n (mixedTwistMap L s x₀)))
    (fun n => landingToBig L (PowerSeries.coeff n (mixedTwistMap L s x₁))) a b haM hbM
    (fun n hn => nu_repPoly s x₀ t hM n hn) (fun n hn => nu_repPoly s x₁ t hM n hn)
  rw [e2] at hsp
  exact hsp

end Comparison

end SkewRibbonRecognition
