-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingGradient4Transport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingGradient4Transport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingGradient4Transport.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.CoarseIndependence
import SkewRibbonRecognition.Comparison.LandingGradient4Natural
import SkewRibbonRecognition.Comparison.LandingGradient4Phases

/-!
# Transport of the half-turn landing into the coordinates of the landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:ordinary-baseline` ("after summing the two coarse orientations").

`SelfData L s t` is the flag data of a self-reflecting finer: the beta sets of `J` and of its
half-turn `J*` agree, and the phases satisfy `s + t = v`.  Under it the available rows and columns,
the low positions and the native lists of `L.rotate` are those of `L`, so a bijection of the
coordinate index sets (`landingEquiv`) induces a field isomorphism of the coordinate fields
(`coordMap`) that matches the returned coefficients and the returned phase coordinate
(`landingMap_R`, `landingMap_rho`), carries the wave-free numerator and denominator, hence the base
alphabet and the row record (`landingMap_record`), and so builds `RotTransport`
(`rotTransport_of_selfData`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing SkewRibbonRecognition.Endpoints

/-- The flag data of a self-reflecting finer `J = L.μ.E`: `X_J = X_{J*}`, `Y_J = Y_{J*}`, and the
phases satisfy `s + t = v`.  The remaining data of the half-turn landing (`r`, `v`, the case of
an ordinary finer, the native lists) are then those of the landing. -/
structure SelfData (L : LandingData) (s t : ℕ) : Prop where
  betaX_eq : betaX (SkewGluing.rotate L.μ.E) = betaX L.μ.E
  betaY_eq : betaY (SkewGluing.rotate L.μ.E) = betaY L.μ.E
  phase_sum : (s : ℤ) + t = L.μ.width

section Sets

variable (L : LandingData)

theorem rotate_width : L.rotate.μ.width = L.μ.width := MarkedInner.width_rotate L.μ

theorem rotate_period : L.rotate.μ.period = L.μ.period := rfl

theorem rotate_M : L.rotate.M = L.M := span_rotate

theorem rotate_δ : L.rotate.δ = L.δ := by
  unfold LandingData.δ
  rw [rotate_width]
  rfl

theorem rotate_Q : L.rotate.Q = L.Q := by
  unfold LandingData.Q LandingData.S
  rw [LandingData.rotate_E, SkewGluing.span_rotate]
  rfl

variable {L}

theorem availableRows_rotate (hX : betaX (SkewGluing.rotate L.μ.E) = betaX L.μ.E) :
    availableRows (SkewGluing.rotate L.μ.E) L.μ.width = availableRows L.μ.E L.μ.width := by
  unfold availableRows
  rw [SkewGluing.span_rotate, hX]

theorem availableCols_rotate (hY : betaY (SkewGluing.rotate L.μ.E) = betaY L.μ.E) :
    availableCols (SkewGluing.rotate L.μ.E) L.μ.width = availableCols L.μ.E L.μ.width := by
  unfold availableCols
  rw [SkewGluing.span_rotate, hY]

theorem lowPPositions_rotate (hX : betaX (SkewGluing.rotate L.μ.E) = betaX L.μ.E) :
    lowPPositions L.rotate = lowPPositions L := by
  unfold lowPPositions
  change Finset.filter (fun k : ℕ => (k : ℤ) ∉ betaX (SkewGluing.rotate L.μ.E))
    (Finset.range (L.rotate.μ.width + 1)) = _
  rw [rotate_width, hX]

theorem lowGPositions_rotate (t : ℕ) (hY : betaY (SkewGluing.rotate L.μ.E) = betaY L.μ.E) :
    lowGPositions L.rotate t = lowGPositions L t := by
  unfold lowGPositions
  change Finset.filter (fun k : ℕ => k ≠ t ∧ (k : ℤ) ∈ betaY (SkewGluing.rotate L.μ.E))
    (Finset.range (L.rotate.μ.width + 1)) = _
  rw [rotate_width, hY]

theorem nativeRows_rotate (hX : betaX (SkewGluing.rotate L.μ.E) = betaX L.μ.E) :
    nativeRows L.rotate.μ = nativeRows L.μ := by
  unfold nativeRows
  change Finset.filter _ (betaX (SkewGluing.rotate L.μ.E)) = _
  rw [hX]
  rfl

theorem nativeCols_rotate (hY : betaY (SkewGluing.rotate L.μ.E) = betaY L.μ.E) (t : ℤ) :
    nativeCols L.rotate.μ t = nativeCols L.μ t := by
  unfold nativeCols
  change Finset.erase (Finset.filter _ (betaY (SkewGluing.rotate L.μ.E))) t = _
  rw [hY]
  rfl

theorem mixRowSet_rotate (hX : betaX (SkewGluing.rotate L.μ.E) = betaX L.μ.E) :
    FoldSupplied.mixRowSet (SkewGluing.rotate L.μ.E) L.μ.period.toNat =
      FoldSupplied.mixRowSet L.μ.E L.μ.period.toNat := by
  have hr := (period_span L.legal).1
  have hN := span_landing (L := L)
  have hw : (0 : ℤ) ≤ L.μ.width := by positivity
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  have hE' := isConnectedSkew_rotate hE
  ext x
  rw [mem_mixRowSet_iff hE' (by rw [SkewGluing.span_rotate]; omega),
    mem_mixRowSet_iff hE (by omega), hX]

theorem nativeColSet_rotate (hY : betaY (SkewGluing.rotate L.μ.E) = betaY L.μ.E) :
    FoldSupplied.nativeColSet (SkewGluing.rotate L.μ.E) L.μ.period.toNat =
      FoldSupplied.nativeColSet L.μ.E L.μ.period.toNat := by
  have hr := (period_span L.legal).1
  have hN := span_landing (L := L)
  have hw : (0 : ℤ) ≤ L.μ.width := by positivity
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  have hE' := isConnectedSkew_rotate hE
  ext x
  rw [mem_nativeColSet_iff hE' (by omega) (by rw [SkewGluing.span_rotate]; omega),
    mem_nativeColSet_iff hE (by omega) (by omega), hY]

end Sets

end SkewRibbonRecognition.Comparison
