-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckSelf.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckSelf.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckSelf.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingGradient4Self
import SkewRibbonRecognition.Comparison.LandingEmptyHyp
import SkewRibbonRecognition.Completion.LineDeckNoCur

/-!
# The baseline data of the half-turn landing without `0 < δ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: under the flag data of a
self-reflecting finer (`SelfData`) the baseline data of the half-turn landing, with the same
lists, phases and record, are those of the landing, and the sign of `δ` is not used.

* `emptyBaselineHyp_rotate`: `EmptyBaselineHyp L.rotate` from `EmptyBaselineHyp L` and `SelfData`.
* `emptyRotSameData_of_selfData`: `EmptyRotSameData`.
* `ordinaryShape_of_selfData_nocur`: `OrdinaryShape` from `EmptyBaselineHyp`, `SelfData`, the
  wave transports and `LandingBranchI` alone.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData} {s t : ℕ}

/-- The baseline hypotheses at the half-turn landing, from those at the landing and `SelfData`. -/
noncomputable def emptyBaselineHyp_rotate {r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ}
    (H : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (S : SelfData L s t) :
    EmptyBaselineHyp L.rotate s t r v B₀ C₀ Q β τ where
  o := ⟨H.o.ω.rotate, MarkedInner.isLegal_rotate H.o.legal, by
      rw [LandingData.rotate_E, ← H.o.inner]; rfl, by
      rw [MarkedInner.width_rotate]; exact H.o.width_eq⟩
  hcurE := (currentEq_rotate L).mpr H.hcurE
  hc := by
    change L.μ.case.rotate = .a
    rw [H.hc]; rfl
  hph := hasPhases_rotate L.legal H.hph S.phase_sum
  hr := H.hr
  hv := by rw [rotate_width]; exact H.hv
  hBinj := H.hBinj
  hCinj := H.hCinj
  hρ := fun y => by rw [nativeRows_rotate S.betaX_eq]; exact H.hρ y
  hκ := fun y => by rw [nativeCols_rotate S.betaY_eq]; exact H.hκ y
  hBset := fun x => by
    have hrn : r = L.μ.period.toNat := by have := H.hr; omega
    have h' : FoldSupplied.mixRowSet L.rotate.μ.E L.μ.period.toNat =
        FoldSupplied.mixRowSet L.μ.E L.μ.period.toNat := mixRowSet_rotate S.betaX_eq
    rw [hrn, h', ← hrn]
    exact H.hBset x
  hCset := fun y => by
    have hrn : r = L.μ.period.toNat := by have := H.hr; omega
    have h' : FoldSupplied.nativeColSet L.rotate.μ.E L.μ.period.toNat =
        FoldSupplied.nativeColSet L.μ.E L.μ.period.toNat := nativeColSet_rotate S.betaY_eq
    rw [hrn, h', ← hrn]
    exact H.hCset y
  hlo := H.hlo
  hQ := by rw [rotate_Q]; exact H.hQ
  hβ := H.hβ
  hQβ := by rw [rotate_M]; exact H.hQβ
  hsβ := H.hsβ

/-- **`EmptyRotSameData` from the baseline data of the landing and `SelfData`.** -/
noncomputable def emptyRotSameData_of_selfData {r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ}
    {Q β τ : ℕ} (H : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (S : SelfData L s t) :
    EmptyRotSameData L s t r v B₀ C₀ Q β τ where
  H := H
  Hrot := emptyBaselineHyp_rotate H S
  tr := rotTransport_of_selfData S r B₀ C₀ β

/-- **`OrdinaryShape` of a self-reflecting landing** from the baseline data, the wave transports
and `LandingBranchI`. -/
theorem ordinaryShape_of_selfData_nocur {r v Q β τ : ℕ}
    (H : EmptyBaselineHyp L s t r v (natRows L) (natCols L t) Q β τ) (S : SelfData L s t)
    (hτ : τ ≤ 1) (T : WaveTransportsRot L s t r v (natRows L) (natCols L t) Q β)
    (σ : Fin (landingRows L).card) (hI : LandingBranchI L s t σ) : OrdinaryShape L s t σ :=
  ordinaryShape_of_landing_signfree_pg_rot' (emptyRotSameData_of_selfData H S) hτ T σ hI

end SkewRibbonRecognition.Comparison
