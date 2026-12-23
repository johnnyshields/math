-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingEmptyHyp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingEmptyHyp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingEmptyHyp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingEmptyBaseline
import SkewRibbonRecognition.Comparison.LandingEmptyWaveNum
import SkewRibbonRecognition.Comparison.LandingEmptyWaveDen
import SkewRibbonRecognition.Comparison.LandingGradient2Landing

/-!
# The baseline hypotheses and the two orientations at an empty finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equations `ph:ordinary-baseline` and `ph:ordinary-gradient`, at an empty finer.  `EmptyBaselineHyp` is `BaselineHyp` without `0 < δ`: at an empty finer the width is `0`
 and `δ = -w < 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

/-- The hypotheses of `landing_full_baseline`, at the data `(s, t, r, v, B₀, C₀, Q, β, τ)`. -/
structure EmptyBaselineHyp (L : LandingData) (s t r v : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (Q β τ : ℕ) where
  o : OriginalMark L
  hcurE : CurrentEq L
  hc : L.μ.case = .a
  hph : L.μ.HasPhases s t
  hr : (r : ℤ) = L.μ.period
  hv : (v : ℤ) = L.μ.width
  hBinj : Function.Injective B₀
  hCinj : Function.Injective C₀
  hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y
  hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y
  hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E r ↔ ∃ b, B₀ b = x
  hCset : ∀ y, y ∈ (FoldSupplied.nativeColSet L.μ.E r).erase t ↔ ∃ c, C₀ c = y
  hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v
  hQ : (Q : ℤ) = L.Q
  hβ : β < r
  hQβ : Q + β = (L.M + τ) * r + s
  hsβ : s ≠ β

/-- Dropping `0 < δ` from the baseline hypotheses. -/
def BaselineHyp.toEmpty {L : LandingData} {s t r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ}
    {Q β τ : ℕ} (H : BaselineHyp L s t r v B₀ C₀ Q β τ) :
    EmptyBaselineHyp L s t r v B₀ C₀ Q β τ where
  o := H.o
  hcurE := H.hcurE
  hc := H.hc
  hph := H.hph
  hr := H.hr
  hv := H.hv
  hBinj := H.hBinj
  hCinj := H.hCinj
  hρ := H.hρ
  hκ := H.hκ
  hBset := H.hBset
  hCset := H.hCset
  hlo := H.hlo
  hQ := H.hQ
  hβ := H.hβ
  hQβ := H.hQβ
  hsβ := H.hsβ

/-- **`landing_full_baseline` on the full ranges.** -/
theorem empty_full_baseline_range (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (H : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) :
    FullBaseline L s t r B₀ C₀ β τ := by
  have hb := profile_flag_bounds (cellProfile L.V).2 L.M (span_profile_xi L)
  have hb' := profile_flag_bounds (cellProfile L.V').2 L.M (span_profile_xi' L)
  have := landing_full_baseline_noδ (L := L) H.o H.hcurE H.hc H.hph H.hr H.hv B₀ C₀ H.hBinj H.hCinj
    H.hρ H.hκ H.hBset H.hCset H.hlo Q H.hQ β τ H.hβ H.hQβ H.hsβ
    (m := Fin L.M) (fun j => j.val + 1) (fun k => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun j => by omega)
    (fun j => by have := j.2; omega) (fun a b h => Fin.ext h) (fun k => by have := k.2; omega)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := hb.1 i
      exact ⟨⟨((cellProfile L.V).2.xi i).toNat - 1, by omega⟩, by simp; omega⟩)
    (fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2⟩ := hb.2 i
      exact ⟨⟨((cellProfile L.V).2.zeta i).toNat, by omega⟩, by simp; omega⟩)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := hb'.1 i
      exact ⟨⟨((cellProfile L.V').2.xi i).toNat - 1, by omega⟩, by simp; omega⟩)
    (fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2⟩ := hb'.2 i
      exact ⟨⟨((cellProfile L.V').2.zeta i).toNat, by omega⟩, by simp; omega⟩)
  simpa [FullBaseline] using this

/-- The data under which the two orientations of the baseline can be summed: the baseline
hypotheses at the landing and at the half-turn landing, with the same data `(s, t, r, v, B₀, C₀,
Q, β, τ)`, and the transport of the returned coordinates and the row record. -/
structure EmptyRotSameData (L : LandingData) (s t r v : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (Q β τ : ℕ) where
  H : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ
  Hrot : EmptyBaselineHyp L.rotate s t r v B₀ C₀ Q β τ
  tr : RotTransport L s t r B₀ C₀ β

/-- **`ph:ordinary-baseline`, for a landing whose half-turn has the same data.**  The two coarse
orientations of the whole comparison sum to `∑_n T_n J_{M-n+1+τ} = 0`. -/
theorem empty_baseline_J_of_rotSame (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ) (hτ : τ ≤ 1) :
    BaselineJ (landingArray L s) (landingR L) (landingRecord L s t r B₀ C₀ β) L.M τ := by
  have E1 := fullBaseline_orientation L (empty_full_baseline_range L D.H)
  have E1r := fullBaseline_orientation L.rotate (empty_full_baseline_range L.rotate D.Hrot)
  have hMr : L.rotate.M = L.M := span_rotate
  have hV := L.connV
  have hV' := L.connV'
  have E2 := congrArg D.tr.φ E1r
  rw [orientationSum_map, map_zero] at E2
  have E3 : orientationSum (fun j k : ℕ => evalOne (landingEv L s)
      (absAdj (cellProfile L.V).2.rotate (j : ℤ) k - absAdj (cellProfile L.V').2.rotate (j : ℤ) k))
      (landingR L) (landingRecord L s t r B₀ C₀ β) L.M τ false = 0 := by
    rw [← E2, hMr]
    rw [orientationSum_congr_R _ (landingR L) (fun l => D.tr.φ (landingR L.rotate l)) _ _ _ _
      (fun ℓ h1 _ => (D.tr.ret ℓ h1).symm)]
    congr 1
    · funext j k
      rw [← D.tr.evalOne_comp]
      unfold landingArray
      change _ = D.tr.φ (evalOne (landingEv L.rotate s)
        (absAdj (cellProfile (SkewGluing.rotate L.V)).2 (j : ℤ) k -
          absAdj (cellProfile (SkewGluing.rotate L.V')).2 (j : ℤ) k))
      rw [absAdj_cellProfile_rotate hV, absAdj_cellProfile_rotate hV']
    · funext n
      exact (D.tr.record n).symm
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew hV, cellSchur_of_isConnectedSkew hV'] at this
  exact baselineJ_of_rotation (cellProfile L.V).2 (cellProfile L.V').2 hs L.M τ hτ
    (span_profile_xi L) (span_profile_xi' L) (evalOne (landingEv L s)) (landingR L)
    (landingRecord L s t r B₀ C₀ β) (fun ℓ hℓ => evalOne_coherentLetter_landing L s ℓ hℓ) E1 E3

end SkewRibbonRecognition.Comparison
