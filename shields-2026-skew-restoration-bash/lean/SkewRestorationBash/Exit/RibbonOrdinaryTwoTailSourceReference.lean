/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailOriginal
import SkewRestorationBash.NonspanningZero
import SkewRestorationBash.OrdinaryOneTailBootstrap
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailFirstLive
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBits

/-!
# The source live reference of an ordinary two-tail mark

Sector: the native zero board \(Z=(X_W\setminus\{s\},Y_W\setminus\{t\})\) of the source mark does
not span \([0,w]\).  Then the zero-pin window of the source has an internal square cut, so its top
corner is vacant, exactly as at an end vacancy for one tail.  When \(Z\) spans there is no such
cut and the corner carries \(Z\)'s own pole; that sector is not covered here.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {w N p j : ℕ}
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low

-- TODO-COPIED: `one_tail_selected_window_top` (private).
private theorem two_tail_selected_window_top {D : Bool → NoTailRead N} {α : Low}
    {g : Bool → PSˣ} {hJ : j * p + (w + 1) ≤ N + 1} {σ : Bool}
    (R : OneTailSingleTensor α g D p j hJ σ) :
    (D σ).Q (strideWindow hJ 0) (strideWindow hJ (Fin.last w)) =
      -(noTailTopEval w (X - C α))⁻¹ := by
  have h := R.corners.1
  change oneTailBand (D σ) p w j 0 (Fin.last w) =
    -(noTailTopEval w (X - C α))⁻¹ at h
  have he : oneTailBand (D σ) p w j = (D σ).Q.submatrix
      (strideWindow hJ) (strideWindow hJ) := dite_eq_left hJ
  rw [he] at h
  exact h

-- TODO-COPIED: `ordinary_one_tail_original_source_reference`; the omitted seat of the turned
-- source cap is an arbitrary seat `b₀` (it is `w - t` for two tails), and the phases are `(s,t)`.
/-- The actual source pole has the calibrated normalized output at the
selected read. The full source reference remains the sum of its two real
directed matrices, including the one regular head. -/
theorem two_tail_original_source_reference {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (hw : 0 < χ.ω.width) (hp : χ.ω.width < χ.ω.period.toNat)
    (hq : j < span χ.D) (hj : 0 < j)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate F) (span χ.D) χ.ω.period.toNat χ.ω.width)
    (α : markedCapLowerField χ.ω.width)
    (hMono : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (src : ∀ u : Bool, OneTailActualCap (if u then rotate F else F) χ.ω.width)
    (C₀ : OneTailClosedFlags χ.ω.W χ.ω.width)
    (C₁ : OneTailClosedFlags (rotate χ.ω.W) χ.ω.width)
    (c b₀ : Fin (χ.ω.width + 1)) (h₀ : C₀.OmitsRow (src false).physicalBoard c)
    (h₁ : C₁.OmitsRow (src true).physicalBoard b₀)
    (hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1) (σ : Bool)
    (R : OneTailSingleTensor α
      (fun u => liveCapGaugeResidue α (src u).lowerInverse (src u).no_zero)
      (oneTailOriginalRead F hF hNF) χ.ω.period.toNat j hJ σ)
    (hLive : ordinarySourceLiveBit (if σ then rotate χ.D else χ.D) j = true) :
    ∃ f : PowerSeries (markedCapLowerField χ.ω.width), PowerSeries.constantCoeff f = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (R.head false + R.head true)
        (-coframeTensor χ.ω.width 1 f) := by
  let w := χ.ω.width
  let p := χ.ω.period.toNat
  let a := j * p
  let D := oneTailOriginalRead F hF hNF
  have ha : 0 < a := Nat.mul_pos hj (by omega)
  have hWc := (show χ.ω.IsLegalNonempty from ⟨hχ.1.2.2.2, hW⟩).nonemptyMark.2.1
  have hMono' : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2 :=
    hMono.trans (ordinary_one_tail_monic_of_whole hWc (isConnectedSkew_rotate hWc)
      (cellSchur_rotate χ.ω.W).symm)
  cases σ with
  | false =>
    have hcL : HasPhysicalSquareCutBefore (D false).diagram a := cF.1 j hj hq.le
    have hcR : HasPhysicalSquareCutBefore (D false).diagram (a + (w + 1)) := by
      change HasPhysicalSquareCutBefore F (a + (w + 1))
      simpa only [a, Nat.add_assoc] using cF.2 j hq
    obtain ⟨P⟩ := ordinary_one_tail_source_pole_of_compiled_words (D false)
      hF hw ha hJ hcL hcR R.border R.incidence (two_tail_selected_window_top R)
      hWc rfl (source_live_pin_words hχ hW hHH hI hph hj hq hLive)
    have hRef := ordinary_one_tail_source_paired_live_reference
      (src false) hWc rfl α hMono C₀ c h₀ P R.regular
    exact ⟨P.right * P.left, hRef⟩
  | true =>
    have hcL : HasPhysicalSquareCutBefore (D true).diagram a := cFr.1 j hj hq.le
    have hcR : HasPhysicalSquareCutBefore (D true).diagram (a + (w + 1)) := by
      change HasPhysicalSquareCutBefore (rotate F) (a + (w + 1))
      simpa only [a, Nat.add_assoc] using cFr.2 j hq
    obtain ⟨P⟩ := ordinary_one_tail_source_pole_of_compiled_words (D true)
      (isConnectedSkew_rotate hF) hw ha hJ hcL hcR R.border R.incidence
      (two_tail_selected_window_top R) (isConnectedSkew_rotate hWc) span_rotate
      (source_turned_live_pin_words hχ hW hHH hI hph hj hq hLive (hNF.trans hN))
    have hRef := ordinary_one_tail_source_paired_live_reference
      (src true) (isConnectedSkew_rotate hWc) span_rotate α hMono' C₁ b₀ h₁ P R.regular
    have hTurn := hRef.2
    change HasClearedLiveMatrix (markedCapRawEval w) α (R.head true + R.head false)
      (-coframeTensor w 1 (P.right * P.left)) at hTurn
    exact ⟨P.right * P.left, hRef.1, by simpa only [add_comm (R.head false) (R.head true)]
      using hTurn⟩


end SkewRestorationBash
