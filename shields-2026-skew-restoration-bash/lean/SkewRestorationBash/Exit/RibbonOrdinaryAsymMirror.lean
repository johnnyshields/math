/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailOriginal
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBand
import SkewRestorationBash.Exit.RibbonOrdinaryAsymRootUnique

/-!
# The first-live data at the mirror pin

The asymmetry of the source bits at `j` is the asymmetry at `span D - j`, so the first-live
construction applies at the mirror pin as well.
-/

namespace SkewRestorationBash

open SkewGluing

open Polynomial SkewAreaInduction in
/-- The conclusion of `ordinary_one_tail_first_live_of_original` at the pin `j`. -/
def FirstLiveDataAt (ω : MarkedInner) (A H : Diagram) (hω : ω.IsLegalNonempty)
    (hA : IsConnectedSkew A) (hH : IsConnectedSkew H) (N j : ℕ) : Prop :=
  ∃ (hNF : span (ω.compose A) = N + 1) (hNH : span H = N + 1)
    (hJ : j * ω.period.toNat + (ω.width + 1) ≤ N + 1)
    (src : ∀ a : Bool, OneTailActualCap (if a then rotate (ω.compose A) else ω.compose A) ω.width)
    (mate : ∀ a : Bool, OneTailActualCap (if a then rotate H else H) ω.width)
    (α : markedCapLowerField ω.width) (σ τ : Bool)
    (S : OneTailSingleTensor α
      (fun a => liveCapGaugeResidue α (src a).lowerInverse (src a).no_zero)
      (oneTailOriginalRead (ω.compose A) (hω.1.isConnectedSkew_compose hA) hNF)
      ω.period.toNat j hJ σ)
    (T : OneTailSingleTensor α
      (fun a => liveCapGaugeResidue α (mate a).lowerInverse (mate a).no_zero)
      (oneTailOriginalRead H hH hNH) ω.period.toNat j hJ τ),
    noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2 ∧
      S.head false + S.head true = T.head false + T.head true

/-- The first-live data at the mirror pin `span A - j`. -/
theorem first_live_at_mirror {ω : MarkedInner} {A H : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period)
    (hA : IsConnectedSkew A) (hI : SkewRibbonPeriod.interior A = ∅)
    {s : ℤ} (hph : ω.IsPhases s 0)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose A) = cellSchur H)
    (hj : 0 < j) (hjM : j < span A)
    (hAs : ordinarySourceLiveBit A j ≠ ordinarySourceLiveBit (rotate A) j)
    (hN : N + 1 = span A * ω.period.toNat + ω.width) :
    FirstLiveDataAt ω A H hω hA hH N (span A - j) :=
  ordinary_one_tail_first_live_of_original hω hHH hp hA hI hph hH hWhole
    (j := span A - j) (by omega) (by omega) (asymmetric_mirror hA hI hj hjM hAs) hN

end SkewRestorationBash
