/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailOriginal
import SkewRestorationBash.NonspanningZero
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSingleCorner

/-!
# The first live pole of an ordinary two-tail comparison, nonspanning zero board

Sector: the native zero board \(Z=(X_W\setminus\{s\},Y_W\setminus\{t\})\) of the source mark does
not span \([0,w]\).  Then the zero-pin window of the source has an internal square cut, so its top
corner is vacant, exactly as at an end vacancy for one tail.  When \(Z\) spans there is no such
cut and the corner carries \(Z\)'s own pole; that sector is not covered here.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

-- TODO-COPIED: `oneTailCapsOfGrids` (private).
private noncomputable def twoTailCapsOfGrids {F : Diagram} {M p w : ℕ} (hM : 0 < M)
    (cF : OrdinaryRibbonGridCuts F M p w)
    (cFr : OrdinaryRibbonGridCuts (rotate F) M p w) :
    ∀ a : Bool, OneTailActualCap (if a then rotate F else F) w
  | false => OneTailActualCap.ofCut F w (by
      simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 hM)
  | true => OneTailActualCap.ofCut (rotate F) w (by
      simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 hM)

-- TODO-COPIED: `ordinary_one_tail_first_live_of_original`, with `s,0` replaced by `s,t`.
/-- Produce the four true cap boards and two allocated tensors directly
from the original HH composition and its specified connected mate.
This is the complete first-pole input; it does not select a cap deletion
or infer the zero word at a remote double-zero stride. -/
theorem two_tail_first_live_of_original {ω : MarkedInner} {A H : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period)
    (hA : IsConnectedSkew A) (hI : SkewRibbonPeriod.interior A = ∅)
    {s t : ℤ} (hph : ω.IsPhases s t) (hs : s < ω.widthZ) (htpos : 0 < t)
    (hnon : ¬ OrdinaryZeroSpans ω.W s t)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose A) = cellSchur H)
    (hj : 0 < j) (hjM : j < span A) (hAs : ordinarySourceLiveBit A j ≠
      ordinarySourceLiveBit (rotate A) j)
    (hN : N + 1 = span A * ω.period.toNat + ω.width) :
    let F := ω.compose A
    let w := ω.width
    let p := ω.period.toNat
    ∃ (hNF : span F = N + 1) (hNH : span H = N + 1)
      (hJ : j * p + (w + 1) ≤ N + 1)
      (src : ∀ a : Bool, OneTailActualCap (if a then rotate F else F) w)
      (mate : ∀ a : Bool, OneTailActualCap (if a then rotate H else H) w)
      (α : markedCapLowerField w) (σ τ : Bool)
      (S : OneTailSingleTensor α
        (fun a => liveCapGaugeResidue α (src a).lowerInverse (src a).no_zero)
        (oneTailOriginalRead F (hω.1.isConnectedSkew_compose hA) hNF) p j hJ σ)
      (T : OneTailSingleTensor α
        (fun a => liveCapGaugeResidue α (mate a).lowerInverse (mate a).no_zero)
        (oneTailOriginalRead H hH hNH) p j hJ τ),
      noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile ω.W).2 ∧
      S.head false + S.head true = T.head false + T.head true ∧
      ordinarySourceLiveBit (if σ then rotate A else A) j = true := by
  intro F w p
  have hF : IsConnectedSkew F := hω.1.isConnectedSkew_compose hA
  have hw : 0 < w := by
    have h : (1 : ℤ) ≤ (w : ℤ) := hω.width_pos
    omega
  have hpw : w < p := by
    have h := hω.width_lt_period
    change (w : ℤ) < ω.period at h
    change w < ω.period.toNat
    rw [← hω.1.period_toNat_cast] at h
    exact_mod_cast h
  obtain ⟨hspan, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hA hI
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hpw cF cFr
  have hNF : span F = N + 1 := hspan.trans hN.symm
  have hNH : span H = N + 1 := (span_eq_of_cellSchur_eq hF hH hWhole).symm.trans hNF
  have hJ : j * p + (w + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right p (show j + 1 ≤ span A by omega)
    rw [Nat.add_mul, one_mul] at hMul
    change N + 1 = span A * p + w at hN
    omega
  let src := twoTailCapsOfGrids (by omega) cF cFr
  let mate := twoTailCapsOfGrids (by omega) cH cHr
  obtain ⟨α, σ, hα, hσ, hLiveσ⟩ := two_tail_source_single_corner hω hHH hp hA hI hph hs htpos hnon
    hj hjM hAs hN hNF cF cFr
  obtain ⟨τ, S, T, hPair⟩ := ordinary_one_tail_original_single_tensor_pair hF hH hWhole
    hNF hNH hN hw hpw cF cFr cH cHr hj hjM hJ α σ src mate hσ
  exact ⟨hNF, hNH, hJ, src, mate, α, σ, τ, S, T, hα, hPair, hLiveσ⟩


end SkewRestorationBash
