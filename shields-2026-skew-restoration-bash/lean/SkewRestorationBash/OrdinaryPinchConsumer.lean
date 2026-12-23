/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.AffineCapSolve
import SkewRibbonPeriod.Aligned.Conormal.CapCut

/-!
# The ordinary pinch at the transported first cuts

The physical square cut before `w + 1` is the height-one receipt at `w` in the actual closed
words. The cap consumer in `lem:ordinary-zero-pinch` uses that cut in both original readings,
not a cut before `w`. Its affine solve still sees any retained row or column at `w`. Neither
this conversion nor the quadratic conclusion requires a live marked occurrence.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (colPos colPos_cast rowPos rowPos_cast)
open SkewRibbonPeriod.Response (flagI flagC)

/-- The height-one word test is equivalent to a true square cut just after an internal seat. -/
theorem physical_square_cut_after_iff_word_height {D : Diagram}
    (hD : IsConnectedSkew D) {w : ℕ} (hw : w < span D) :
    HasPhysicalSquareCutBefore D (w + 1) ↔ hwd D (w : ℤ) = 1 := by
  constructor
  · intro hcut
    let P := (cellProfile D).2
    let B := profileBetaDiagram P
    have hc : HasSquareCutBefore (rowPos B) (colPos B) (w + 1) := hcut
    have htop : (span D : ℤ) = P.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hD
    rw [hwd_eq_height hD (by omega) (by omega), SkewRibbonPeriod.height_eq_labels hD hw]
    apply SkewRibbonPeriod.height_one_of_cut P (by omega) (by omega)
    intro i
    have hr := rowPos_cast B i
    have hk := colPos_cast B i
    change (rowPos B i : ℤ) = P.xi i.succ - P.zeta (Fin.last _) at hr
    change (colPos B i : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last _) at hk
    rw [P.zeta_last, sub_zero] at hr hk
    constructor
    · intro hi
      have hj := (hc i).mp (by omega)
      omega
    · intro hi
      have hj := (hc i).mpr (by omega)
      omega
  · intro h
    exact nativeCut_of_hwd_pred hD (by omega) (by omega) (by simpa using h)

/-- The actual source chart supplies both inclusive first cuts. Their width is below the
whole original span, so the inclusive coframe product reads only positive physical raws. -/
theorem ordinary_source_marked_square_cuts {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (hf : 2 ≤ ω.period) {A : Diagram} (hA : IsConnectedSkew A) :
    ω.width < span (ω.compose A) ∧
      HasPhysicalSquareCutBefore (ω.compose A) (ω.width + 1) ∧
      HasPhysicalSquareCutBefore (rotate (ω.compose A)) (ω.width + 1) := by
  have hF := hω.1.isConnectedSkew_compose hA
  have hFspan := MarkedInner.span_compose_Z hω.1 hA
  have ha := span_pos hA
  have hp := mul_pos (show (0 : ℤ) < span A by omega) (show (0 : ℤ) < ω.period by omega)
  have hw' : ω.widthZ < (span (ω.compose A) : ℤ) := by omega
  have hw : ω.width < span (ω.compose A) := by
    exact_mod_cast (show (ω.width : ℤ) < (span (ω.compose A) : ℤ) from hw')
  obtain ⟨hl, hr⟩ := marked_source_end_cut_words hω hf hA
  exact ⟨hw, (physical_square_cut_after_iff_word_height hF hw).mpr hl,
    (physical_square_cut_after_iff_word_height (isConnectedSkew_rotate hF)
      (by rwa [span_rotate])).mpr hr⟩

local notation "lowRows[" W "," s "]" => Finset.erase (ordinaryFullRows W) s
local notation "lowCols[" W "]" => Finset.erase (ordinaryFullCols W) 0
local notation "highRows[" W "]" => Finset.erase (ordinaryFullRows W) (span W : ℤ)
local notation "highCols[" W "," t "]" => Finset.erase (ordinaryFullCols W) t

/-- A `lem:ordinary-zero-pinch` consumer at the transported original first cuts. The affine
factors are the actual bounded solves; the conclusion includes the coefficient at `n = w`. -/
theorem ordinary_pinch_of_transported_first_cuts {F H W : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hW : IsConnectedSkew W) (hw : span W < span F)
    (cFl : HasPhysicalSquareCutBefore F (span W + 1))
    (cFr : HasPhysicalSquareCutBefore (rotate F) (span W + 1))
    (cHl : HasPhysicalSquareCutBefore H (span W + 1))
    (cHr : HasPhysicalSquareCutBefore (rotate H) (span W + 1))
    {s t : ℤ} (hs : s ∈ flagI W) (ht : t ∈ flagC W) (hnon : ¬ OrdinaryZeroSpans W s t)
    (labels : OrdinarySourceCapLabels F W s t)
    (lo : Matrix lowCols[W] lowRows[W,s] (markedCapLowerField (span W)))
    (hi : Matrix highCols[W,t] highRows[W] (markedCapLowerField (span W)))
    (hlo : lo * ordinaryCapMatrix (markedCapLowerRaw (span W)) lowRows[W,s] lowCols[W] = 1)
    (hhi : hi * ordinaryCapMatrix (markedCapLowerRaw (span W)) highRows[W] highCols[W,t] = 1)
    (α : markedCapLowerField (span W)) :
    ∀ n ≤ span W,
      (directedMarkedCapSlope F (span W) * directedMarkedCapSlope (rotate F) (span W)).coeff n =
        0 ∧
      (directedMarkedCapSlope H (span W) * directedMarkedCapSlope (rotate H) (span W)).coeff n =
        0 := by
  have hspan := span_eq_of_cellSchur_eq hF hH hwhole
  have hwr : span W < span (rotate F) := by rwa [span_rotate]
  have hwH : span W < span H := by rwa [← hspan]
  have hwHr : span W < span (rotate H) := by rwa [span_rotate]
  exact actual_nonspanning_quadratic_of_original_whole hF hH hwhole hW hw
    ((physical_square_cut_after_iff_word_height hF hw).mp cFl)
    ((physical_square_cut_after_iff_word_height (isConnectedSkew_rotate hF) hwr).mp cFr)
    ((physical_square_cut_after_iff_word_height hH hwH).mp cHl)
    ((physical_square_cut_after_iff_word_height (isConnectedSkew_rotate hH) hwHr).mp cHr)
    hs ht hnon labels lo hi hlo hhi α

/-- The exact `a14cut:paired` handoff in the physical field. Only the paired product of
the unchanged wholes is imported; the mate's cap factors are never compared individually. -/
def FirstMarkedCutTransport (F H : Diagram) (w : ℕ) : Prop :=
  HasPhysicalSquareCutBefore F (w + 1) →
  HasPhysicalSquareCutBefore (rotate F) (w + 1) →
  (∀ k < w + 1,
    (cellPhysicalCoframe (rotate H) * cellPhysicalCoframe H).coeff k =
    (cellPhysicalCoframe (rotate F) * cellPhysicalCoframe F).coeff k) →
  HasPhysicalSquareCutBefore H (w + 1) ∧ HasPhysicalSquareCutBefore (rotate H) (w + 1)

/-- Given the paired square-cut transport at the inclusive marked width, a legal source
composition and its original whole equality suffice for the cut and product stages of
`lem:ordinary-zero-pinch`. The literal source cap labels and their lower inverses are the
remaining source inputs. -/
theorem ordinary_pinch_of_source_compose {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (hf : 2 ≤ ω.period) {A H : Diagram} (hA : IsConnectedSkew A)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose A) = cellSchur H)
    (transport : FirstMarkedCutTransport (ω.compose A) H ω.width)
    {s t : ℤ} (hs : s ∈ flagI ω.W) (ht : t ∈ flagC ω.W)
    (hnon : ¬ OrdinaryZeroSpans ω.W s t)
    (labels : OrdinarySourceCapLabels (ω.compose A) ω.W s t)
    (lo : Matrix lowCols[ω.W] lowRows[ω.W,s] (markedCapLowerField ω.width))
    (hi : Matrix highCols[ω.W,t] highRows[ω.W] (markedCapLowerField ω.width))
    (hlo : lo * ordinaryCapMatrix (markedCapLowerRaw ω.width) lowRows[ω.W,s] lowCols[ω.W] = 1)
    (hhi : hi * ordinaryCapMatrix (markedCapLowerRaw ω.width) highRows[ω.W] highCols[ω.W,t] = 1)
    (α : markedCapLowerField ω.width) :
    ∀ n ≤ ω.width,
      (directedMarkedCapSlope (ω.compose A) ω.width *
        directedMarkedCapSlope (rotate (ω.compose A)) ω.width).coeff n = 0 ∧
      (directedMarkedCapSlope H ω.width * directedMarkedCapSlope (rotate H) ω.width).coeff n =
        0 := by
  have hF := hω.1.isConnectedSkew_compose hA
  obtain ⟨hw, cF, cFr⟩ := ordinary_source_marked_square_cuts hω hf hA
  have hp := original_paired_coframe_product_before_cut hF hH hwhole
    (L := ω.width + 1) (by omega)
  obtain ⟨cH, cHr⟩ := transport cF cFr hp
  exact ordinary_pinch_of_transported_first_cuts hF hH hwhole hω.nonemptyMark.2.1 hw
    cF cFr cH cHr hs ht hnon labels lo hi hlo hhi α

end SkewRestorationBash
