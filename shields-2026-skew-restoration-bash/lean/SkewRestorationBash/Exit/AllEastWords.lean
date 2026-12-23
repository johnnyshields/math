/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastLink

/-!
# The all-east cap words and pin words, with their dependence on the stationarity explicit

Items 2 to 4 of the all-east exit (`AllEastWordsInput`) are the content of
`rs:interior-cap-separation` (\(M\ge3\), \(c\le d\)), the corresponding section for \(d<c\), and
`rs:symmetric-pivot` (\(M=2\), \(c\le d\)).  The paper derives them from the stationarity of the
earlier sections, and the dependence is of two kinds, both quoted from the text:

* the private stationarity of the mate (item 1, `AllEastPrivateInput`): "By
  \cref{subsec:private-suffix-e31}'s vanishing of the changes at and above \(d\), the whole matrix
  \(E\) has upper ceiling \(d-1\)" (`rs:symmetric-pivot`);
* the stationarity of the interior marked windows (`AllEastMarkedStationary`): "Use the already
  literal actual stationary \(Z_\sigma\) on all internal marked windows and the two true physical
  initial proper caps \(I_\sigma\)" (`rs:interior-cap-separation`).  This is the "Return the
  complete interior marked boards" paragraph of `subsec:private-suffix-e31`.  It is **not** part of
  `AllEastPrivateInput`, which concerns the private words only.

Here the dependence is an explicit hypothesis of each item, so the order of the paper is visible in
the statements.  `AllEastWordsOfStationary` is the item with both stationarities supplied; the three
cases are assembled in `allEast_lowerHH_exit_of_stationary`.

**Open:** the three word statements themselves (`AllEastWordsOfStationary` for the three conditions),
the interior marked stationarity, and item 1 (`AllEastBias`, whose exclusion half is lane 5's
product-birth pipeline).  Intermediate form, not the delivered closer.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

/-- **The stationarity of the interior marked windows of the mate** (`Z_σ`): in each directed
reading the marked band at every interior pin has the same entries on and above the diagonal.  The
adjacent changes are strictly lower triangular, and the common board `Z_σ` is read off the upper and
diagonal inverse support, so full equality of the bands is not asserted. -/
def AllEastMarkedStationary : Prop :=
  ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
    ∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1) (σ : Bool) (j k : ℕ),
      0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y

/-- **Items 2 to 4 with the stationarities supplied.**  The cap words and pin words, for the
entrances whose terminal start \(c\), terminal span \(d=w-c\) and grid count \(M\) satisfy
`cond c d M`, given the private stationarity and the stationarity of the interior marked windows
of the mate. -/
def AllEastWordsOfStationary (cond : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
    ∀ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
      cond c.val (χ.ω.width - c.val) (span χ.D) →
      OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width →
      (∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1) (σ : Bool) (j k : ℕ),
        0 < j → j < span χ.D → 0 < k → k < span χ.D →
        ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
            oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y) →
      AllEastChartWords H χ

/-- The words follow from the stationarities and the item. -/
theorem allEastWordsInput_of_stationary (hPriv : AllEastPrivateInput)
    (hMark : AllEastMarkedStationary) {cond : ℕ → ℕ → ℕ → Prop}
    (h : AllEastWordsOfStationary cond) : AllEastWordsInput cond :=
  fun H χ s₀ N hE c hcR hcond =>
    h H χ s₀ N hE c hcR hcond (hPriv H χ s₀ N hE) (fun hH hNH => hMark H χ s₀ N hE hH hNH)

/-- **The lower-only HH all-east exit, with the order of the paper explicit.**  The three word
items are stated over the private stationarity (item 1) and the stationarity of the interior marked
windows. -/
theorem allEast_lowerHH_exit_of_stationary (hPriv : AllEastPrivateInput)
    (hMark : AllEastMarkedStationary)
    (h2 : AllEastWordsOfStationary AllEastInterior)
    (h3 : AllEastWordsOfStationary AllEastLargeStart)
    (h4 : AllEastWordsOfStationary AllEastTwoGrids) :
    RibbonOrdinaryOneTailAllEastLowerHHExit :=
  allEast_lowerHH_exit_of_items hPriv (allEastWordsInput_of_stationary hPriv hMark h2)
    (allEastWordsInput_of_stationary hPriv hMark h3)
    (allEastWordsInput_of_stationary hPriv hMark h4)

/-- **Item 1 and the whole all-east exit, from the outer-stride bias.**  Item 1 from
`AllEastBias` and the exclusion (`allEastPrivateInput_of_bias`), the rest as above.
Superseded: `allEast_lowerHH_exit_unconditional`. -/
theorem allEast_lowerHH_exit_of_bias (hB : AllEastBias)
    (hExcl : ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
      ∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1)
        (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
        (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
      BalancedGradientExcluded χ.ω χ.D H hH hNH
        (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q))
    (hMark : AllEastMarkedStationary)
    (h2 : AllEastWordsOfStationary AllEastInterior)
    (h3 : AllEastWordsOfStationary AllEastLargeStart)
    (h4 : AllEastWordsOfStationary AllEastTwoGrids) :
    RibbonOrdinaryOneTailAllEastLowerHHExit :=
  allEast_lowerHH_exit_of_stationary (allEastPrivateInput_of_bias hB hExcl) hMark h2 h3 h4

end SkewRestorationBash
