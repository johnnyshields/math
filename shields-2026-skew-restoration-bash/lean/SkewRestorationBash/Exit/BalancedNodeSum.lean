/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHXBuild
import SkewRestorationBash.Exit.RibbonOrdinaryAsymAllocation
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHXBuildZm
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
# Node sums of the two readings against the source

For a mate whose two readings decompose over zero references `Zm σ` with a single signed defect
`X`, a source decomposing over `ZF σ` with the same pole, equal reference sums
`Zm false + Zm true = ZF false + ZF true`, and bit pairs matching those of the source, the paired
band at every interior pin is the source's paired band.  No asymmetry of the source is used.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The algebraic core: the defect cancels in the pair and the pole terms agree by the pair
count. -/
theorem node_pair_sum_algebra {w : ℕ}
    (Hb Fb : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (Zm ZF : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (U X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (bH bF : Bool → Bool)
    (hH : ∀ σ, Hb σ = Zm σ - eloopBit (bH σ) • U + (if σ then -X else X))
    (hF : ∀ σ, Fb σ = ZF σ - eloopBit (bF σ) • U)
    (hsum : Zm false + Zm true = ZF false + ZF true)
    (hcount : eloopBit (bH false) + eloopBit (bH true) = eloopBit (bF false) + eloopBit (bF true)) :
    Hb false + Hb true = Fb false + Fb true := by
  rw [hH false, hH true, hF false, hF true]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  have h : (eloopBit (bH false) + eloopBit (bH true)) • U =
      (eloopBit (bF false) + eloopBit (bF true)) • U := by rw [hcount]
  rw [add_smul, add_smul] at h
  have e1 : Zm false - eloopBit (bH false) • U + X + (Zm true - eloopBit (bH true) • U + -X) =
      (Zm false + Zm true) - (eloopBit (bH false) • U + eloopBit (bH true) • U) := by abel
  have e2 : ZF false - eloopBit (bF false) • U + (ZF true - eloopBit (bF true) • U) =
      (ZF false + ZF true) - (eloopBit (bF false) • U + eloopBit (bF true) • U) := by abel
  rw [e1, e2, hsum, h]

/-- **Node sums of the two readings of a mate against the source, at every interior pin.** -/
theorem balanced_node_pair_sum {F H : Diagram} {N M p w : ℕ} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hNF : span F = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField w) (r : Fin (w + 1) → Polynomial (markedCapLowerField w))
    (ZF Zm : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (bF : Bool → ℕ → Bool) (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hdec : OrdinarySourceBandDecomposition hF hNF M p w (poleTensor α r) ZF bF)
    (hmate : MateDecomposition (M := M) (p := p) hH hNH α r Zm
      (readingCornerBits (oneTailOriginalRead H hH hNH) p w) X)
    (hmatch : OrdinaryBitPairsMatch M (readingCornerBits (oneTailOriginalRead H hH hNH) p w) bF)
    (hsum : ZeroBitPairSum ZF Zm) {k : ℕ} (hk : 0 < k) (hkM : k < M) :
    oneTailBand (oneTailOriginalRead H hH hNH false) p w k +
        oneTailBand (oneTailOriginalRead H hH hNH true) p w k =
      oneTailBand (oneTailOriginalRead F hF hNF false) p w k +
        oneTailBand (oneTailOriginalRead F hF hNF true) p w k :=
  node_pair_sum_algebra _ _ Zm ZF (poleTensor α r) (X k)
    (fun σ => readingCornerBits (oneTailOriginalRead H hH hNH) p w σ k) (fun σ => bF σ k)
    (fun σ => hmate σ k hk hkM) (fun σ => hDecF_of_decomposition hdec σ k hk hkM)
    hsum (hmatch.count k hk hkM)

/-- **The mate decomposition from the paired band comparison.**  The paired band of the mate at each
interior pin is the source's paired band, so the signed defect is the difference of the forward
band from its reference.  This needs no live or zero pin of either reading and no asymmetry. -/
theorem mateDecomposition_of_pair_sum {F H : Diagram} {N M p w : ℕ} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hp : w < p)
    (α : markedCapLowerField w) (r : Fin (w + 1) → Polynomial (markedCapLowerField w))
    (ZF Zm : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (bF : Bool → ℕ → Bool)
    (hdec : OrdinarySourceBandDecomposition hF hNF M p w (poleTensor α r) ZF bF)
    (hmatch : OrdinaryBitPairsMatch M (readingCornerBits (oneTailOriginalRead H hH hNH) p w) bF)
    (hsum : ZeroBitPairSum ZF Zm) :
    ∃ X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      MateDecomposition (M := M) (p := p) hH hNH α r Zm
        (readingCornerBits (oneTailOriginalRead H hH hNH) p w) X := by
  classical
  let bH := readingCornerBits (oneTailOriginalRead H hH hNH) p w
  let U := poleTensor α r
  refine ⟨fun k => oneTailBand (oneTailOriginalRead H hH hNH false) p w k - Zm false +
    eloopBit (bH false k) • U, fun σ k hk hkM => ?_⟩
  have hpair := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hp (j := k) hkM
  have hF' := hDecF_of_decomposition hdec
  have hc := hmatch.count k hk hkM
  have hf := hF' false k hk hkM
  have ht := hF' true k hk hkM
  cases σ
  · simp only [Bool.false_eq_true, ite_false]
    abel
  · simp only [ite_true]
    have h2 : (eloopBit (bH false k) + eloopBit (bH true k)) • U =
        (eloopBit (bF false k) + eloopBit (bF true k)) • U := by rw [hc]
    rw [add_smul, add_smul] at h2
    have hZ : Zm false + Zm true = ZF false + ZF true := hsum
    have e : oneTailBand (oneTailOriginalRead H hH hNH true) p w k =
        (oneTailBand (oneTailOriginalRead F hF hNF false) p w k +
          oneTailBand (oneTailOriginalRead F hF hNF true) p w k) -
          oneTailBand (oneTailOriginalRead H hH hNH false) p w k := by
      rw [← hpair]; abel
    rw [e, hf, ht]
    have : (ZF false - eloopBit (bF false k) • U + (ZF true - eloopBit (bF true k) • U)) =
        (Zm false + Zm true) - (eloopBit (bH false k) • U + eloopBit (bH true k) • U) := by
      rw [hZ, h2]; abel
    rw [this]
    abel

/-- The mate decomposition of `mateDecomposition_of_pair_sum`, with the signed defect vanishing
wherever the forward band already has the native form `Zm - bit • pole`. -/
theorem mateDecomposition_live_of_pair_sum {F H : Diagram} {N M p w : ℕ} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hp : w < p)
    (α : markedCapLowerField w) (r : Fin (w + 1) → Polynomial (markedCapLowerField w))
    (ZF Zm : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (bF : Bool → ℕ → Bool)
    (hdec : OrdinarySourceBandDecomposition hF hNF M p w (poleTensor α r) ZF bF)
    (hmatch : OrdinaryBitPairsMatch M (readingCornerBits (oneTailOriginalRead H hH hNH) p w) bF)
    (hsum : ZeroBitPairSum ZF Zm) :
    ∃ X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      MateDecomposition (M := M) (p := p) hH hNH α r Zm
        (readingCornerBits (oneTailOriginalRead H hH hNH) p w) X ∧
      ∀ k, 0 < k → k < M →
        oneTailBand (oneTailOriginalRead H hH hNH false) p w k =
          Zm false - eloopBit (readingCornerBits (oneTailOriginalRead H hH hNH) p w false k) •
            poleTensor α r → X k = 0 := by
  classical
  let bH := readingCornerBits (oneTailOriginalRead H hH hNH) p w
  let U := poleTensor α r
  refine ⟨fun k => oneTailBand (oneTailOriginalRead H hH hNH false) p w k - Zm false +
    eloopBit (bH false k) • U, ?_, ?_⟩
  · intro σ k hk hkM
    have hpair := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hp (j := k) hkM
    have hF' := hDecF_of_decomposition hdec
    have hc := hmatch.count k hk hkM
    have hf := hF' false k hk hkM
    have ht := hF' true k hk hkM
    cases σ
    · simp only [Bool.false_eq_true, ite_false]
      abel
    · simp only [ite_true]
      have h2 : (eloopBit (bH false k) + eloopBit (bH true k)) • U =
          (eloopBit (bF false k) + eloopBit (bF true k)) • U := by rw [hc]
      rw [add_smul, add_smul] at h2
      have hZ : Zm false + Zm true = ZF false + ZF true := hsum
      have e : oneTailBand (oneTailOriginalRead H hH hNH true) p w k =
          (oneTailBand (oneTailOriginalRead F hF hNF false) p w k +
            oneTailBand (oneTailOriginalRead F hF hNF true) p w k) -
            oneTailBand (oneTailOriginalRead H hH hNH false) p w k := by
        rw [← hpair]; abel
      rw [e, hf, ht]
      have : (ZF false - eloopBit (bF false k) • U + (ZF true - eloopBit (bF true k) • U)) =
          (Zm false + Zm true) - (eloopBit (bH false k) • U + eloopBit (bH true k) • U) := by
        rw [hZ, h2]; abel
      rw [this]
      abel
  · intro k _ _ h
    change oneTailBand (oneTailOriginalRead H hH hNH false) p w k - Zm false +
      eloopBit (bH false k) • U = 0
    rw [h]
    abel

end SkewRestorationBash
