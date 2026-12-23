/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymChain

/-!
# Bits read from the top corners of the marked bands

The bit of a reading at an interior pin is whether the top corner of its marked band is occupied.
The original top inventory says the mate's corner pair is the source's, in the same or the
opposite order, so the mate's corner bits match the source's corner bits.  What this does not
supply is the identification of the source's corner bits with `ordinarySourceLiveBit` and the
value of an occupied corner; those are stated as propositions.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- The bit of a reading at the pin `k`: the top corner of its marked band is occupied. -/
noncomputable def cornerBit {N : ℕ} (D : NoTailRead N) (p w k : ℕ) : Bool :=
  open Classical in decide (oneTailBand D p w k 0 (Fin.last w) ≠ 0)

/-- The corner bits of the two readings of a diagram. -/
noncomputable def readingCornerBits {N : ℕ} (read : Bool → NoTailRead N) (p w : ℕ) :
    Bool → ℕ → Bool :=
  fun σ k => cornerBit (read σ) p w k

/-- The mate's corner bits match the source's at every interior pin. -/
theorem ordinary_cornerBits_match {F H : Diagram} {N M p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hw : 0 < w)
    (hp : w < p)
    (cf : OrdinaryRibbonGridCuts F M p w) (cfr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (ch : OrdinaryRibbonGridCuts H M p w) (chr : OrdinaryRibbonGridCuts (rotate H) M p w) :
    OrdinaryBitPairsMatch M (readingCornerBits (oneTailOriginalRead H hH hNH) p w)
      (readingCornerBits (oneTailOriginalRead F hF hNF) p w) := by
  intro k hk hkM
  have h := ordinary_one_tail_original_top_inventory hF hH hs hNF hNH hN hw hp cf cfr ch chr hk hkM
  dsimp only at h
  unfold readingCornerBits cornerBit
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    intro σ
    cases σ <;> simp only [h0, h1]
  · right
    intro σ
    cases σ <;> simp only [h0, h1, Bool.not_false, Bool.not_true]

/-- The source's corner bits are its coarse-step bits. -/
def SourceCornerBitsAreLive (F : Diagram) (D : Diagram) (hF : IsConnectedSkew F) {N : ℕ}
    (hNF : span F = N + 1) (p w M : ℕ) : Prop :=
  ∀ σ k, 0 < k → k < M →
    readingCornerBits (oneTailOriginalRead F hF hNF) p w σ k = sourceBits D σ k

end SkewRestorationBash
