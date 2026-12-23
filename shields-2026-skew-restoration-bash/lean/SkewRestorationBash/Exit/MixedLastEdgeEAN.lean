/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedFirstEdgePair
import SkewRestorationBash.Exit.OneTailLastEdgeEAN

/-!
# The last-edge equation of the mixed source

On the last grid edge \(M-1\to M\) the indicators of the forward reading are the indicators of the
half-turned reading at the reflected corners, which are those of its first edge.  The first-edge
equation (`mixed_first_edge_ean`) and the paired first-edge bits (`mixed_first_edge_pair`) give the
last-edge equation by `last_edge_of_first`, which does not depend on the attachment case.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The last-edge equation of the mixed source.** -/
theorem mixed_last_edge_ean {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (d : ℕ) (hd0 : 0 < d) (hdw : d < χ.ω.width)
    (hstat : ∀ j, j ≤ span χ.D → ∀ a b : Fin (χ.ω.width + 1), a.val + d < b.val →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width a b =
        padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat)
          χ.ω.width a b) :
    ∀ (r y : Fin (χ.ω.width + 1) → CohField),
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r) →
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y) →
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) →
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) →
      (∀ b : Fin (χ.ω.width + 1), d < b.val → r b = 0) →
      (∀ b : Fin (χ.ω.width + 1), d < b.val → y b = 0) →
      ∀ (U : Diagram) (hU : IsConnectedSkew U),
        MixedOwnerSpec (χ := χ) hNH hH hHTop d U hU (r ⟨d, by omega⟩) (y ⟨d, by omega⟩) →
        ∑ i : Fin (χ.ω.width + 1),
            (edgeBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
              (span χ.D - 1) (cellSchur U) i.val) ^ 2 =
          (2 * seatBit (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
              (1 * χ.ω.period.toNat + d) (cellSchur U) - 1) *
            ∑ i : Fin (χ.ω.width + 1),
              edgeBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
                (span χ.D - 1) (cellSchur U) i.val := by
  classical
  intro r y hrS hyS hr0 hy0 hrsupp hysupp U hU hspec
  have heq := mixed_first_edge_ean hχ hW hI hF hNF hFTop hH hs hNH hHTop d hd0 hdw hstat
    r y hrS hyS hr0 hy0 hrsupp hysupp U hU hspec
  have hpair := mixed_first_edge_pair hχ hW hI hF hNF hFTop hH hs hNH hHTop d hd0 hdw hstat
    r y hrS hyS hr0 hy0 hrsupp hysupp U hU hspec
  obtain ⟨hM, hw, hwp, hFspan, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hRt : (oneTailOriginalRead H hH hNH true).diagram =
      rotate (oneTailOriginalRead H hH hNH false).diagram := by
    simp [oneTailOriginalRead]
  exact last_edge_of_first (oneTailOriginalRead H hH hNH false) (oneTailOriginalRead H hH hNH true)
    (cellSchur U) hRt (by simpa [oneTailOriginalRead] using hH)
    (by simpa [oneTailOriginalRead] using hNH) hN hM hwp hd0 hdw heq hpair

end SkewRestorationBash
