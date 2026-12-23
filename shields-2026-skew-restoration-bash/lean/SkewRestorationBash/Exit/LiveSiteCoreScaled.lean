/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteCore

/-!
# The balanced consumer with a free correction scalar

`live_site_upper_zero` writes the live-site correction as `χ⁻¹` times a rank-one tensor, where `χ`
is the raw evaluation at the pole.  Only the nonvanishing of that scalar enters, so the same
consumer holds for any scalar `c`, by rescaling the free function `ε`.  A spanning zero board has
live and zero corners that differ by a scalar other than `χ⁻¹`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Core

variable {w : ℕ}

section Upper

variable {n : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)

/-- **The balanced consumer with a free correction scalar `c`.** -/
theorem live_site_upper_zero_scaled {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) {M p : ℕ}
    (hNF : span F = n + 1) (hNH : span H = n + 1)
    (hFTop : (cellProfile F).2.xi 0 = Top) (hHTop : (cellProfile H).2.xi 0 = Top)
    (hN : n + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M) (hw0 : 0 < w)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (cF0 : HasPhysicalSquareCutBefore F (w + 1))
    (cFr0 : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (cH0 : HasPhysicalSquareCutBefore H (w + 1))
    (cHr0 : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (AF : OneTailActualCap F w) (AFr : OneTailActualCap (rotate F) w)
    (AH : OneTailActualCap H w) (AHr : OneTailActualCap (rotate H) w)
    {α : markedCapLowerField w}
    (Sa Sb Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hSa : Sa.cap = AF.physicalBoard) (hSb : Sb.cap = AFr.physicalBoard)
    (hRa : Ra.cap = AH.physicalBoard) (hRb : Rb.cap = AHr.physicalBoard)
    (hSag : Sa.gauge = ordinaryMarkedCapUnit F w cF0)
    (hSbg : Sb.gauge = ordinaryMarkedCapUnit (rotate F) w cFr0)
    (hRag : Ra.gauge = ordinaryMarkedCapUnit H w cH0)
    (hRbg : Rb.gauge = ordinaryMarkedCapUnit (rotate H) w cHr0)
    (hSP : ReadingPairData Sa Sb) (hRP : ReadingPairData Ra Rb)
    (hconv : ∀ m ≤ w,
      Shields.convCoeff
        (wholeCreationCoefficients (cellProfile F).2 (oneTailOriginalRead F hF hNF false).top)
        (wholeCreationCoefficients (cellProfile (rotate F)).2
          (oneTailOriginalRead F hF hNF true).top) m =
      Shields.convCoeff
        (wholeCreationCoefficients (cellProfile H).2 (oneTailOriginalRead H hH hNH false).top)
        (wholeCreationCoefficients (cellProfile (rotate H)).2
          (oneTailOriginalRead H hH hNH true).top) m)
    (c : CohField) (ε : ℕ → CohField) (he0 : ε 0 = 0) (heM : ε M = 0)
    (hSrc : ∀ j, 0 < j → j < M →
      padPath (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized p (w + 1) j =
          (lsMapped Sa).normalized (lsMapped Sa).zero.physicalInverse -
            ε j • (c •
              Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
                (coframeRow w (((lsMapped Sa).gauge : PowerSeries CohField) *
                  ((lsMapped Sb).gauge : PowerSeries CohField)))) ∧
        padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
            ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized p (w + 1) j =
          (lsMapped Sb).normalized (lsMapped Sb).zero.physicalInverse -
            ε j • (c •
              Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
                (coframeRow w (((lsMapped Sa).gauge : PowerSeries CohField) *
                  ((lsMapped Sb).gauge : PowerSeries CohField)))))
    (hz : (lsMapped Ra).normalized (lsMapped Ra).zero.physicalInverse +
        (lsMapped Rb).normalized (lsMapped Rb).zero.physicalInverse =
      (lsMapped Sa).normalized (lsMapped Sa).zero.physicalInverse +
        (lsMapped Sb).normalized (lsMapped Sb).zero.physicalInverse)
    (hcor : ∀ j, 0 < j → j < M →
      padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) j 0
          (Fin.last w) =
        (lsMapped Ra).normalized (lsMapped Ra).zero.physicalInverse 0 (Fin.last w) -
          ε j * c)
    (hEdge : ∀ (q : Fin (w + 1)) j, j < M →
      let edge (Q : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) CohField) :=
        pathEdge (ordinaryStrideShift CohField (w + 1) q.val)
          (balancedMarkedMultiplier (padPath Q p (w + 1) 1 *ᵥ Pi.single q 1))
          (padPath Q p (w + 1) j) (padPath Q p (w + 1) (j + 1))
      edge (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized +
        edge (paddedWholeCoframeCap (cellProfile H).2.rotate
          ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized =
      edge (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized +
        edge (paddedWholeCoframeCap (cellProfile F).2.rotate
          ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized)
    (hSelf : ∀ (v : ℕ) (_hv : v ≤ w) (ρ : CohField) j, j ≤ M →
      let T := ordinaryStrideShift CohField (w + 1) v -
        ρ • ordinaryStrideShift CohField (w + 1) w
      tracePair T T (padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) j)
          (padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) j) +
        tracePair T T (padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
            ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized p (w + 1) j)
          (padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
            ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized p (w + 1) j) =
      tracePair T T (padPath (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized p (w + 1) j)
          (padPath (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized p (w + 1) j) +
        tracePair T T (padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
            ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized p (w + 1) j)
          (padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
            ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized p (w + 1) j)) :
    (∀ j, 0 < j → j < M →
      padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
          ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized p (w + 1) j =
        (lsMapped Rb).normalized (lsMapped Rb).zero.physicalInverse -
          (padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) j -
            (lsMapped Ra).normalized (lsMapped Ra).zero.physicalInverse +
            ε j • (c •
              Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
                (coframeRow w (((lsMapped Ra).gauge : PowerSeries CohField) *
                  ((lsMapped Rb).gauge : PowerSeries CohField))))) -
          ε j • (c •
            Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
              (coframeRow w (((lsMapped Ra).gauge : PowerSeries CohField) *
                ((lsMapped Rb).gauge : PowerSeries CohField))))) ∧
    ∀ j ≤ M, ∀ x y : Fin (w + 1), x ≤ y →
      (if 0 < j ∧ j < M then
        padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) j -
          (lsMapped Ra).normalized (lsMapped Ra).zero.physicalInverse +
          ε j • (c •
            Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
              (coframeRow w (((lsMapped Ra).gauge : PowerSeries CohField) *
                ((lsMapped Rb).gauge : PowerSeries CohField))))
      else 0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) x y = 0 := by
  classical
  have hχ : positiveRawEmbedding (ordinaryBalancedRaw w α) ≠ 0 := balancedRaw_embed_ne_zero hw0 α
  have key : ∀ (e : CohField) (V : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      (e * (c * positiveRawEmbedding (ordinaryBalancedRaw w α))) •
        ((positiveRawEmbedding (ordinaryBalancedRaw w α))⁻¹ • V) = e • (c • V) := by
    intro e V
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
  have key2 : ∀ e : CohField, e * (c * positiveRawEmbedding (ordinaryBalancedRaw w α)) *
      (positiveRawEmbedding (ordinaryBalancedRaw w α))⁻¹ = e * c := by
    intro e; field_simp
  have h := live_site_upper_zero hF hH hs hNF hNH hFTop hHTop hN hp hM hw0 cF cFr cH cHr cF0 cFr0
    cH0 cHr0 AF AFr AH AHr Sa Sb Ra Rb hSa hSb hRa hRb hSag hSbg hRag hRbg hSP hRP hconv
    (fun j => ε j * (c * positiveRawEmbedding (ordinaryBalancedRaw w α)))
    (by simp [he0]) (by simp [heM])
    (by simpa only [key] using hSrc) hz (by simpa only [key2] using hcor) hEdge hSelf
  simpa only [key] using h

end Upper

end Core

end SkewRestorationBash
