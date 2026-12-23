/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteTurn

/-!
# The two ends of the paths of an original, in the form of the consumer

For the forward whole `F` of the ordinary grid, with the readings of its two actual caps, the
first window of the padded normalized whole is `I R` and the last is `Z R - C R`; the same for the
half-turn with `R'`.  The cap inverse of each reading is its zero reference minus the initial
correction, and the terminal correction of each is the frame turn of the initial correction of the
other.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Ends

variable {w : ℕ}

/-- **The ends of the four paths of the two-cap energy.** -/
theorem live_site_ends {F : Diagram} (hF : IsConnectedSkew F) {N M p : ℕ}
    (hw : 0 < w) (hNF : span F = N + 1) (hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (grid : OrdinaryRibbonGridCuts F M p w) (grid' : OrdinaryRibbonGridCuts (rotate F) M p w)
    (A : OneTailActualCap F w) (A' : OneTailActualCap (rotate F) w)
    (c : HasPhysicalSquareCutBefore F (w + 1)) (c' : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (α : markedCapLowerField w)
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hcapa : Ra.cap = A.physicalBoard) (hcapb : Rb.cap = A'.physicalBoard)
    (hgaugea : Ra.gauge = ordinaryMarkedCapUnit F w c)
    (hgaugeb : Rb.gauge = ordinaryMarkedCapUnit (rotate F) w c')
    (hLeft : Ra.left = Rb.center) (hLeftOpp : Rb.left = Ra.center)
    (hL : ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse)
    (hZ : ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse)
    (hL' : ordinaryCapTurn Ra.live.physicalInverse = Rb.live.physicalInverse)
    (hZ' : ordinaryCapTurn Ra.zero.physicalInverse = Rb.zero.physicalInverse)
    (hquad : ∀ n ≤ w, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0)
    (hquad' : ∀ n ≤ w, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0) :
    let R := Ra.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    let R' := Rb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    let e : Fin (w + 1) → CohField := Pi.single 0 1
    let eW : Fin (w + 1) → CohField := Pi.single (Fin.last w) 1
    let ρ := coframeRow w ((R.gauge : PowerSeries CohField) * (R'.gauge : PowerSeries CohField))
    let Z (B : OrdinaryBalancedReading (physicalRawMatrix (w + 1)) (positiveRawEmbedding
      (ordinaryBalancedRaw w α))) := B.normalized B.zero.physicalInverse
    let I (B : OrdinaryBalancedReading (physicalRawMatrix (w + 1)) (positiveRawEmbedding
      (ordinaryBalancedRaw w α))) := B.normalized B.cap.physicalInverse
    let Ac (B : OrdinaryBalancedReading (physicalRawMatrix (w + 1)) (positiveRawEmbedding
      (ordinaryBalancedRaw w α))) := Matrix.vecMulVec e (e ᵥ* Z B)
    let Cc (B : OrdinaryBalancedReading (physicalRawMatrix (w + 1)) (positiveRawEmbedding
      (ordinaryBalancedRaw w α))) := Matrix.vecMulVec (Z B *ᵥ eW) ρ
    let ψ := ordinaryCapFrameTurn R.gauge R'.gauge
    (padPath (paddedWholeCoframeCap (cellProfile F).2 hTop).normalized p (w + 1) 0 = I R ∧
      padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hTop)).normalized p (w + 1) 0 = I R') ∧
    (padPath (paddedWholeCoframeCap (cellProfile F).2 hTop).normalized p (w + 1) M =
        Z R - Cc R ∧
      padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hTop)).normalized p (w + 1) M =
        Z R' - Cc R') ∧
    (I R = Z R - Ac R ∧ I R' = Z R' - Ac R') ∧
    (Cc R = ψ (Ac R') ∧ Cc R' = ψ (Ac R)) := by
  intro R R' e eW ρ Z I Ac Cc ψ
  obtain ⟨hIR, hIR', hC, hC', hψ, hψ'⟩ := mapped_reading_turn_correction hw Ra Rb hLeft hLeftOpp hL
    hZ hL' hZ' hquad hquad'
  have h0 := live_site_first_window_reading hF hNF hTop hN hp hM grid A c α Ra hcapa hgaugea
  have h0' := live_site_first_window_reading_turned hF hNF hTop hN hp hM grid' A' c' α Rb hcapb
    hgaugeb
  have hl := live_site_last_window hF hNF hTop hN hp hM grid grid' A' c c' α Ra Rb hcapb hgaugea
    hgaugeb
  have hl' := live_site_last_window_turned hF hNF hTop hN hp hM grid grid' A c c' α Ra Rb hcapa
    hgaugea hgaugeb
  refine ⟨⟨h0, h0'⟩, ⟨?_, ?_⟩, ⟨hIR, hIR'⟩, ⟨hC, hC'⟩⟩
  · rw [hl, hIR', reading_frame_turn_sub, hψ, ← hC]
  · rw [hl', hIR, reading_frame_turn_sub, hψ', ← hC']

end Ends

end SkewRestorationBash
