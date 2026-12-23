/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteEnds
import SkewRestorationBash.Exit.ReadingsCap

/-!
# The first window of an original, for any reading whose cap and gauge are those of the actual cap

A reading over the physical raw matrix whose cap board is the physical board of the actual cap and
whose gauge is the marked cap unit of the cut has, after the positive raw embedding, the first
stride window of the padded normalized whole as its normalized cap inverse.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Cap

variable {w : ℕ}

/-- **The first stride window of the padded whole is the normalized cap inverse of the reading.**
For the forward whole `F` of the ordinary grid, with its actual cap `A` and the reading built from
`A`, the window at stride position `0` of the padded normalized whole equals
`R.normalized R.cap.physicalInverse`, that is `I` of the two-cap energy. -/
theorem live_site_first_window_reading {F : Diagram} (hF : IsConnectedSkew F) {N M p : ℕ}
    (hNF : span F = N + 1) (hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (grid : OrdinaryRibbonGridCuts F M p w)
    (A : OneTailActualCap F w) (c : HasPhysicalSquareCutBefore F (w + 1))
    (α : markedCapLowerField w)
    (Ra : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hcap : Ra.cap = A.physicalBoard) (hgauge : Ra.gauge = ordinaryMarkedCapUnit F w c) :
    let R := Ra.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    padPath (paddedWholeCoframeCap (cellProfile F).2 hTop).normalized p (w + 1) 0 =
      R.normalized R.cap.physicalInverse := by
  intro R
  have hmp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have h0 : 0 * p + (w + 1) ≤ N + 1 := by omega
  have hn : R.normalized R.cap.physicalInverse =
      (liveCapNormalized A.physicalBoard.inverse A.no_zero).map
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField) := by
    rw [OrdinaryBalancedReading.mapBy_cap_normalized]
    congr 1
    unfold OrdinaryBalancedReading.normalized
    rw [hcap, hgauge, reference_cap_normalized]
  rw [hn]
  have hmap := ordinary_one_tail_actual_cap_window_map (oneTailOriginalRead F hF hNF false) hN hp hM
    grid A
  have hb := padWin_eq_band_false hF hNF hTop (p := p) (w := w) (j := 0) h0
  have hpad : padPath (paddedWholeCoframeCap (cellProfile F).2 hTop).normalized p (w + 1) 0 =
      padWin (paddedWholeCoframeCap (cellProfile F).2 hTop).normalized (0 * p) w := rfl
  exact (hpad.trans hb).trans hmap.symm

/-- **The first stride window of the padded whole of the half-turn is the normalized cap inverse of the reading.**
For the forward whole `F` of the ordinary grid, with its actual cap `A` and the reading built from
`A`, the window at stride position `0` of the padded normalized whole equals
`R.normalized R.cap.physicalInverse`, that is `I` of the two-cap energy. -/
theorem live_site_first_window_reading_turned {F : Diagram} (hF : IsConnectedSkew F) {N M p : ℕ}
    (hNF : span F = N + 1) (hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (grid : OrdinaryRibbonGridCuts (rotate F) M p w)
    (A : OneTailActualCap (rotate F) w) (c : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (α : markedCapLowerField w)
    (Ra : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hcap : Ra.cap = A.physicalBoard) (hgauge : Ra.gauge = ordinaryMarkedCapUnit (rotate F) w c) :
    let R := Ra.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hTop)).normalized p (w + 1) 0 =
      R.normalized R.cap.physicalInverse := by
  intro R
  have hmp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have h0 : 0 * p + (w + 1) ≤ N + 1 := by omega
  have hn : R.normalized R.cap.physicalInverse =
      (liveCapNormalized A.physicalBoard.inverse A.no_zero).map
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField) := by
    rw [OrdinaryBalancedReading.mapBy_cap_normalized]
    congr 1
    unfold OrdinaryBalancedReading.normalized
    rw [hcap, hgauge, reference_cap_normalized]
  rw [hn]
  have hmap := ordinary_one_tail_actual_cap_window_map (oneTailOriginalRead F hF hNF true) hN hp hM
    grid A
  have hb := padWin_eq_band_true hF hNF hTop (p := p) (w := w) (j := 0) h0
  have hpad : padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hTop)).normalized p (w + 1) 0 =
      padWin (paddedWholeCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hTop)).normalized (0 * p) w := rfl
  exact (hpad.trans hb).trans hmap.symm

end Cap

end SkewRestorationBash
