/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionSumsSwap.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionSumsEr

/-!
# The common initial sums when the source ends have the end windows of the half-turned mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:two-frames`): "the common initial sums".

`hsum_unequal` assumes the boards of the source ends `ω_L ∘ D_L`, `ω_L ∘ D_R` and of the child's
mark `ω_K ∘ A_K` all have the end windows of the mate board `P`.  For a Schur mate that is the
half-turn of the source (`H = rotate F`; the `N = 20` source has block-`0` lists `({2},{0,1})`
against `({2},{0,2})` for its half-turn) the source ends have the end windows of `P.rotate` while
the child's mark `ω_K` has those of `P`.  `hsum_swapped` proves the same identity then: apply
`hsum_unequal` to `P.rotate` with the marks `ω_K^*` and the outer `A_K^*`, so that the child of the
rotated read is the forward strip of `ω_K`, and exchange the two summands.  Its hypotheses are
`LowEnds` of the three boards against `P.rotate`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

set_option maxHeartbeats 4000000

/-- **The common initial sums with the source ends matched to the half-turned mate.** -/
theorem hsum_swapped {p n : ℕ} {P : Profile n} {ωL ωK ωE ωR : MarkedInner}
    {DL DR AK AE AR : Diagram} (hωL : ωL.IsLegal) (hpL : ωL.period = p) (hf : 2 ≤ p)
    (hωK : ωK.IsLegal) (hpK : ωK.period = p) (hDL : IsConnectedSkew DL)
    (hDR : IsConnectedSkew DR) (hAK : IsConnectedSkew AK) (hE : ωE = ωK.rotate)
    (hAE : AE = rotate AK) (hR : ωR = ωL.rotate) (hAR : AR = rotate DR)
    (hwK : ωE.width = ωL.width) (hwR : ωR.width = ωL.width) (hwK' : ωK.width = ωL.width)
    (hlL : LowEnds (Finset.univ.image (Prof.properCol P.rotate))
      (Finset.univ.image (Prof.properRow P.rotate)) ωL p DL)
    (hlR : LowEnds (Finset.univ.image (Prof.properCol P.rotate))
      (Finset.univ.image (Prof.properRow P.rotate)) ωL p DR)
    (hlK : LowEnds (Finset.univ.image (Prof.properCol P.rotate))
      (Finset.univ.image (Prof.properRow P.rotate)) ωK.rotate p (rotate AK)) :
    castMat hwK (neutralHeadTurn ωE AE p 0) + castMat hwK (neutralHead ωE AE p 0) =
      neutralHead ωL DL p 0 + castMat hwR (neutralHead ωR AR p 0) := by
  subst hE hAE hR hAR
  have hωK' : ωK.rotate.IsLegal := MarkedInner.isLegal_rotate hωK
  have hpK' : ωK.rotate.period = p := (MarkedInner.period_rotate _).trans hpK
  have hwK'' : ωK.rotate.width = ωL.width := (MarkedInner.width_rotate _).trans hwK'
  have h := hsum_unequal (P := P.rotate) (ωL := ωL) (ωK := ωK.rotate) (ωE := ωK.rotate.rotate)
    (ωR := ωL.rotate) (DL := DL) (DR := DR) (AK := rotate AK) (AE := rotate (rotate AK))
    (AR := rotate DR) hωL hpL hf hωK' hpK' hDL hDR (SkewGluing.isConnectedSkew_rotate hAK) rfl rfl
    rfl rfl (by rw [MarkedInner.width_rotate]; exact hwK'') hwR hwK'' hlL hlR hlK
  unfold neutralHead neutralHeadTurn at h
  unfold neutralHead neutralHeadTurn
  simp only [Nat.zero_mul] at h ⊢
  rw [castMat_blk, castMat_blk, castMat_blk] at h
  rw [castMat_blk, castMat_blk, castMat_blk]
  rw [MarkedInner.rotate_rotate, SkewGluing.rotate_rotate] at h
  rw [blk_zero_antiT_rotate_compose hωK hAK (ωL.width)]
  rw [blk_zero_rotate_compose hωK hAK (ωL.width)]
  exact (add_comm _ _).trans h

end SkewRestorationClock.Grid
