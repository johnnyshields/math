/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2RotMate.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Loss
import SkewRestorationClock.Operators.Tied2Cases

/-!
# The flags of the half-turn boards of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`).  `rot_mate_flags`: the flags of an admissible board of the half-turn
`PH.rotate` of the mate are those of the turned board of the mate (the analog of `rot_flags` for the mate with
the cast `hm`), so the colors of the half-turn have the starts of the turned reading of the mate
(`rot_mate_starts`, `rot_mate_starts_turn`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem rot_mate_flags {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF)
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eH : CH ≃ IH) {CH' IH' : Finset (Fin (Prof.span PF.rotate + 1))}
    (hHr : IsPaddedInverse (mulMat (Prof.span PF.rotate) jtSeries)
      ((rotHm PF PH hm) ▸ Prof.properPaddedInverse PH.rotate) CH' IH') (eH' : CH' ≃ IH') :
    boardFlags eH' = boardFlags (turnPair eH) := by
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e3, e4⟩ := padded_sel_unique hH hH0
  subst e3 e4
  have hH2 : IsPaddedInverse (mulMat (Prof.span PF) jtSeries)
      ((SkewRestorationClock.Domino.span_rotate_eq PF) ▸
        ((rotHm PF PH hm) ▸ Prof.properPaddedInverse PH.rotate))
      (IH.map Fin.revPerm.toEmbedding) (CH.map Fin.revPerm.toEmbedding) := by
    rw [rot_mate_cast PF PH hm (rotHm PF PH hm)]
    exact (board_antiT hH h0H0 hlH0).1
  obtain ⟨n1, n2⟩ := natSet_sel_cast (SkewRestorationClock.Domino.span_rotate_eq PF) hHr hH2
  exact Prod.ext n2.symm n1.symm

theorem rot_mate_starts {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF)
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eH : CH ≃ IH) (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {CH' IH' : Finset (Fin (Prof.span PF.rotate + 1))}
    (hHr : IsPaddedInverse (mulMat (Prof.span PF.rotate) jtSeries)
      ((rotHm PF PH hm) ▸ Prof.properPaddedInverse PH.rotate) CH' IH') (eH' : CH' ≃ IH')
    (heH' : ∀ c d : CH', ((c : Fin (Prof.span PF.rotate + 1)) : ℕ) < (d : Fin (Prof.span PF.rotate + 1)) →
      ((eH' c : Fin (Prof.span PF.rotate + 1)) : ℕ) < ((eH' d : Fin (Prof.span PF.rotate + 1)) : ℕ))
    (hwH' : ∀ c : CH', ((c : Fin (Prof.span PF.rotate + 1)) : ℕ) ≤
      ((eH' c : Fin (Prof.span PF.rotate + 1)) : ℕ)) {s : Lambda} (hs : Prime s) :
    startsColor eH' s = startsColor (turnPair eH) s ∧
      startsColor (turnPair eH') s = startsColor eH s := by
  have hf := rot_mate_flags PF PH hS hm hH eH hHr eH'
  refine ⟨startsColor_flags_eq (SkewRestorationClock.Domino.span_rotate_eq PF) heH' hwH'
    (turnPair_mono eH heH) (turnPair_weak eH hwH) hs hf, ?_⟩
  have hf2 : boardFlags (turnPair eH') = boardFlags eH := by
    rw [boardFlags_turn, hf, boardFlags_turn, SkewRestorationClock.Domino.span_rotate_eq PF]
    exact revFlags_revFlags (boardFlags_le eH).1 (boardFlags_le eH).2
  exact startsColor_flags_eq (SkewRestorationClock.Domino.span_rotate_eq PF)
    (turnPair_mono eH' heH') (turnPair_weak eH' hwH') heH hwH hs hf2

end SkewRestorationClock.Operators
