/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.HeadsInitBlock
import SkewRestorationClock.Strip.WordsTurn

/-!
# Boards with the same end windows have the same initial block and the same `W` through degree `w`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`): "the mate has the ends of the strip".

`unitU_low_eq_of_winSel`: the series `U` of two boards with the same first-window selection (and
cuts at `w + 1`) agree through degree `w`.  `W_low_eq_of_endsAgree`: when also the
last-window selections agree (the first-window selections of the turns), the series `W = H U U'`
agree through degree `w`; `initBlock_eq_of_endsAgree`: the initial principal projection blocks
agree.  The half-turn case is the same statement with the second board replaced by its turn.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

/-- **The series `U` of two boards with the same first window agree through degree `w`.** -/
theorem unitU_low_eq_of_winSel {m w : ℕ}
    {L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))}
    (h₁ : IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁)
    (h₂ : IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂)
    (hw : 0 + (w + 1) ≤ m + 1) (hc₁ : IsCut L₁ (0 + (w + 1))) (hc₂ : IsCut L₂ (0 + (w + 1)))
    (hC : winSel 0 w hw C₁ = winSel 0 w hw C₂) (hI : winSel 0 w hw I₁ = winSel 0 w hw I₂) :
    ∀ n ≤ w, coeff n (unitU m L₁ jtSeries) = coeff n (unitU m L₂ jtSeries) := by
  have c0 : ∀ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField, IsCut L 0 :=
    fun _ _ _ hk _ => absurd hk (Nat.not_lt_zero _)
  have hb₁ := isPaddedInverse_blk h₁ hw (c0 L₁) hc₁
  have hb₂ := isPaddedInverse_blk h₂ hw (c0 L₂) hc₂
  have hb₂' : IsPaddedInverse (mulMat w jtSeries) (blk L₂ 0 0 (w + 1)) (winSel 0 w hw C₁)
      (winSel 0 w hw I₁) := by
    rw [hC, hI]; exact hb₂
  have hbl : blk L₁ 0 0 (w + 1) = blk L₂ 0 0 (w + 1) := hb₁.unique hb₂'
  intro n hn
  rw [unitU_blk_agree (H := jtSeries) L₁ (w := w) (by omega) (by simpa using hc₁) n hn,
    unitU_blk_agree (H := jtSeries) L₂ (w := w) (by omega) (by simpa using hc₂) n hn, hbl]

/-- **`W = H U U'` of two boards with the same end windows agree through degree `w`.**  The
selections of `antiT L` in the first window are the reflections of those of `L` in the last
window. -/
theorem W_low_eq_of_endsAgree {m w : ℕ}
    {L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))}
    (h₁ : IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁)
    (h₂ : IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂)
    (h0₁ : (0 : Fin (m + 1)) ∉ C₁) (h0₂ : (0 : Fin (m + 1)) ∉ C₂)
    (hl₁ : Fin.last m ∉ I₁) (hl₂ : Fin.last m ∉ I₂)
    (hw : 0 + (w + 1) ≤ m + 1)
    (hc₁ : IsCut L₁ (0 + (w + 1))) (hc₂ : IsCut L₂ (0 + (w + 1)))
    (hc₁' : IsCut (antiT L₁) (0 + (w + 1))) (hc₂' : IsCut (antiT L₂) (0 + (w + 1)))
    (hC : winSel 0 w hw C₁ = winSel 0 w hw C₂) (hI : winSel 0 w hw I₁ = winSel 0 w hw I₂)
    (hC' : winSel 0 w hw (I₁.map Fin.revPerm.toEmbedding) =
      winSel 0 w hw (I₂.map Fin.revPerm.toEmbedding))
    (hI' : winSel 0 w hw (C₁.map Fin.revPerm.toEmbedding) =
      winSel 0 w hw (C₂.map Fin.revPerm.toEmbedding)) :
    ∀ n ≤ w, coeff n (jtSeries * unitU m L₁ jtSeries * unitU m (antiT L₁) jtSeries) =
      coeff n (jtSeries * unitU m L₂ jtSeries * unitU m (antiT L₂) jtSeries) := by
  obtain ⟨h₁', h0₁', -⟩ := board_antiT h₁ h0₁ hl₁
  obtain ⟨h₂', h0₂', -⟩ := board_antiT h₂ h0₂ hl₂
  have e1 := unitU_low_eq_of_winSel h₁ h₂ hw hc₁ hc₂ hC hI
  have e2 := unitU_low_eq_of_winSel h₁' h₂' hw hc₁' hc₂' hC' hI'
  exact SkewRestorationClock.Strip.coeff_mul_low_eq
    (SkewRestorationClock.Strip.coeff_mul_low_eq (fun _ _ => rfl) e1) e2

/-- **The initial principal projection blocks of two boards with the same first window agree.** -/
theorem initBlock_eq_of_endsAgree {m w : ℕ}
    {L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))}
    (h₁ : IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁)
    (h₂ : IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂)
    (h0₁ : (0 : Fin (m + 1)) ∉ C₁) (h0₂ : (0 : Fin (m + 1)) ∉ C₂)
    (hw : 0 + (w + 1) ≤ m + 1) (hc₁ : IsCut L₁ (0 + (w + 1))) (hc₂ : IsCut L₂ (0 + (w + 1)))
    (hC : winSel 0 w hw C₁ = winSel 0 w hw C₂) (hI : winSel 0 w hw I₁ = winSel 0 w hw I₂) :
    blk (projOp m L₁ jtSeries) 0 0 (w + 1) = blk (projOp m L₂ jtSeries) 0 0 (w + 1) :=
  blk_projOp_zero_eq_of_winSel h₁ h₂ h0₁ h0₂ hw hc₁ hc₂ hC hI

end SkewRestorationClock.Domino
