/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinRotateChain.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinSettingRotate
import SkewRestorationClock.Windows.BordersWinUAgreeCell
import SkewRestorationClock.Windows.BordersWinPhase

/-!
# The chain of the half-turn

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "read it also in reverse".

`Setting.rotate_parentCuts`: the cuts of the half-turned setting are those of the setting
(`Bal` at `p` of the mate and of its half-turn exchanged, the last gap `p ≤ a_1`).
`Setting.rotate_inputsC_of_ends`: `InputsC` of the half-turned setting from its `ParentCuts` and
`SourceEnds`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **`ParentCuts` of the half-turned setting from those of the setting.** -/
theorem rotate_parentCuts (h : S.ParentCuts) : S.rotate.ParentCuts := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hm := S.matchingC
  refine ⟨h1, ?_, h4, ?_, ?_⟩
  · change p ≤ Prof.span P₂.rotate
    rw [Domino.span_rotate_eq]; exact h2
  · change Bal (profRows P₂.rotate.rotate) (profCols P₂.rotate.rotate) p
    rw [Profile.rotate_rotate]; exact h3
  · change p ≤ Prof.span P₂.rotate - (S.O₂.rotE (S.O₂.r - 1))
    obtain ⟨c, hc⟩ := S.opens_on_grid hm (k := 1) S.O₂.r_pos
    have hpos : 0 < S.O₂.a 1 := S.O₂.flags.cols_pos _ (S.O₂.flags.a_mem (i := 0) S.O₂.r_pos).1
    have hr := S.O₂.r_pos
    have hp := S.hp
    have e : S.O₂.r - (S.O₂.r - 1) = 1 := by omega
    unfold ProfileOcc.rotE
    rw [e, Domino.span_rotate_eq]
    have hle := S.O₂.a_le_span (j := 1) (by omega)
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0] at hc; omega
      · exact h0
    have : p ≤ S.O₂.a 1 := by rw [hc]; exact Nat.le_mul_of_pos_left p hc1
    omega

/-- **`InputsC` of the half-turned setting** from its `ParentCuts` and `SourceEnds`. -/
theorem rotate_inputsC_of_ends (h : S.rotate.ParentCuts) (hends : S.rotate.SourceEnds) :
    S.rotate.InputsC :=
  S.rotate.inputsC_of_ends h hends

end Setting

end SkewRestorationClock.Windows
