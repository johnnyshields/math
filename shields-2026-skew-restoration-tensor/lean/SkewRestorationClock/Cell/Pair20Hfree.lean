/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20Hfree.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.Pair20Paired
import SkewRestorationClock.Cell.CopyPrime

/-!
# `hfree` at the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`eq:free-first`).

`pair_hfree`: on `ker ρ_W`, with `W` the series of the proper board of the mate, the principal
blocks of the projection `P` of that board at the first internal head `3` and at the terminal window
`18` act alike.  It is `freeFirst_at_of_border_data` (the read `σ = 1`) for the border data of
`pair_freeFirst_E'` at the letter `S = 5`, with `hlift` from `hlift_of_profileOcc` and the terminal
head identified with the block at `18` by `pairG_T_plus`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

/-- **`hfree` at the pair.** -/
theorem pair_hfree : ∀ x, rhoRow 2 pairW ⬝ᵥ x = 0 →
    Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        3 3 (2 + 1) *ᵥ x =
      Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        18 18 (2 + 1) *ᵥ x := by
  obtain ⟨hf, -, hd, -, -⟩ := pair_basic pairSchur
  obtain ⟨O₁, -⟩ := pairSrc_profileOcc
  obtain ⟨O₂, i, hi, hai⟩ := pairMate_profileOcc
  obtain ⟨K, CY, IY, hK⟩ := pairG_childBoard_exists O₂ O₂.r_pos
  have hS : 3 ≤ (((5 : ℕ).toPNat' : ℕ+) : ℕ) := by decide
  have hdata := pair_freeFirst_E' hS O₁ O₂ ⟨i, hi, hai⟩ hK (pair_hpaired hK)
  have hlift := hlift_of_profileOcc hf O₂ (by norm_num) hd
  have hfree := freeFirst_at_of_border_data hf pairW_const hlift (pairE K (pair_hpaired hK)) _ 1
    hdata
  obtain ⟨hT1, -⟩ := pairE_T hK (pair_hpaired hK)
  intro x hx
  have := hfree x hx
  rw [hT1, ← pairG_T_plus O₂ O₂.r_pos hK] at this
  exact this

end SkewRestorationClock.Cell
