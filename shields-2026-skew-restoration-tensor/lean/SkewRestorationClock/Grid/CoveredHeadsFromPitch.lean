/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredHeadsFromPitch.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.Split
import SkewRestorationClock.Probes.Pitch

/-!
# `NonribbonCoveredHeads` follows from `ThmPitch` with the matched component `Y = H`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The window inclusions at the thin heads»
(`sec:heads`, `lem:windows`).

`CoveredHeadAt H p w M j` asks for a connected diagram `Y` of span `l p + w`, `2 ≤ l`, with at most
two varying residues, whose end heads and whose head at `j - a` have the supports of those of `H`.
It does not require `Y` to differ from `H`: for `Y = H`, `a = 0`, `l = M` the clauses reduce to
`(diagramVariesSet H p).card ≤ 2`.  Hence `ThmPitch` (which asserts that the card is `2`) implies
`NonribbonCoveredHeads` (`nonribbonCoveredHeads_of_thmPitch`), and no mate of a held chart is a
counterexample: the proposition is not false.  It is no easier than the card bound it feeds; the
inductive content of the matched component (`Y` of smaller area, `l p + w < span H`) is not in the
statement.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock

/-- A head of `H` with at most two varying residues is covered by `H` itself. -/
theorem coveredHeadAt_self {H : Diagram} {p w M j : ℕ} (hH : IsConnectedSkew H) (hM : 2 ≤ M)
    (hspan : span H = M * p + w) (hj : j ≤ M) (hv : (Words.diagramVariesSet H p).card ≤ 2) :
    CoveredHeadAt H p w M j :=
  ⟨H, 0, M, Nat.zero_le _, by omega, hH, hM, hspan, hv, rfl, rfl, by simp⟩

/-- **`ThmPitch` implies `NonribbonCoveredHeads`.** -/
theorem nonribbonCoveredHeads_of_thmPitch (h : ThmPitch) : NonribbonCoveredHeads := by
  intro n _ F χ p hχ hF _ _ H hH hS j hj1 hjM _
  obtain ⟨hspanF, -, hM, -, -⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hspH : span H = span χ.D * p + χ.ω.width := by
    rw [← hspanF]; exact span_eq_of_cellSchur_eq hH hFc hS
  exact coveredHeadAt_self hH hM hspH hjM.le (by rw [(h F χ p hχ hF H hH hS).1])

end SkewRestorationClock.Ribbon
