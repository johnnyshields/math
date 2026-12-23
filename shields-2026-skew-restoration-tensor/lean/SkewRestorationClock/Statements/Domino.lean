/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Statements/Domino.lean (statement of the domino test)
import SkewRestorationClock.Statements.Headline
import SkewRestorationClock.Cyclic.Generation

/-!
# The domino test as generation of the lift cycle

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`, `eq:generate`).

`DominoTestData.passes_iff_closure`: a domino comparison passes the test exactly when one of the
two upper Fourier supports is empty or the active positive row shifts, as residues modulo `p`,
generate the lift cycle `q ℤ / p ℤ` as a subgroup of `ℤ/pℤ`.

Sorry-free.
-/

namespace SkewRestorationClock

open Classical in
/-- **The generation test, gcd form and subgroup form.**  For `q ∣ p`, the test `eq:generate` is the
statement that the active positive row shifts generate `q ℤ / p ℤ` in `ℤ/pℤ`. -/
theorem DominoTestData.passes_iff_closure {K : Type*} [Zero K] {p : ℕ} (hp : p ≠ 0)
    (d : DominoTestData K) (hq : d.q ∣ p) :
    d.Passes p ↔ d.upperSupportEmpty ∨
      AddSubgroup.closure (((↑) : ℕ → ZMod p) ''
        (((Finset.Ioo 0 p).filter fun x => d.θ x ≠ 0 : Finset ℕ) : Set ℕ)) =
        AddSubgroup.zmultiples (d.q : ZMod p) := by
  unfold DominoTestData.Passes
  rw [closure_eq_zmultiples_iff hp hq]

end SkewRestorationClock
