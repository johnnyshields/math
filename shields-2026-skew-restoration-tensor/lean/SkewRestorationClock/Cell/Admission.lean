/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Admission.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Words.AdmitTest

/-!
# The conclusion of `prop:admission` and its reduction to the support inclusion

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:admit-test`, `prop:admission`): "This inclusion suffices for a legal mark of
pitch `p` on `K`" and "`Lemma admit-test` constructs the mark".

For a cell `K` (connected, span `p + w`, `0 < w < p`, private singletons `H_K(w) = H_K(p-1) = 1`)
the conclusion of `prop:admission` is `AdmitsLegalMark p w K`: a legal mark of pitch `p` and width
`w` whose inner is a translate of `K`.  `TerminalInInitial p w K` is the support inclusion of
`lem:admit-test`: the actual terminal support pair is contained in the initial pair.
`admitsLegalMark_of_inclusion` is the second sentence of `lem:admit-test` (`Words.admit_test`).

Every case of the proof of `prop:admission` ends in `TerminalInInitial`: the one-start case by
`eq:cell-blocks` (`one_start_plus` in `Cell.OneStart`), two starts by `lem:two-starts`
(`lem_two_starts` in `Cell.Statements`), two free first heads by `lem:free-stop` and the pole
arguments of `lem:unique-end`, `lem:tied`.  The passage from the operator condition
`π Δ_+|_{R_0} = 0` to `TerminalInInitial` is `Cell.AdmitProfile`; none of the reductions in the case
of two free first heads is formalized.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Words

/-- **The support inclusion of `lem:admit-test`**: the terminal support pair of `K` (at the phase
`p + r`) is contained in the initial pair (at the phase `r`), for `r ≤ w`. -/
def TerminalInInitial (p w : ℕ) (K : Diagram) : Prop :=
  ∀ ℓ r, r ≤ w → support (wordX K) (wordY K) ℓ (p + r) = 1 → support (wordX K) (wordY K) ℓ r = 1

/-- **The conclusion of `prop:admission`**: `K` is, up to translation, the inner of a legal mark of
pitch `p` and width `w`. -/
def AdmitsLegalMark (p w : ℕ) (K : Diagram) : Prop :=
  ∃ ω : MarkedInner, ω.IsLegal ∧ ω.period = p ∧ ω.width = w ∧ ∃ u, ω.E = translate u K

/-- **`lem:admit-test`, second sentence.**  The support inclusion on a cell with its private
singletons gives a legal mark. -/
theorem admitsLegalMark_of_inclusion {p w : ℕ} {K : Diagram} (hK : IsConnectedSkew K)
    (hp : 2 ≤ p) (hw : w < p) (hspan : span K = p + w) (hHw : heightB K w = 1)
    (hHp : heightB K (p - 1) = 1) (hincl : TerminalInInitial p w K) : AdmitsLegalMark p w K :=
  admit_test hK hp hw hspan hHw hHp hincl

end SkewRestorationClock.Cell
