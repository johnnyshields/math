/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/Assembly.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Windows.Lemma

/-!
# The assembly of `lem:windows` from its three blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, proof): "Apply `eq:borders` to each large prime ... Their supports give the actual
directed windows by the coframe coordinates."

The proof of the second clause has three blocks, each a statement about one large interval `Y` of
the mate `H`:

* `Matching Y`: the borders of `Y` and of its matched source have the same multiset of reduced
  monics modulo the selected prime, and the openings of `Y` lie on the pitch grid (`eq:borders`);
* `Chain Y`: the directed end inputs of the children of `Y` are those of its parent end, by the
  division chain along the borders (matched borders have equal end-input products modulo the prime);
* `Inputs Y`: the products of the two directed end inputs of `Y` agree with those of the source
  modulo the prime through degree `p - 1`.

`WindowsBlocks` records the three implications and the matching itself; `windows_of_blocks` is the
second clause of `lem:windows` from it, and `lem_windows_of_blocks` is the whole lemma.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Words

/-- **The blocks of the proof of the second clause of `lem:windows`.**  `Matching`, `Chain` and
`Inputs` are the three stages for one large interval; the fields are the implications between them
and the final step from the inputs to the windows by the coframe coordinates. -/
structure WindowsBlocks (p : ℕ) (H : Diagram) (large : Set Diagram)
    (Matching Chain Inputs : Diagram → Prop) : Prop where
  matching : ∀ Y ∈ large, Matching Y
  chain_of_matching : ∀ Y ∈ large, Matching Y → Chain Y
  inputs_of_chain : ∀ Y ∈ large, Chain Y → Inputs Y
  windows_of_inputs : ∀ Y ∈ large, Inputs Y → WindowsAgree p Y H

variable {p : ℕ} {H : Diagram} {large : Set Diagram} {Matching Chain Inputs : Diagram → Prop}

/-- **The second clause of `lem:windows`**: the first and last `p`-diagonal windows of every large
interval agree with those of `H`. -/
theorem windows_of_blocks (B : WindowsBlocks p H large Matching Chain Inputs) :
    ∀ Y ∈ large, WindowsAgree p Y H := fun Y hY =>
  B.windows_of_inputs Y hY (B.inputs_of_chain Y hY (B.chain_of_matching Y hY (B.matching Y hY)))

/-- **`lem:windows`** from its blocks: the large intervals open on the pitch grid and close at phase
`w` (`hgrid`, the first clause), their windows agree with those of `H`, and the inners are
translates of one diagram. -/
theorem lem_windows_of_blocks {w : ℕ} (hw : w < p)
    (B : WindowsBlocks p H large Matching Chain Inputs)
    (hgrid : ∀ Y ∈ large, OpensOnGridClosesAtPhase p w H Y) (inner : Diagram → Diagram)
    (hin : ∀ Y ∈ large, IsConnectedSkew (inner Y) ∧ span (inner Y) = p + w ∧
      WindowsAgree p (inner Y) Y) :
    (∀ Y ∈ large, OpensOnGridClosesAtPhase p w H Y) ∧ (∀ Y ∈ large, WindowsAgree p Y H) ∧
      ∀ Y₁ ∈ large, ∀ Y₂ ∈ large, ∃ u, inner Y₂ = translate u (inner Y₁) :=
  ⟨hgrid, windows_of_blocks B, fun _ h₁ _ h₂ =>
    windows_inner_unique hw inner (windows_of_blocks B) hin h₁ h₂⟩

end SkewRestorationClock.Windows
