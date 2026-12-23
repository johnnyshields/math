/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Ribbon.CapSuffix

/-!
# A neutral head with a cut keeps the initial flags beyond the cut

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`eq:cap-table`, `eq:suffix`): "At `a > 0` the weak height increases by one on `[0, a)`
only."  If the neutral head `N` has weak height `0` at a position `k ≥ 1` (a cut after the first
component), the alteration point `a` of `Alt I N a` lies before `k`, and the flags of `I` and `N`
agree from `k` on.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing

theorem alt_lt_of_hAt_zero {I N : Flags} {a k : ℕ} (halt : Alt I N a) (hk : 1 ≤ k)
    (hI : 0 ≤ hAt I k) (hN : hAt N k = 0) :
    a < k ∧ ∀ j, k ≤ j → (j ∈ N.1 ↔ j ∈ I.1) ∧ (j ∈ N.2 ↔ j ∈ I.2) := by
  have h := halt.1 k
  have hak : a < k := by
    by_contra hn
    rw [if_pos ⟨hk, not_lt.mp hn⟩] at h
    omega
  exact ⟨hak, fun j hj => halt.2 j (by omega)⟩

end SkewRestorationClock.Ribbon
