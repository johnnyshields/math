-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/TransportBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/TransportBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/TransportBridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Core.BridgeSaturation
import SkewRibbonPeriod.CellCut.Saturation.Core.DegreeBound
import SkewRibbonPeriod.CellCut.Saturation.Transport.TransportCutTop

/-!
# Unit transport on the beads

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:physical-unit-transport`: from the equality of
the degrees `D_t` of the live cuts, the common betas are `L`-periodic on the live window.

A zero-gap edge value is a common beta (`zeroEdge_iff_mem_common`).  Constant degree `D_t` on the
cuts `f < t ≤ g` is constant window count (`card_windowRows`), which is periodicity of the common
betas (`unit_transport_of_constant`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative

open Classical in
/-- The value of a zero-gap edge is a common beta, and conversely. -/
theorem zeroEdge_iff_mem_common {s : ℕ} {X Y : Fin s → ℤ} (hX : StrictAnti X)
    (hlt : ∀ i, Y i < X i) (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j) (v : ℤ) :
    ZeroEdge X Y v ↔ v ∈ commonBetas X Y := by
  unfold ZeroEdge commonBetas
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, k, _, h0, hj⟩
    exact ⟨⟨j, hj⟩, k, by omega⟩
  · rintro ⟨⟨j, hj⟩, i, hi⟩
    have := common_beta_edge X Y hX hlt hH i j (by omega)
    exact ⟨j, i, this.symm, by omega, hj⟩

open Classical in
/-- **Unit transport from equal degrees.**  If the degrees `s - |windowRows t|` of the cuts
`f < t ≤ g` are all equal, the zero-gap edge values are `L`-periodic strictly inside `(f, g)`. -/
theorem zeroEdge_transport {s : ℕ} {X Y : Fin s → ℤ} {L : ℕ} (hL : 1 ≤ L) (hX : StrictAnti X)
    (hlt : ∀ i, Y i < X i) (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j) {f g : ℤ}
    (hconst : ∀ t, f < t → t ≤ g →
      s - (windowRows L X Y t).card = s - (windowRows L X Y (f + 1)).card)
    (hle : ∀ t, (windowRows L X Y t).card ≤ s) (e : ℤ) (hfe : f < e) (heg : e < g) :
    ZeroEdge X Y e ↔ ZeroEdge X Y (e + L) := by
  have hc : ∀ t, f < t → t ≤ g →
      windowCount (commonBetas X Y) L t = windowCount (commonBetas X Y) L (f + 1) := by
    intro t h1 h2
    rw [← card_windowRows L X Y t hX hlt hH, ← card_windowRows L X Y (f + 1) hX hlt hH]
    have := hconst t h1 h2
    have := hle t; have := hle (f + 1)
    omega
  have := unit_transport_of_constant (commonBetas X Y) hL (f := f) (g := g) hc e hfe heg
  rw [zeroEdge_iff_mem_common hX hlt hH, zeroEdge_iff_mem_common hX hlt hH]
  rw [add_comm e L]
  exact this.symm

end SkewRibbonPeriod
