-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/Endpoints.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.CellCut.Saturation.Transport.LiveVertices

/-!
# The blind endpoints of the vertex sum

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), "Creation-gated vertex saturation" (the endpoints
`t = 0` and `t = d_0` of `eq:vertex-mask`) and the nonvanishing of the central vertex in "The
original unit records and simultaneous cut signs".

The segment contribution at position `p ∈ [0, d]` of a ribbon of area `L + d` is nonzero exactly
at the live positions: it is a ribbon polynomial of top coefficient one, except at the two zero
endpoints (`p = 0` with `L ∈ C`, `p = d` with `d ∈ C`), where it vanishes.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

theorem ribQ_ne_zero (C : Finset ℕ) {d : ℕ} (hd : 1 ≤ d) : ribQ C d ≠ 0 := by
  intro h
  have := coeff_ribQ_top C hd
  rw [h, MvPolynomial.coeff_zero] at this
  exact zero_ne_one this

/-- The segment contribution is nonzero exactly at the live positions. -/
theorem vertexW_ne_zero_iff {L : ℕ} (hL : 1 ≤ L) (C : Finset ℕ) (h0 : 0 ∉ C) {d : ℕ}
    (hd : 1 ≤ d) {p : ℕ} (hp : p ≤ d) :
    vertexW C L p (L + d) ≠ 0 ↔ VLive C L d p := by
  rw [vertexW_live hL C h0 hd hp]
  by_cases h : VLive C L d p
  · simp [h, ribQ_ne_zero _ hd]
  · simp [h]

/-- The blind endpoints: the segment at `p = 0` vanishes when `L ∈ C`. -/
theorem vertexW_zero_blind {L : ℕ} (hL : 1 ≤ L) (C : Finset ℕ) (h0 : 0 ∉ C) {d : ℕ}
    (hd : 1 ≤ d) (hLC : L ∈ C) : vertexW C L 0 (L + d) = 0 := by
  rw [vertexW_live hL C h0 hd (Nat.zero_le _)]
  simp [VLive, hLC]

/-- The blind endpoints: the segment at `p = d` vanishes when `d ∈ C`. -/
theorem vertexW_top_blind {L : ℕ} (hL : 1 ≤ L) (C : Finset ℕ) (h0 : 0 ∉ C) {d : ℕ}
    (hd : 1 ≤ d) (hdC : d ∈ C) : vertexW C L d (L + d) = 0 := by
  rw [vertexW_live hL C h0 hd le_rfl]
  simp [VLive, hdC]

end SkewRibbonPeriod
