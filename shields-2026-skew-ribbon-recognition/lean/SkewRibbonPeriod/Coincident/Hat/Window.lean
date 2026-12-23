-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Hat/Window.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Hat.Interval

/-!
# The full hat is the finite-window hat

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:hat-dual`), and the definition of the hatted mark in the legality
conditions of "Legal marks and composition" (`eq` after (IV)).

The hatted mark `Ŵ₁` of the paper is a subset of the bi-infinite union `𝐄 = ⋃_k (E + k v)`.  For
a legal nonempty mark the full hat of the lower copy lies on the diagonals of the copy, where
`𝐄` consists of the two copies `E` and `E - v` only, so it equals the finite set
`hatMarkWindow ω`.  The hypothesis `FullSpanHat ω` of `lem:hat-dual` is therefore a hypothesis on
the hatted mark of the paper.

Sorry-free.
-/

namespace SkewRibbonPeriod.Coincident.Hat

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner}

/-- On the diagonals of the marked copy, `𝐄` consists of the copies `E` and `E - v`. -/
theorem mem_periodicUnion_iff (h : ω.IsLegalNonempty) {z : ℤ × ℤ}
    (hz1 : minContent ω.E ≤ content z) (hz2 : content z ≤ minContent ω.E + ω.widthZ - 1) :
    z ∈ ω.periodicUnion ↔ z ∈ ω.windowCells := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  have hb := h.nonemptyMark.content_bounds h.isConnectedSkew_E
  unfold windowCells
  simp only [Finset.mem_union, mem_translate]
  constructor
  · rintro ⟨k, hk⟩
    have h1 := hb.2 _ hk
    rw [content_sub, content_smul] at h1
    have hp : content ω.v = ω.period := rfl
    have e : (ω.width : ℤ) = ω.widthZ := rfl
    rw [hp] at h1
    have hper := periodic_index (c0 := minContent ω.E) (q := ω.period) (w := ω.widthZ)
      (yc := content z) (j := k) (by omega) hq hz1 hz2 (by omega) (by omega)
    have : k = 0 ∨ k = -1 := by omega
    rcases this with rfl | rfl
    · left; simpa using hk
    · right; simpa using hk
  · rintro (hz | hz)
    · exact ⟨0, by simpa using hz⟩
    · exact ⟨-1, by simpa using hz⟩

/-- The hatted mark of the lower copy is the finite window hat. -/
theorem hatMark_eq_window (h : ω.IsLegalNonempty) :
    ω.hatMark ω.W = ↑(hatMarkWindow ω) := by
  have hb := h.nonemptyMark.content_bounds h.isConnectedSkew_E
  have e : (ω.width : ℤ) = ω.widthZ := rfl
  ext y
  unfold hatMark hatMarkWindow
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.coe_union, Finset.coe_filter]
  constructor
  · rintro (⟨hy1, hy2⟩ | ⟨hy1, hy2⟩)
    · have := hb.1 _ hy2
      rw [content_eCell_add] at this
      exact Or.inl ⟨(mem_periodicUnion_iff h this.1 (by omega)).mp hy1, hy2⟩
    · have := hb.1 _ hy1
      have h2 := content_eCell_add y
      exact Or.inr ⟨hy1, (mem_periodicUnion_iff h (by rw [h2]; omega)
        (by rw [h2]; omega)).mp hy2⟩
  · rintro (⟨hy1, hy2⟩ | ⟨hy1, hy2⟩)
    · have := hb.1 _ hy2
      rw [content_eCell_add] at this
      exact Or.inl ⟨(mem_periodicUnion_iff h this.1 (by omega)).mpr hy1, hy2⟩
    · have := hb.1 _ hy1
      have h2 := content_eCell_add y
      exact Or.inr ⟨hy1, (mem_periodicUnion_iff h (by rw [h2]; omega)
        (by rw [h2]; omega)).mpr hy2⟩

end SkewRibbonPeriod.Coincident.Hat
