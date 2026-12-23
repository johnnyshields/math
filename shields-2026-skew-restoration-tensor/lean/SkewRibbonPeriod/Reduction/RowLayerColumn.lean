-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RowLayerColumn.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RowLayerColumn.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RowLayerColumn.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RowLayer
import SkewRibbonPeriod.Reduction.ColumnProfile

/-!
# A column outer against a row-line action

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:line-entry`, `prop:coprime-exit`, `prop:whole-structure`): at a terminal
line alternative read both natives as row-line actions.  A column outer of length `M ≥ 2` gives `M`
rows of length `P + v` and gaps `v`; equal row and gap multisets then force the other row period
to divide `P`.

`row_layer_column_dvd`: if `ω_{P,v} ∘ D` and `ω_{Q,t} ∘ D'` have equal Schur functions, `D` a column
of at least two cells, then `Q ∣ P`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem row_layer_column_dvd {ω ω' : MarkedInner} {s s' : RowShift} {u u' : ℤ × ℤ}
    (h : ω.IsRowMark s u) (h' : ω'.IsRowMark s' u') {D D' : Diagram}
    (hD : IsConnectedSkew D) (hcol : IsColumnDiagram D) (hD2 : 2 ≤ D.card)
    (hD' : IsConnectedSkew D')
    (hs : cellSchur (ω.compose D) = cellSchur (ω'.compose D')) : s'.q ∣ s.q := by
  obtain ⟨n, P, hP, hr, hg, hcard⟩ := column_profile hD hcol
  obtain ⟨n', P', hP'⟩ : ∃ (n' : ℕ) (P' : Profile n'), cellProfile D' = ⟨n', P'⟩ :=
    ⟨_, (cellProfile D').2, rfl⟩
  obtain ⟨hn, hrow, hgap⟩ := rowLayer_eq h h' hD hD' hs hP hP'
  subst hn
  have hgap' := hgap rfl rfl
  simp only at hgap'
  have hn1 : 1 ≤ n := by omega
  have i0 : Fin (n + 1) := 0
  have j0 : Fin n := ⟨0, by omega⟩
  -- a row of `P'`
  have e1 : s'.q * P'.r 0 + s'.w ∈ (P.rowMultiset.map fun x => s.q * x + s.w) := by
    rw [hrow]
    exact Multiset.mem_map.mpr ⟨P'.r 0, Profile.mem_rowMultiset.mpr ⟨0, rfl⟩, rfl⟩
  obtain ⟨x, hx, hxe⟩ := Multiset.mem_map.mp e1
  obtain ⟨i, rfl⟩ := Profile.mem_rowMultiset.mp hx
  have e2 : s'.q * P'.g j0 + s'.w ∈ (P.gapMultiset.map fun x => s.q * x + s.w) := by
    rw [hgap']
    exact Multiset.mem_map.mpr ⟨P'.g j0, Profile.mem_gapMultiset.mpr ⟨j0, rfl⟩, rfl⟩
  obtain ⟨y, hy, hye⟩ := Multiset.mem_map.mp e2
  obtain ⟨j, rfl⟩ := Profile.mem_gapMultiset.mp hy
  rw [hr i] at hxe
  rw [hg j] at hye
  -- s.q + s.w = q' r + w' and s.w = q' g + w'
  have h1 : s.q = s'.q * P'.r 0 - s'.q * P'.g j0 := by omega
  rw [h1]
  exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)

end SkewRibbonPeriod
