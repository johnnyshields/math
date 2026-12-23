-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/LineBits.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/LineBits.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/LineBits.lean (dependency closure of the cell admission)
import SkewGluing.Coding.Words
import SkewGluing.Lines.Rows

/-!
# The boundary words of a line

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `lem:phase-confinement`: "substitute the actual line bits `0, 0`
or `1, 1`").

A connected skew row has both boundary words zero at the positions `1, …, N - 1`, and a connected
skew column has both equal to one.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing

theorem diagRows_row {D : Diagram} {r : ℤ} (hr : ∀ x ∈ D, x.1 = r) {k : ℤ}
    (hk : k ∈ contents D) : diagRows D k = {r} := by
  unfold diagRows
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨x, ⟨hx, -⟩, rfl⟩; exact hr x hx
  · rintro rfl
    obtain ⟨x, hx, hxk⟩ := Finset.mem_image.mp hk
    exact ⟨x, ⟨hx, hxk⟩, hr x hx⟩

theorem diagRows_col {D : Diagram} {c : ℤ} (hc : ∀ x ∈ D, x.2 = c) {k : ℤ}
    (hk : k ∈ contents D) : diagRows D k = {c - k} := by
  unfold diagRows
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨x, ⟨hx, hxk⟩, rfl⟩
    have := hc x hx
    unfold content at hxk
    omega
  · rintro rfl
    obtain ⟨x, hx, hxk⟩ := Finset.mem_image.mp hk
    have := hc x hx
    unfold content at hxk
    exact ⟨x, ⟨hx, hxk⟩, by omega⟩

theorem diagLo_of_singleton {D : Diagram} {k y : ℤ} (h : diagRows D k = {y}) : diagLo D k = y := by
  unfold diagLo
  have hne : (diagRows D k).Nonempty := by rw [h]; exact Finset.singleton_nonempty _
  rw [dif_pos hne]; simp [h]

theorem diagHi_of_singleton {D : Diagram} {k y : ℤ} (h : diagRows D k = {y}) : diagHi D k = y := by
  unfold diagHi
  have hne : (diagRows D k).Nonempty := by rw [h]; exact Finset.singleton_nonempty _
  rw [dif_pos hne]; simp [h]

theorem wordA_row {D : Diagram} (hD : IsConnectedSkew D) (hrow : IsRowDiagram D) {j : ℤ}
    (h1 : 1 ≤ j) (h2 : j < (span D : ℤ)) : wordA D j = 0 ∧ wordB D j = 0 := by
  obtain ⟨r, hr⟩ := hrow
  have hc : ∀ {k : ℤ}, k ∈ contents D ↔ minContent D ≤ k ∧ k ≤ maxContent D :=
    fun {k} => (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff (k := k)
  have hsp := span_eq_of_isConnectedSkew hD
  have m1 : minContent D + j - 1 ∈ contents D := hc.mpr ⟨by omega, by omega⟩
  have m2 : minContent D + j ∈ contents D := hc.mpr ⟨by omega, by omega⟩
  unfold wordA wordB bitA bitB
  rw [diagLo_of_singleton (diagRows_row hr m1), diagLo_of_singleton (diagRows_row hr m2),
    diagHi_of_singleton (diagRows_row hr m1), diagHi_of_singleton (diagRows_row hr m2)]
  simp

theorem wordA_col {D : Diagram} (hD : IsConnectedSkew D) (hcol : IsColumnDiagram D) {j : ℤ}
    (h1 : 1 ≤ j) (h2 : j < (span D : ℤ)) : wordA D j = 1 ∧ wordB D j = 1 := by
  obtain ⟨r, hr⟩ := hcol
  have hc : ∀ {k : ℤ}, k ∈ contents D ↔ minContent D ≤ k ∧ k ≤ maxContent D :=
    fun {k} => (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff (k := k)
  have hsp := span_eq_of_isConnectedSkew hD
  have m1 : minContent D + j - 1 ∈ contents D := hc.mpr ⟨by omega, by omega⟩
  have m2 : minContent D + j ∈ contents D := hc.mpr ⟨by omega, by omega⟩
  unfold wordA wordB bitA bitB
  rw [diagLo_of_singleton (diagRows_col hr m1), diagLo_of_singleton (diagRows_col hr m2),
    diagHi_of_singleton (diagRows_col hr m1), diagHi_of_singleton (diagRows_col hr m2)]
  constructor <;> ring

end SkewRibbonPeriod.Response
