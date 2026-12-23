-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RegroupLegalLine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RegroupLegalLine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RegroupLegalLine.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RegroupLegalAnti
import SkewRibbonPeriod.Reduction.RegroupRow
import SkewGluing.FoldSupplied.HypAnti

/-!
# Legality of the regrouped mark for a connected line

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`): the cell description of a connected row or column `V` of `B`
cells, and the legality of the regrouped mark for it.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem line_data_row {V : Diagram} (hV : IsConnectedSkew V) (hr : IsRowDiagram V) {B : ℕ}
    (hVB : V.card = B) (hB : 0 < B) :
    ∃ x₀ : ℤ × ℤ, (∀ x, x ∈ V ↔ ∃ j : ℕ, j < B ∧ x = x₀ + (0, (j : ℤ))) ∧
      vH V = (0, (B : ℤ)) := by
  obtain ⟨u, hu⟩ := exists_translate_rowCells_of_isRow hV hr
  rw [hVB] at hu
  refine ⟨u, fun x => ?_, ?_⟩
  · rw [hu, mem_translate]
    obtain ⟨a, b⟩ := x
    have e : ((a, b) - u : ℤ × ℤ) = (a - u.1, b - u.2) := rfl
    rw [e, mem_rowCells]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨(b - u.2).toNat, by omega, ?_⟩
      ext <;> simp <;> omega
    · rintro ⟨j, hj, h⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      simp only [Prod.fst_add, Prod.snd_add] at h1 h2
      omega
  · rw [hu, vH_translate]; exact vH_rowCells hB

theorem line_data_col {V : Diagram} (hV : IsConnectedSkew V) (hc : IsColumnDiagram V) {B : ℕ}
    (hVB : V.card = B) (hB : 0 < B) :
    ∃ x₀ : ℤ × ℤ, (∀ x, x ∈ V ↔ ∃ j : ℕ, j < B ∧ x = x₀ + ((j : ℤ), 0)) ∧
      vH V = (1 - (B : ℤ), 1) := by
  have hAT : IsConnectedSkew (antitranspose V) := isConnectedSkew_antitranspose hV
  have hrow : IsRowDiagram (antitranspose V) := by
    obtain ⟨c, hc⟩ := hc
    refine ⟨-c, fun y hy => ?_⟩
    have := hc _ (mem_antitranspose.mp hy)
    omega
  have hcard : (antitranspose V).card = B := by rw [card_antitranspose, hVB]
  obtain ⟨u, hu⟩ := exists_translate_rowCells_of_isRow hAT hrow
  rw [hcard] at hu
  refine ⟨(-u.2 - ((B : ℤ) - 1), -u.1), fun x => ?_, ?_⟩
  · have hx : x ∈ V ↔ atVec x ∈ antitranspose V := by
      rw [mem_antitranspose', atVec_atVec]
    rw [hx, hu, mem_translate]
    obtain ⟨a, b⟩ := x
    have e : (atVec (a, b) - u : ℤ × ℤ) = (-b - u.1, -a - u.2) := rfl
    rw [e, mem_rowCells]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨(B - 1 - (-a - u.2).toNat), by omega, ?_⟩
      ext <;> simp <;> omega
    · rintro ⟨j, hj, h⟩
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at h
      omega
  · have h1 := FoldSupplied.vH_antitranspose hAT
    rw [antitranspose_antitranspose] at h1
    rw [h1, hu, vH_translate, vH_rowCells hB]
    ext <;> simp [atVec, eCell] <;> ring

/-- **`lem:regroup`, legality of the regrouped mark for a connected line.** -/
theorem regroup_isLegal_line {ω : MarkedInner} {V : Diagram} (hω : ω.IsLegal)
    (hW : ω.W.Nonempty) (hord : ¬ ω.case.IsMixed) (hV : IsConnectedSkew V) (hl : IsLine V)
    {B : ℕ} (hVB : V.card = B) (hB : 0 < B) :
    (regroupMark ω V).IsLegal ∧ (regroupMark ω V).W.Nonempty := by
  refine regroup_isLegal_ord hω hW hord hB ?_
  rcases hl with hr | hc
  · exact Or.inl (line_data_row hV hr hVB hB)
  · exact Or.inr (line_data_col hV hc hVB hB)

end SkewRibbonPeriod
