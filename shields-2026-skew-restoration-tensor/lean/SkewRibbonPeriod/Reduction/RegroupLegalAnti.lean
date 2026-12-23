-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RegroupLegalAnti.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RegroupLegalAnti.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RegroupLegalAnti.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RegroupLegalCol
import SkewGluing.Antitranspose

/-!
# Legality of the regrouped mark: ordinary cases by antitransposition

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`).  Antitransposition keeps the outer, swaps the ordinary cases
(a) and (b), and commutes with regrouping, so case (b) follows from case (a).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner} {V : Diagram}

theorem lat_anti (hord : ¬ ω.case.IsMixed) (t : ℤ × ℤ) : ω.anti.lat t = atVec (ω.lat t) := by
  have hord' : ¬ ω.anti.case.IsMixed := by
    rw [anti_case, AttachCase.isMixed_anti]; exact hord
  rw [← origin_eq_lat hord' ∅ t, ← origin_eq_lat hord ∅ t, origin_anti hord]

theorem mi_ext {a b : MarkedInner} (hE : a.E = b.E) (hW : a.W = b.W) (hv : a.v = b.v)
    (hc : a.case = b.case) : a = b := by
  cases a; cases b; simp_all

theorem regroupMark_anti (hord : ¬ ω.case.IsMixed) (hV : V.Nonempty) :
    (regroupMark ω V).anti = regroupMark ω.anti V := by
  have hGa := antitranspose_compose hord hV
  have hla := lat_anti hord (vH V)
  refine mi_ext hGa ?_ hla.symm rfl
  ext y
  show y ∈ antitranspose ((ω.compose V).filter fun x => x + ω.lat (vH V) ∈ ω.compose V) ↔
    y ∈ (ω.anti.compose V).filter fun x => x + ω.anti.lat (vH V) ∈ ω.anti.compose V
  rw [mem_antitranspose', Finset.mem_filter, Finset.mem_filter, ← hGa, mem_antitranspose',
    mem_antitranspose', hla]
  have : atVec (y + atVec (ω.lat (vH V))) = atVec y + ω.lat (vH V) := by
    rw [atVec_add, atVec_atVec]
  rw [this]

/-- Legality of the regrouped mark from legality of the regrouped antitransposed mark. -/
theorem regroup_isLegal_of_anti (hord : ¬ ω.case.IsMixed) (hV : V.Nonempty)
    (h : (regroupMark ω.anti V).IsLegal ∧ (regroupMark ω.anti V).W.Nonempty) :
    (regroupMark ω V).IsLegal ∧ (regroupMark ω V).W.Nonempty := by
  have hord' : ¬ ω.anti.case.IsMixed := by
    rw [anti_case, AttachCase.isMixed_anti]; exact hord
  have e := regroupMark_anti hord' hV
  rw [anti_anti] at e
  have hlt := isLegal_anti h.1 h.2
  rw [e] at hlt
  refine ⟨hlt, ?_⟩
  have hn : (regroupMark ω.anti V).W.Nonempty := h.2
  rw [← e] at *
  simp only [anti_W] at *
  obtain ⟨x, hx⟩ := h.2
  exact ⟨atVec x, mem_antitranspose'.mpr (by rw [atVec_atVec]; exact hx)⟩

/-- **`lem:regroup`, legality of the regrouped mark, ordinary cases.**  For a legal ordinary mark
with a nonempty copy and a row or a column `V` of `B` cells (given by its cells and `v_H`), the
regrouped mark is legal and has a nonempty copy. -/
theorem regroup_isLegal_ord (hω : ω.IsLegal) (hW : ω.W.Nonempty) (hord : ¬ ω.case.IsMixed)
    {B : ℕ} (hB : 0 < B)
    (hline : (∃ x₀ : ℤ × ℤ, (∀ x, x ∈ V ↔ ∃ j : ℕ, j < B ∧ x = x₀ + (0, (j : ℤ))) ∧
        vH V = (0, (B : ℤ))) ∨
      (∃ x₀ : ℤ × ℤ, (∀ x, x ∈ V ↔ ∃ j : ℕ, j < B ∧ x = x₀ + ((j : ℤ), 0)) ∧
        vH V = (1 - (B : ℤ), 1))) :
    (regroupMark ω V).IsLegal ∧ (regroupMark ω V).W.Nonempty := by
  have hVne : V.Nonempty := by
    rcases hline with ⟨x₀, hV, -⟩ | ⟨x₀, hV, -⟩
    · exact ⟨x₀, (hV x₀).2 ⟨0, hB, by simp⟩⟩
    · exact ⟨x₀, (hV x₀).2 ⟨0, hB, by simp⟩⟩
  have hcase : ω.case = .a ∨ ω.case = .b := by
    cases hc : ω.case <;> simp_all [AttachCase.IsMixed]
  rcases hcase with hca | hcb
  · rcases hline with ⟨x₀, hV, hvH⟩ | ⟨x₀, hV, hvH⟩
    · exact regroup_isLegal_row hω hW hca hB hV hvH
    · exact regroup_isLegal_col hω hW hca hB hV hvH
  · have hωa : ω.anti.IsLegal := isLegal_anti hω hW
    have hWa : ω.anti.W.Nonempty := by
      rw [anti_W]; exact antitranspose_nonempty_iff.mpr hW
    have hca : ω.anti.case = .a := by rw [anti_case, hcb]; rfl
    apply regroup_isLegal_of_anti hord hVne
    rcases hline with ⟨x₀, hV, hvH⟩ | ⟨x₀, hV, hvH⟩
    · exact regroup_isLegal_row hωa hWa hca hB hV hvH
    · exact regroup_isLegal_col hωa hWa hca hB hV hvH

end SkewRibbonPeriod
