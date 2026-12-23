-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RegroupRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RegroupRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RegroupRow.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RegroupLegal
import SkewRibbonPeriod.Reduction.NonlineExit

/-!
# `lem:regroup` for a case-(a) mark and a row

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`): the instance of `RegroupInst` for a legal case-(a) mark with a
nonempty copy and the row `V_B`, from the legality `regroup_isLegal_row`, the lower copy and
narrowness computations, and the copy identity `regroup_compose`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem vH_rowCells {B : ℕ} (hB : 0 < B) : vH (rowCells 0 (B : ℤ)) = (0, (B : ℤ)) := by
  have h : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  unfold vH
  rw [ne_rowCells h, sw_rowCells h]
  ext <;> simp

theorem regroupInst_row {ω : MarkedInner} (hω : ω.IsLegal) (hW : ω.W.Nonempty)
    (hca : ω.case = .a) {D₁ : Diagram} (hD₁ : IsConnectedSkew D₁) {B : ℕ} (hB : 0 < B) :
    RegroupInst ω D₁ (rowCells 0 (B : ℤ)) B := by
  have hV : ∀ x, x ∈ rowCells 0 (B : ℤ) ↔ ∃ j : ℕ, j < B ∧ x = (0, 0) + (0, (j : ℤ)) := by
    intro x
    obtain ⟨a, b⟩ := x
    rw [mem_rowCells]
    constructor
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨b.toNat, by omega, by ext <;> simp <;> omega⟩
    · rintro ⟨j, hj, h⟩
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at h
      omega
  have hvH := vH_rowCells hB
  have hord : ¬ ω.case.IsMixed := by simp [AttachCase.IsMixed, hca]
  obtain ⟨-, hp, -⟩ := narrow_regroup hω hW hord hB hV hvH
  have hw := (narrow_regroup hω hW hord hB hV hvH).1
  have hVne : (rowCells 0 (B : ℤ)).Nonempty := ⟨(0, 0), (hV _).2 ⟨0, hB, by simp⟩⟩
  refine ⟨regroupMark ω (rowCells 0 (B : ℤ)), (regroup_isLegal_row hω hW hca hB hV hvH).1, rfl, hp,
    hw, ?_⟩
  exact regroup_compose hord hVne hD₁.2.1

end SkewRibbonPeriod
