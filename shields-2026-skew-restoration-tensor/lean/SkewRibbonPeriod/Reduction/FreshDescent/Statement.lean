-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/FreshDescent/Statement.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/FreshDescent/Statement.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/FreshDescent/Statement.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Defs
import SkewRibbonPeriod.Defs

/-!
# Statement of fresh-factor descent

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:fresh-descent`).

`FullFiberClass F` says that every source-minimal chart of `F` has the whole connected Schur class
of `F` as its fiber.  `FreshDescent` is the lemma in the form its consumers use: for Schur-equal
parents `F`, `H` of area `n` with proper legal charts `χ`, `χ'` of nondividing periods `p`, `q`,
under `JointBelow n` and the full-fiber hypothesis, there are a common stripped period `g`, terminal
periods `P`, `Q` with `p = P g`, `q = Q g`, and terminal
Schur-equal parents `F_t`, `H_t` of area at most `n` carrying proper legal charts of periods
`P`, `Q` with line natives, and displayed outers equal to the original outers up to
antitransposition.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- Every source-minimal chart of `F` has the whole connected Schur class of `F` as its fiber. -/
def FullFiberClass (F : Diagram) : Prop :=
  ∀ ψ : Chart, ψ.IsSourceMinimal F → ∀ G : Diagram,
    connectedClass (cellSchur F) G ↔ G ∈ fiberClass cellSchur ψ.ω (cellSchur ψ.D)

/-- `D'` is `D` or its antitransposition. -/
def SameUpToAT (D D' : Diagram) : Prop := D' = D ∨ D' = antitranspose D

/-- The Schur function of `D'` is that of `D` or its image under the involution `ι`. -/
def SameFnUpToAT (D D' : Diagram) : Prop :=
  cellSchur D' = cellSchur D ∨ cellSchur D' = schurInvolution (cellSchur D)

theorem SameUpToAT.toFn {D D' : Diagram} (h : SameUpToAT D D') : SameFnUpToAT D D' := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (cellSchur_antitranspose D)

theorem SameFnUpToAT.trans {D D' D'' : Diagram} (h1 : SameFnUpToAT D D')
    (h2 : SameFnUpToAT D' D'') : SameFnUpToAT D D'' := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h2.trans h1)
  · exact Or.inr (h2.trans (by rw [h1]))
  · exact Or.inr (h2.trans h1)
  · refine Or.inl ?_
    rw [h2, h1, schurInvolution_involutive]

theorem SameFnUpToAT.refl (D : Diagram) : SameFnUpToAT D D := Or.inl rfl

/-- Two diagrams are rows, or two diagrams are columns. -/
def CommonAxis (E E' : Diagram) : Prop :=
  (IsRowDiagram E ∧ IsRowDiagram E') ∨ (IsColumnDiagram E ∧ IsColumnDiagram E')

theorem CommonAxis.symm {E E' : Diagram} (h : CommonAxis E E') : CommonAxis E' E := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨b, a⟩
  · exact Or.inr ⟨b, a⟩

/-- The terminal line alternative of the descent: a common stripped period `g`, terminal periods
`P`, `Q` with `p = P g`, `q = Q g`, and Schur-equal terminal parents of area at most `n` carrying
proper legal charts of periods `P`, `Q` whose natives are lines in a common axis, and the displayed outers of the original
charts up to antitransposition. -/
structure TerminalLine (n : ℕ) (F H : Diagram) (χ χ' : Chart) : Prop where
  stripped : ∃ (g P Q : ℕ) (Ft Ht : Diagram) (χt χt' : Chart),
    1 ≤ g ∧ χ.period = ((P * g : ℕ) : ℤ) ∧ χ'.period = ((Q * g : ℕ) : ℤ) ∧
    χt.IsProperLegal ∧ χt'.IsProperLegal ∧ χt.IsChartOf Ft ∧ χt'.IsChartOf Ht ∧
    χt.period = P ∧ χt'.period = Q ∧ CommonAxis χt.ω.E χt'.ω.E ∧
    SameFnUpToAT χ.D χt.D ∧ SameFnUpToAT χ'.D χt'.D ∧
    cellSchur Ft = cellSchur Ht ∧ Ft.card ≤ n ∧ Ht.card ≤ n ∧
    (g = 1 → Ft = F ∧ Ht = H ∧ χt = χ ∧ χt' = χ')

/-- **`lem:fresh-descent`.**  For Schur-equal parents `F`, `H` of area `n` with proper legal charts
of nondividing periods, in a class whose source-minimal fibers are full, under `JointBelow n`, the
descent by fresh minima reaches a terminal line alternative. -/
def FreshDescent : Prop :=
  ∀ (n : ℕ), JointBelow n → ∀ (F H : Diagram) (χ χ' : Chart),
    χ.IsProperLegal → χ.IsChartOf F → χ'.IsProperLegal → χ'.IsChartOf H →
    cellSchur F = cellSchur H → F.card = n → FullFiberClass F →
    ¬ χ.period ∣ χ'.period → ¬ χ'.period ∣ χ.period → TerminalLine n F H χ χ'

/-- The branch of `lem:fresh-descent` in which a displayed native is a line and the natives are
not lines in a common axis. -/
def FreshDescentOneLine : Prop :=
  ∀ (n : ℕ), JointBelow n → ∀ (F H : Diagram) (χ χ' : Chart),
    χ.IsProperLegal → χ.IsChartOf F → χ'.IsProperLegal → χ'.IsChartOf H →
    cellSchur F = cellSchur H → F.card = n → FullFiberClass F →
    ¬ χ.period ∣ χ'.period → ¬ χ'.period ∣ χ.period →
    (IsLine χ.ω.E ∨ IsLine χ'.ω.E) → ¬ CommonAxis χ.ω.E χ'.ω.E →
    TerminalLine n F H χ χ'

end SkewRibbonPeriod
