-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Defs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Defs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Defs.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.IntegerExit
import SkewRibbonPeriod.StrictArea
import SkewRibbonPeriod.Defs
import SkewRibbonPeriod.Reduction.Arithmetic

/-!
# The original comparison and its exits

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`; `eq:original-comparison`, `tab:reduction`) and the statements of the exits
proved in the appendices (`prop:empty-exit`, `prop:zero-remainder`, `prop:two-coincident`,
`prop:one-coincident`).

`phaseS` and `phaseT` are the phases `s`, `t` of a mark: its middle occupies the contents
`[s, p + t - 1]` relative to the southwest content of `E` (`prop:local-data`).  `markKind` is
empty at width zero, coincident at positive width with `s = t`, and distinct otherwise.
`Comparison` is the data of `eq:original-comparison` with `p > q` and `D^- = ∅`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The initial phase `s` of a mark: the least content of its middle, relative to `E`. -/
def phaseS (ω : MarkedInner) : ℤ := minContent ω.middle - minContent ω.E

/-- The terminal phase `t` of a mark: the middle occupies `[s, p + t - 1]`. -/
def phaseT (ω : MarkedInner) : ℤ := maxContent ω.middle - minContent ω.E - ω.period + 1

open scoped Classical in
/-- The kind of a mark: empty (width zero), coincident (positive, `s = t`) or distinct. -/
noncomputable def markKind (ω : MarkedInner) : MarkKind :=
  if ω.width = 0 then .empty else if phaseS ω = phaseT ω then .coincident else .distinct

/-- The package of `def:joint` gives the form used in `lower_full_jlower` and the exits. -/
theorem JointBelow.toJLower {n : ℕ} (h : JointBelow n) : JLower n := by
  intro P F hcl hF
  have hall : ∀ G, connectedClass P G → G.card < n := by
    intro G hG
    have := card_eq_of_cellSchur_eq hcl.1 hG.1.1 (by rw [hG.2, hcl.2])
    omega
  obtain ⟨hT, hE, hK⟩ := h P hall
  exact ⟨fun hr G hG => hT ⟨F, hcl, hr⟩ G hG,
    fun ⟨G, hG, hn⟩ => hE ⟨F, G, hcl, hG, hn⟩, hK⟩

/-- A row or a column. -/
def IsLine (D : Diagram) : Prop := IsRowDiagram D ∨ IsColumnDiagram D

/-- The original comparison of `eq:original-comparison` with `p > q`, `D^- = ∅`, area `n`, the
Schur class containing no member with a proper line-inner chart, and both charts source-minimal.
Hypotheses I-IV are the legality of the marks inside `IsProperLegal`. -/
structure Comparison (n : ℕ) (F H : Diagram) (χ χ' : Chart) : Prop where
  joint : JointBelow n
  noLine : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G
  schur : cellSchur F = cellSchur H
  area : F.card = n
  minF : χ.IsSourceMinimal F
  minH : χ'.IsSourceMinimal H
  larger : χ'.period < χ.period
  ribbon : interior χ.D = ∅

namespace Comparison

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart}

/-- The package in the form of `JLower`. -/
theorem jlower (c : Comparison n F H χ χ') : JLower n := c.joint.toJLower

/-- The larger period. -/
def p (_ : Comparison n F H χ χ') : ℕ := χ.period.toNat

/-- The smaller period. -/
def q (_ : Comparison n F H χ χ') : ℕ := χ'.period.toNat

theorem q_pos (c : Comparison n F H χ χ') : 0 < c.q := by
  have : 0 < χ'.period := c.minH.1.2.2.2.period_pos
  unfold q; omega

theorem q_lt_p (c : Comparison n F H χ χ') : c.q < c.p := by
  have := c.larger
  have : 0 < χ'.period := c.minH.1.2.2.2.period_pos
  unfold q p; omega

end Comparison

/-! ### The exits proved in the appendices -/

/-- `prop:empty-exit`: two empty marks with nondividing periods are impossible. -/
def EmptyExit : Prop :=
  ∀ {n F H χ χ'} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    markKind χ.ω = .empty → markKind χ'.ω = .empty → False

/-- `prop:zero-remainder` (ii): exactly one empty mark, the other positive, with nondividing
periods, is impossible. -/
def ZeroRemainderOneEmpty : Prop :=
  ∀ {n F H χ χ'} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    (markKind χ.ω = .empty ∧ markKind χ'.ω ≠ .empty ∨
      markKind χ.ω ≠ .empty ∧ markKind χ'.ω = .empty) → False

/-- `prop:zero-remainder` (i): both outers lines, `g ∣ N`, at least one mark positive, with
nondividing periods, is impossible. -/
def ZeroRemainderLines : Prop :=
  ∀ {n F H χ χ'} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    IsLine χ.D → IsLine χ'.D → Nat.gcd c.p c.q ∣ span F →
    (markKind χ.ω ≠ .empty ∨ markKind χ'.ω ≠ .empty) → False

/-- `prop:two-coincident`. -/
def TwoCoincidentExit : Prop :=
  ∀ {n F H χ χ'} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    markKind χ.ω = .coincident → markKind χ'.ω = .coincident → False

/-- `prop:one-coincident`: exactly one positive mark coincident. -/
def OneCoincidentExit : Prop :=
  ∀ {n F H χ χ'} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    markKind χ.ω ≠ .empty → markKind χ'.ω ≠ .empty →
    (markKind χ.ω = .coincident ∨ markKind χ'.ω = .coincident) →
    ¬ (markKind χ.ω = .coincident ∧ markKind χ'.ω = .coincident) → False

/-- `prop:coprime-exit`. -/
def CoprimeExit : Prop :=
  ∀ {n F H χ χ'} (c : Comparison n F H χ χ'), Nat.Coprime c.p c.q → False

/-- `cor:nonline-outer-exit`: both marks positive distinct and `D` not a line is impossible
(nondividing periods). -/
def NonlineOuterExit : Prop :=
  ∀ {n F H χ χ'} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    markKind χ.ω = .distinct → markKind χ'.ω = .distinct → ¬ IsLine χ.D → False

/-- `prop:line-entry` (i): both marks positive distinct and `D` a line force `C` a line. -/
def LineEntry : Prop :=
  ∀ {n F H χ χ'} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p → ¬ Nat.Coprime c.p c.q →
    markKind χ.ω = .distinct → markKind χ'.ω = .distinct → IsLine χ.D → IsLine χ'.D

end SkewRibbonPeriod
