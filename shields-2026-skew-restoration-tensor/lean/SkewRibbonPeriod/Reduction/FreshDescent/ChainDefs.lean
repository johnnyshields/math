-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/FreshDescent/ChainDefs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/FreshDescent/ChainDefs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/FreshDescent/ChainDefs.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.FreshDescent.Statement

/-!
# The chain of stripped factors of fresh-factor descent

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:fresh-descent`), the data the descent constructs and strips.

`DescentStep F H χ χ' κ κ' d χ₁ χ₁'` is one stripped factor: the legal mark `κ` of period `d ≥ 2`
on `F`, its form `κ' = κ` or `κ.rotate` on `H`, the quotient charts `χ₁`, `χ₁'`, the parent
identities `F = κ ∘ χ₁.parent`, `H = κ' ∘ χ₁'.parent`, the native identities
`χ.ω.E = κ ∘ χ₁.ω.E`, `χ'.ω.E = κ' ∘ χ₁'.ω.E` (each up to translation), the period equations,
the width equations `width χ = width χ₁ · d + width κ`, and the outers equal up to
antitransposition.  `DescentStep.width_zero` propagates width zero down a step.

`LineTransport χ χ₂ H` is the actual line transport of the second paragraph of the proof: `χ` has a
line native and `χ₂` is a proper legal chart of `H` with the same marked inner (as data) and an
outer with the function of `χ.D`.

`DescentChain F H χ χ' g` is a finite sequence of steps and transports ending at proper legal charts
whose natives are lines in a common axis.  Its index `g` is the product of the stripped periods.

`TerminalAt n g F H χ χ'` is the terminal data of `TerminalLine` with the stripped period `g`
exposed.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The terminal data of `TerminalLine`, with the stripped period `g` exposed. -/
def TerminalAt (n g : ℕ) (F H : Diagram) (χ χ' : Chart) : Prop :=
  ∃ (P Q : ℕ) (Ft Ht : Diagram) (χt χt' : Chart),
    1 ≤ g ∧ χ.period = ((P * g : ℕ) : ℤ) ∧ χ'.period = ((Q * g : ℕ) : ℤ) ∧
    χt.IsProperLegal ∧ χt'.IsProperLegal ∧ χt.IsChartOf Ft ∧ χt'.IsChartOf Ht ∧
    χt.period = P ∧ χt'.period = Q ∧ CommonAxis χt.ω.E χt'.ω.E ∧
    SameFnUpToAT χ.D χt.D ∧ SameFnUpToAT χ'.D χt'.D ∧
    cellSchur Ft = cellSchur Ht ∧ Ft.card ≤ n ∧ Ht.card ≤ n ∧
    (g = 1 → Ft = F ∧ Ht = H ∧ χt = χ ∧ χt' = χ')

theorem TerminalLine.exists_at {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (h : TerminalLine n F H χ χ') : ∃ g, TerminalAt n g F H χ χ' := by
  obtain ⟨g, P, Q, Ft, Ht, χt, χt', rest⟩ := h.stripped
  exact ⟨g, P, Q, Ft, Ht, χt, χt', rest⟩

theorem TerminalAt.toLine {n g : ℕ} {F H : Diagram} {χ χ' : Chart}
    (h : TerminalAt n g F H χ χ') : TerminalLine n F H χ χ' := by
  obtain ⟨P, Q, Ft, Ht, χt, χt', rest⟩ := h
  exact ⟨⟨g, P, Q, Ft, Ht, χt, χt', rest⟩⟩

theorem TerminalAt.symm {n g : ℕ} {F H : Diagram} {χ χ' : Chart}
    (h : TerminalAt n g H F χ' χ) : TerminalAt n g F H χ χ' := by
  obtain ⟨P, Q, Ft, Ht, χt, χt', hg, hP, hQ, ht, ht', htF, htH, hPt, hQt, hl, hD, hD',
    hs, hF, hH, hg1⟩ := h
  exact ⟨Q, P, Ht, Ft, χt', χt, hg, hQ, hP, ht', ht, htH, htF, hQt, hPt, hl.symm, hD', hD,
    hs.symm, hH, hF, fun h => by obtain ⟨a, b, c, d⟩ := hg1 h; exact ⟨b, a, d, c⟩⟩

/-- **One recorded step of the descent.** -/
structure DescentStep (F H : Diagram) (χ χ' : Chart) (κ κ' : MarkedInner) (d : ℕ)
    (χ₁ χ₁' : Chart) : Prop where
  two_le : 2 ≤ d
  period_eq : κ.period = (d : ℤ)
  legal : κ.IsLegal
  legal' : κ'.IsLegal
  rot : κ' = κ ∨ κ' = κ.rotate
  proper : χ₁.IsProperLegal
  proper' : χ₁'.IsProperLegal
  per : χ₁.period * κ.period = χ.period
  per' : χ₁'.period * κ.period = χ'.period
  outer : SameUpToAT χ.D χ₁.D
  outer' : SameUpToAT χ'.D χ₁'.D
  parent : ∃ t : ℤ × ℤ, F = translate t (κ.compose χ₁.parent)
  parent' : ∃ t : ℤ × ℤ, H = translate t (κ'.compose χ₁'.parent)
  native : ∃ t : ℤ × ℤ, χ.ω.E = translate t (κ.compose χ₁.ω.E)
  native' : ∃ t : ℤ × ℤ, χ'.ω.E = translate t (κ'.compose χ₁'.ω.E)
  schur : cellSchur χ₁.parent = cellSchur χ₁'.parent
  width : (χ.ω.width : ℤ) = χ₁.ω.width * κ.period + κ.width
  width' : (χ'.ω.width : ℤ) = χ₁'.ω.width * κ'.period + κ'.width

theorem DescentStep.period_eq' {F H : Diagram} {χ χ' χ₁ χ₁' : Chart} {κ κ' : MarkedInner}
    {d : ℕ} (h : DescentStep F H χ χ' κ κ' d χ₁ χ₁') : κ'.period = κ.period := by
  rcases h.rot with e | e <;> rw [e]
  rfl

/-- A step read from the other parent. -/
theorem DescentStep.symm {F H : Diagram} {χ χ' χ₁ χ₁' : Chart} {κ κ' : MarkedInner} {d : ℕ}
    (h : DescentStep F H χ χ' κ κ' d χ₁ χ₁') : DescentStep H F χ' χ κ' κ d χ₁' χ₁ := by
  have hk := h.period_eq'
  refine ⟨h.two_le, by rw [hk]; exact h.period_eq, h.legal', h.legal, ?_, h.proper', h.proper,
    by rw [hk]; exact h.per', by rw [hk]; exact h.per, h.outer', h.outer, h.parent', h.parent,
    h.native', h.native, h.schur.symm, h.width', h.width⟩
  rcases h.rot with e | e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, MarkedInner.rotate_rotate])

/-- **Width-zero propagation.**  A native of width zero has a quotient native and a stripped
factor of width zero. -/
theorem DescentStep.width_zero {F H : Diagram} {χ χ' χ₁ χ₁' : Chart} {κ κ' : MarkedInner} {d : ℕ}
    (h : DescentStep F H χ χ' κ κ' d χ₁ χ₁') (h0 : χ.ω.width = 0) :
    χ₁.ω.width = 0 ∧ κ.width = 0 := by
  have hw := h.width
  have hd := h.period_eq
  have h2 := h.two_le
  rw [h0, hd] at hw
  push_cast at hw
  have a : (0 : ℤ) ≤ χ₁.ω.width := by positivity
  have b : (0 : ℤ) ≤ κ.width := by positivity
  have c : (2 : ℤ) ≤ d := by exact_mod_cast h2
  constructor
  · have : (χ₁.ω.width : ℤ) = 0 := by nlinarith
    exact_mod_cast this
  · have : (κ.width : ℤ) = 0 := by nlinarith
    exact_mod_cast this

/-- **Width bound.**  The stripped factor and the quotient native are no wider than the native. -/
theorem DescentStep.width_le {F H : Diagram} {χ χ' χ₁ χ₁' : Chart} {κ κ' : MarkedInner} {d : ℕ}
    (h : DescentStep F H χ χ' κ κ' d χ₁ χ₁') :
    κ.width ≤ χ.ω.width ∧ χ₁.ω.width ≤ χ.ω.width := by
  have hw := h.width
  rw [h.period_eq] at hw
  have c : (2 : ℤ) ≤ d := by exact_mod_cast h.two_le
  have a : (0 : ℤ) ≤ χ₁.ω.width := by positivity
  have b : (0 : ℤ) ≤ κ.width := by positivity
  constructor
  · have : (κ.width : ℤ) ≤ χ.ω.width := by nlinarith
    exact_mod_cast this
  · have : (χ₁.ω.width : ℤ) ≤ χ.ω.width := by nlinarith
    exact_mod_cast this

/-- **Actual line transport.**  `χ` has a line native, and `χ₂` is a proper legal chart of `H`
with the same marked inner and an outer with the function of `χ.D`. -/
def LineTransport (χ χ₂ : Chart) (H : Diagram) : Prop :=
  IsLine χ.ω.E ∧ χ₂.IsProperLegal ∧ χ₂.ω = χ.ω ∧ cellSchur χ₂.D = cellSchur χ.D ∧
    χ₂.IsChartOf H

/-- **The chain of the descent.**  Recorded steps and line transports ending at proper legal
charts of Schur-equal parents whose natives are lines in a common axis; the index is the product
of the stripped periods. -/
inductive DescentChain : Diagram → Diagram → Chart → Chart → ℕ → Prop
  | terminal {F H : Diagram} {χ χ' : Chart} :
      χ.IsProperLegal → χ.IsChartOf F → χ'.IsProperLegal → χ'.IsChartOf H →
      cellSchur F = cellSchur H → CommonAxis χ.ω.E χ'.ω.E → DescentChain F H χ χ' 1
  | step {F H : Diagram} {χ χ' χ₁ χ₁' : Chart} {κ κ' : MarkedInner} {d g : ℕ} :
      DescentStep F H χ χ' κ κ' d χ₁ χ₁' →
      DescentChain χ₁.parent χ₁'.parent χ₁ χ₁' g → DescentChain F H χ χ' (d * g)
  | transport {F H : Diagram} {χ χ' χ₂ : Chart} {g : ℕ} :
      LineTransport χ χ₂ H → DescentChain H H χ₂ χ' g → DescentChain F H χ χ' g
  | transport' {F H : Diagram} {χ χ' χ₂ : Chart} {g : ℕ} :
      LineTransport χ' χ₂ F → DescentChain F F χ χ₂ g → DescentChain F H χ χ' g

namespace DescentChain

/-- A chain read from the other parent. -/
theorem symm {F H : Diagram} {χ χ' : Chart} {g : ℕ} (h : DescentChain F H χ χ' g) :
    DescentChain H F χ' χ g := by
  induction h with
  | terminal h1 h2 h3 h4 h5 h6 => exact terminal h3 h4 h1 h2 h5.symm h6.symm
  | step hs _ ih => exact step hs.symm ih
  | transport ht _ ih => exact transport' ht ih
  | transport' ht _ ih => exact transport ht ih

theorem one_le {F H : Diagram} {χ χ' : Chart} {g : ℕ} (h : DescentChain F H χ χ' g) : 1 ≤ g := by
  induction h with
  | terminal => exact le_rfl
  | step hs _ ih => have := hs.two_le; nlinarith
  | transport _ _ ih => exact ih
  | transport' _ _ ih => exact ih

/-- The total stripped period divides both displayed periods. -/
theorem dvd_period {F H : Diagram} {χ χ' : Chart} {g : ℕ} (h : DescentChain F H χ χ' g) :
    (g : ℤ) ∣ χ.period ∧ (g : ℤ) ∣ χ'.period := by
  induction h with
  | terminal => exact ⟨by simp, by simp⟩
  | step hs _ ih =>
    rw [← hs.per, ← hs.per', hs.period_eq]
    push_cast
    rw [mul_comm (_ : ℤ)]
    exact ⟨mul_dvd_mul_right ih.1 _, mul_dvd_mul_right ih.2 _⟩
  | @transport F H χ χ' χ₂ g ht _ ih =>
    have : χ₂.period = χ.period := by change χ₂.ω.period = χ.ω.period; rw [ht.2.2.1]
    exact ⟨this ▸ ih.1, ih.2⟩
  | @transport' F H χ χ' χ₂ g ht _ ih =>
    have : χ₂.period = χ'.period := by change χ₂.ω.period = χ'.ω.period; rw [ht.2.2.1]
    exact ⟨ih.1, this ▸ ih.2⟩

end DescentChain

end SkewRibbonPeriod
