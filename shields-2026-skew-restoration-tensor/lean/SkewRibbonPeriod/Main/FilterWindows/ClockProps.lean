-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/ClockProps.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/ClockProps.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/ClockProps.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.ActualDual
import SkewRibbonPeriod.Main.FilterMixed.MixedStates
import SkewRibbonPeriod.Main.Filter.OrdinaryZero

/-!
# The inputs of the window filter of an actual comparison

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `prop:clocks`) and section "Endpoint poles and outward
boundary defects" (`sec:poles`, `thm:end-filter`).

`CapCtx` is the context of `CapWindowFilter`: a comparison in the hard domain and a cap profile of
its source.  The remaining definitions state, as named propositions about that context, the inputs
`capWindowFilter_of_clocks` consumes:

* `TypeCompat`: the competing chart is mixed exactly when the larger one is (`prop:clocks`, first
  sentence);
* `ClockIdentity`: the clock of an ordinary zero of the source is `±(a + σ - τ)`,
  `a = L g - q` (`prop:clocks`, `eq:complementary`);
* `BooleanQState`: at the zero of `S` at the clock `a + σ - τ`, `σ` is not an added upper column
  and `τ` not an added lower row of the `q`-returns of `S` (`lem:boolean`, `e_R = e_L = 0`);
* `OrdResponse`: the coefficient equations of the complementary response of an ordinary actual
  template (`thm:end-filter`, input);
* `MixedBoolean`, `MixedResponse`: the same for a mixed template, in state `10` (case (d)) and in
  state `01` (case (c), on the complement dual).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

/-- The context of `CapWindowFilter`. -/
structure CapCtx {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    (A B g L r : ℕ) (σ τ : ℤ) : Prop where
  hd1 : markKind χ.ω = .distinct
  hd2 : markKind χ'.ω = .distinct
  hDl : IsLine χ.D
  hCl : IsLine χ'.D
  hpA : c.p = A * g
  hqB : c.q = B * g
  hBA : B < A
  hB2 : 2 ≤ B
  hcop : Nat.Coprime A B
  hspan : span F = L * g + r
  hr0 : 0 < r
  hrg : r < g
  hσ0 : 0 ≤ σ
  hσc : σ ≤ r
  hτ0 : 0 ≤ τ
  hτc : τ ≤ r
  hpr : CapProfile (cellProfile F).2 (B * g) r ((L * g : ℕ) : ℤ) σ τ

/-- The clock `a + σ - τ`, `a = L g - q`. -/
def capClock (B g L : ℕ) (σ τ : ℤ) : ℚ := ((((L * g : ℕ) : ℤ) - (B * g : ℕ) + σ - τ : ℤ) : ℚ)

/-- The clocked zero of `S` at the clock `a + σ - τ`. -/
def ClockZero (S : Diagram) (B g L : ℕ) (σ τ : ℤ) : Prop :=
  clockDer (B * g) (capClock B g L σ τ) (cellProfile S).2.schur = 0

/-- **`prop:clocks`, first sentence.** -/
def TypeCompat : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → (χ'.ω.case.IsMixed ↔ χ.ω.case.IsMixed)

/-- **The clock identity** (`prop:clocks`, `eq:complementary`): a clocked zero of the source at any
clock is at `a + σ - τ` or its negative.  The clocked zero is part of the hypothesis: the two
line-chart candidates `±q (J - 1) + θ` differ by `2 q (J - 1)` while `θ ≠ 0` for a distinct mark,
so they cannot both be `±(a + σ - τ)`; only the candidate that is an actual zero is. -/
def ClockIdentity : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → ¬ χ'.ω.case.IsMixed → ∀ lam : ℚ,
    clockDer (B * g) lam (cellProfile F).2.schur = 0 →
    lam = capClock B g L σ τ ∨ lam = -capClock B g L σ τ

/-- **The Boolean state** (`lem:boolean`): at the zero at the clock `a + σ - τ` of the source or of
its antitranspose, `σ` is not an added upper column of the `q`-returns and `τ` not an added lower
row. -/
def BooleanQState : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → ¬ χ'.ω.case.IsMixed → ∀ S : Diagram,
    (S = F ∨ S = antitranspose F) → ClockZero S B g L σ τ →
    (σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r) ∧
      (τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r)

/-- The coefficient equations of the complementary response of an ordinary actual template, at the
three end configurations. -/
def OrdRespEq {S : Diagram} {r A B g : ℕ} {σ τ : ℤ} {T : CapTemplate}
    (d : ActualBase S r A g σ τ T) (hτT : T.τ ≤ T.c) : Prop :=
  (∀ (h1' : T.σ < T.c) (h2' : 0 < T.τ)
      (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
      (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
      (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
      (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)),
      ResponseEq T d.hA (T.top_mem_core d.hcap d.hcols h1')
        (reflectT_top_mem_core T d.hA d.hL h2' hτT)
        (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
        (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)
        hIZ hCZ hIZ' hCZ') ∧
  (∀ (h1' : T.σ < T.c), T.τ = 0 →
      ∀ (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
        (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)),
      ResponseEqUpper T d.hA (T.top_mem_core d.hcap d.hcols h1')
        (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ) ∧
  (T.σ = T.c → ∀ (h2' : 0 < T.τ)
      (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
      (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)),
      ResponseEqLower T d.hA (reflectT_top_mem_core T d.hA d.hL h2' hτT)
        (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r) hIZ' hCZ')

/-- **The response equations** (`thm:end-filter`, input) of an ordinary actual template of the
source or of its antitranspose, at the zero at the clock `a + σ - τ`. -/
def OrdResponse : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → ¬ χ'.ω.case.IsMixed → ∀ S : Diagram,
    (S = F ∨ S = antitranspose F) → ClockZero S B g L σ τ → ∀ T : CapTemplate,
    ∀ d : ActualBase S r A g σ τ T, T.kind ≠ .mixed → ∀ hτT : T.τ ≤ T.c,
    OrdRespEq (B := B) d hτT

end SkewRibbonPeriod
