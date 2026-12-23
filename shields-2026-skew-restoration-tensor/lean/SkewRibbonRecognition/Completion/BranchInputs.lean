-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/BranchInputs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/BranchInputs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/BranchInputs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Landing
import SkewRibbonRecognition.BoundaryApp.EndpointSplice
import SkewRibbonRecognition.Cofaces.ShiftClasses
import SkewGluing.FoldSupplied.MixedChart
import SkewRibbonRecognition.Boundary.PrimitiveCycleChart
import SkewRibbonRecognition.Completion.EmptyCycles

/-!
# The inputs of the two finite comparisons

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, proof of `thm:recognition`, the paragraphs "Ordinary and empty
finers" and "Mixed finers"): the statements the two branches consume.

Every statement is about a landing `L` in the narrow domain of the comparison (`BranchCtx`).
The three exits of the comparison are named here:

* `ImprovingChart L`: an actual proper legal chart of `J = μ.E` whose period properly divides
  that of `μ`.  It contradicts the minimum held on `E` (`not_improvingChart`).
* `Reflection L`: the full marked `J` is self-rotational.
* `MainFiber H χ`: the conclusion of `thm:recognition`.

`act : LandingData → Prop` is the alternative "the first response matrix is nonzero" of
`ph:first-response`; it is a parameter of every statement that splits on it, because the first
response matrix of a landing is not a definition of the tree.  The zero-matrix side of each split
is stated by its actual output: the native shift conditions (`NativeShift`), the empty-cycle data,
or the mixed closures.

Each input below is one named proposition, stated as the paper uses it, with the labels it
stands for.  They are hypotheses of the branch theorems of
`SkewRibbonRecognition.Completion.Branches`, one binder each.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- The narrow-domain context of the finite comparison: original charts at equal periods, ribbon
inheritance, and a nonline landing on the common finer source, of area below `n`. -/
def BranchCtx (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) : Prop :=
  OriginalCharts n F H χ ψ ∧ χ.period = ψ.period ∧ RibbonWidth χ ψ ∧ ¬ LineInner L.μ ∧
    LandsOn χ ψ L ∧ L.E.card < n

/-- An actual proper legal chart of `J` whose period properly divides the period of `μ`. -/
def ImprovingChart (L : LandingData) : Prop :=
  ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf L.μ.E ∧ χ.period ∣ L.μ.period ∧
    χ.period < L.μ.period

/-- The full marked finer is self-rotational. -/
def Reflection (L : LandingData) : Prop := L.μ.rotate.EquivTranslate L.μ

theorem not_improvingChart (L : LandingData) : ¬ ImprovingChart L := fun ⟨_, h1, h2, h3, h4⟩ =>
  (improves_of_chart L h1 h2 h3 h4).1 L.minimal

/-- The residue `δ = v - w` of the comparison, read in `[0, r)`. -/
noncomputable def shiftNat (L : LandingData) : ℕ := (L.δ % L.μ.period).toNat

/-- The two native shift conditions of `ph:ordinary-zero` on an ordinary case-(a) finer with
contacts `s`, `t`: the completed native row set is closed under `+δ` off `s`, and the completed
native column set under `-δ` off `t`, modulo `r`. -/
def NativeShift (L : LandingData) (s t : ℤ) : Prop :=
  (∀ b ∈ toZMod L.μ.period.toNat (nativeRowSet L.μ.E L.μ.period.toNat s.toNat),
      b ≠ (s.toNat : ZMod L.μ.period.toNat) →
        b + shiftNat L ∈ toZMod L.μ.period.toNat (nativeRowSet L.μ.E L.μ.period.toNat s.toNat)) ∧
    (∀ c ∈ toZMod L.μ.period.toNat (nativeColSet L.μ.E L.μ.period.toNat),
      c ≠ (t.toNat : ZMod L.μ.period.toNat) →
        c - shiftNat L ∈ toZMod L.μ.period.toNat (nativeColSet L.μ.E L.μ.period.toNat))

/-! ### Ordinary and empty finers -/

/-- **`ph:finite-block`, `ph:first-response`, `ph:ordinary-zero`** (ordinary case (a)).  At a
positive ordinary case-(a) finer with contacts `s`, `t`, the first response matrix is nonzero, or
it is zero and both native shift conditions hold. -/
def OrdinaryZeroResponse (act : LandingData → Prop) : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ), BranchCtx n F H χ ψ L →
    L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t → act L ∨ NativeShift L s t

/-- **`ph:ordinary-zero`, empty reading.**  At an empty finer, the first response matrix is
nonzero, or it is zero and the native words satisfy the shift conditions of `rt:empty-cycles`. -/
def EmptyZeroResponse (act : LandingData → Prop) : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.W = ∅ → act L ∨ ∃ w', EmptyCycles.EmptyCyclesData L.μ.E L.μ.period.toNat w'

/-- **`ph:coface-data`, `ph:transpose`, `ph:active-dichotomy`, `ge:terminal-signed`,
`ph:ordinary-two-copy`, `ge:ordinary-amplified`.**  At an ordinary or empty finer with a nonzero
first response matrix: the prescribed fiber, marked reflection, or an improving actual chart. -/
def OrdinaryActiveExit (act : LandingData → Prop) : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    ¬ L.μ.case.IsMixed → act L → MainFiber H χ ∨ Reflection L ∨ ImprovingChart L

/-- **Native cycles** (proof of `thm:recognition`, ordinary finers): under the native shift
conditions, with `g = gcd(δ, r) ≥ 2`, every native residue cycle modulo `g` away from its own
returned phase is full or empty. -/
def NativeCycles : Prop :=
  ∀ (L : LandingData) (s t : ℤ), L.μ.IsLegal → L.μ.W.Nonempty → L.μ.case = .a →
    L.μ.IsPhases s t → NativeShift L s t → 2 ≤ Nat.gcd (shiftNat L) L.μ.period.toNat →
    FullOrEmptyOff (nativeRowSet L.μ.E L.μ.period.toNat s.toNat)
        (Nat.gcd (shiftNat L) L.μ.period.toNat) L.μ.period.toNat s.toNat ∧
      FullOrEmptyOff (nativeColSet L.μ.E L.μ.period.toNat)
        (Nat.gcd (shiftNat L) L.μ.period.toNat) L.μ.period.toNat t.toNat

/-- **`ge:primitive-cycle`**, full marked reflection: at `gcd(δ, r) = 1` the native shift conditions
make the full marked case-(a) finer self-rotational. -/
def PrimitiveReflection : Prop :=
  ∀ (L : LandingData) (s t : ℤ), L.μ.IsLegal → L.μ.W.Nonempty → L.μ.case = .a →
    L.μ.IsPhases s t → NativeShift L s t → Nat.Coprime (shiftNat L) L.μ.period.toNat →
    Reflection L

/-- **Case (b) by antitransposition** (proof of `thm:recognition`: every transport is a whole
marked rotation, antitransposition with its rebuilt field, or an edge gauge).  The comparison at
positive ordinary case-(a) finers gives it at positive case-(b) finers. -/
def OrdinaryCaseB : Prop :=
  (∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      L.μ.W.Nonempty → L.μ.case = .a → MainFiber H χ) →
    ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      L.μ.W.Nonempty → L.μ.case = .b → MainFiber H χ

/-- **`rt:self-inner`.**  Marked reflection of the finer gives the prescribed fiber. -/
def SelfInner : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    Reflection L → MainFiber H χ

/-! ### Mixed finers -/

/-- **`rt:mixed-empty`.**  At a mixed finer with empty upper (`w = 0`), the prescribed fiber. -/
def MixedEmptyUpper : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.case.IsMixed → L.w = 0 → MainFiber H χ

/-- **Case (c) by whole rotation** (proof of `thm:recognition`, "normalize to case (d) by whole
rotation"). -/
def MixedCaseC : Prop :=
  (∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      L.μ.case = .d → MainFiber H χ) →
    ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      L.μ.case = .c → MainFiber H χ

/-- **`ph:finite-block`, `ph:mixed-native`, `ph:zero-matrix`.**  At a case-(d) finer with
`0 < w < r`, the first response matrix is nonzero, or the entire `GG` matrix is zero and the native
row word is closed under `+δ`, the foreign columns under `-δ`, with `r ∤ δ` and the returned row
`v` present. -/
def MixedZeroResponse (act : LandingData → Prop) : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.case = .d → 0 < L.w → act L ∨ ∃ s t : ℤ, L.μ.IsPhases s t ∧
      ¬ (L.μ.period.toNat : ℤ) ∣ L.δ ∧ L.μ.width ∈ mixRowSet L.μ.E L.μ.period.toNat ∧
      ShiftClosedOn (mixRowSet L.μ.E L.μ.period.toNat) L.μ.period.toNat L.δ (fun _ => True) ∧
      ShiftClosedOn (mixColSet L.μ.E L.μ.period.toNat t.toNat) L.μ.period.toNat (-L.δ)
        (fun x => x % Int.gcd (L.μ.period.toNat : ℤ) L.δ ≠
            t.toNat % Int.gcd (L.μ.period.toNat : ℤ) L.δ ∧
          x % Int.gcd (L.μ.period.toNat : ℤ) L.δ ≠ s.toNat % Int.gcd (L.μ.period.toNat : ℤ) L.δ)

/-- **`ph:first-response`, `ge:high-head`, `ph:vanishing`, `ge:zero-second-response`,
`ge:aligned-finish`.**  At a case-(d) finer with `0 < w < r` and a nonzero first response matrix:
the prescribed fiber, or an improving actual chart. -/
def MixedActiveExit (act : LandingData → Prop) : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.case = .d → 0 < L.w → act L → MainFiber H χ ∨ ImprovingChart L

end SkewRibbonRecognition
