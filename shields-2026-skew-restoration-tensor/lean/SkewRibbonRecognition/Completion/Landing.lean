-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Landing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Landing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Landing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseTree
import SkewRibbonRecognition.Reduction.ProbeSmall

/-!
# The nonliteral branch: landing, then ordinary-or-empty versus mixed

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, proof of `thm:recognition`), and `rt:lower-landing`,
`rt:preprocessing` of `sec:reduction`.

`LandsOn χ ψ L` says the landing data `L` is the common finer source of the original charts,
possibly after one whole rotation of both: `E = V ∘_μ J` is the inner of `χ`, `U = V' ∘_μ J` is
the inner of `ψ`, and the original upper width is that of `χ`.

* `RibbonInheritance` is the first paragraph of the proof: at equal periods the second outer is a
  ribbon and the widths agree.  It is not carried by `OriginalCharts`; every later branch takes
  its conclusion `RibbonWidth` as a hypothesis.
* `LowerLanding` is `rt:lower-landing`: the fiber conclusion, or a `CommonFiner` (`E = V ∘_μ J`,
  `U = V' ∘_μ J`, `s_V = s_V'`, minimum held on `E`).
* `Preprocessing` is `rt:preprocessing`: at a `CommonFiner`, the fiber conclusion, or landing data
  on the same mark in the narrow domain (`Comparison.LandingData` carries `w < r`, `w ≠ v`,
  `M ≥ 3`; the wide, boundary and line-finer cases are among those returning the fiber
  conclusion).  `landingReduction_of` combines the two.
* `OrdinaryEmptyBranch` and `MixedBranch` are the two halves of the finite comparison (the
  `Ordinary and empty finers` and `Mixed finers` paragraphs of the proof of `thm:recognition`).

`nonliteral_of_landing` assembles `NonliteralBranch` from these three.

Conventions, checked against `rt:lower-landing`.  `E` is the inner of the first original chart,
literally up to translation; only the second chart is rotated ("in the latter case rotate the
entire original chart of `H`"), and the target fiber is rotation-stable.  `w` is the width of the
first chart's upper mark, whose period is `Q = S - w`.  `OriginalCharts` is the paper's hypothesis and is not
exhibited.  `CommonFiner` carries source minimality on both `E` (held) and `U` (transported by
lower key invariance), as `rt:lower-landing` states; `Comparison.LandingData` records it on `E`
only.  No concrete `LandingData` is constructed here: its minimality field quantifies over all
proper legal charts of `E`.

Narrow domain.  `rt:preprocessing` leaves `J` nonline, `0 ≤ w < r`, `w ≠ v`, `M ≥ 3`; these are
`¬ LineInner L.μ`, `L.w_lt`, `L.w_ne`, `L.span_ge` of `Comparison.LandingData`, and `V ≠ V'`
up to translation is `L.ne`.  The cases `r ∣ Q`, `w > r`, `w = r` and the literal line finer
each return either the fiber conclusion or an actual proper chart of a held source or original
parent of strictly smaller score, which contradicts the minimum; they are the disjunct
`MainFiber H χ` of `Preprocessing`.  The `ph:*` and `ge:*` results are the inputs of the proofs of
`OrdinaryEmptyBranch` and `MixedBranch` and are not separate hypotheses of the assembly.

Split check against the paper.  The proof of `thm:recognition` has these steps in order:
period equality (`PeriodRigidity`); equal widths and ribbon `C` (hypothesis-level consequences
carried by `OriginalCharts`); factor readout and the literal or rotated inner (`LiteralBranch`);
`rt:domino-probe` (`DominoProbeLarge`, `DominoProbeSmall`); then the nonliteral comparison
(`LandingReduction`, `OrdinaryEmptyBranch`, `MixedBranch`).  Nothing else is used: the
paper's closing paragraph says every surviving branch returns the prescribed fiber.  The
literal split is `LiteralInner`, so `NonliteralBranch` is exactly the remainder.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonPeriod

/-- The consequences of period equality that precede the nonliteral comparison: the second outer
is a ribbon too (corner transport) and the two widths agree (the span formula). -/
def RibbonWidth (χ ψ : Chart) : Prop :=
  SkewGluing.Plan.IsRibbon ψ.D ∧ χ.ω.width = ψ.ω.width

/-- The derivation of `RibbonWidth` from `thm:recognition`'s hypotheses at equal periods (first
paragraph of the proof). -/
def RibbonInheritance : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    RibbonWidth χ ψ

/-- The data of `rt:common-finer`: actual proper source-minimal charts `E = V ∘_μ J`,
`U = V' ∘_μ J` with `s_V = s_V'`, where `E` is the inner of the first original chart, `U` the
inner of the second after at most one whole rotation of the second chart, and `w` the original
upper width. -/
structure CommonFiner (χ ψ : Chart) where
  μ : MarkedInner
  V : Diagram
  V' : Diagram
  w : ℕ
  legal : μ.IsLegal
  connV : IsConnectedSkew V
  connV' : IsConnectedSkew V'
  schur_eq : cellSchur V = cellSchur V'
  minimal : (⟨V, μ⟩ : Chart).IsSourceMinimal (μ.compose V)
  minimalU : (⟨V', μ⟩ : Chart).IsSourceMinimal (μ.compose V')
  rel : ∃ b : Bool, (∃ t, μ.compose V = translate t χ.ω.E) ∧
    (∃ t, μ.compose V' = translate t (if b then ψ.rotate else ψ).ω.E) ∧ χ.ω.width = w

/-- The landing data `L` is the common finer source of the original charts: `E = V ∘_μ J` is
the inner of `χ`, `U = V' ∘_μ J` the inner of `ψ` or of its whole rotation, and the original
upper width is that of `χ`. -/
def LandsOn (χ ψ : Chart) (L : Comparison.LandingData) : Prop :=
  ∃ b : Bool, (∃ t, L.E = translate t χ.ω.E) ∧
    (∃ t, L.U = translate t (if b then ψ.rotate else ψ).ω.E) ∧ χ.ω.width = L.w

/-- **`rt:lower-landing`.**  Either the prescribed-fiber conclusion already holds, or the two
original inners have a common finer source. -/
def LowerLanding : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    RibbonWidth χ ψ → MainFiber H χ ∨ Nonempty (CommonFiner χ ψ)

/-- **`rt:preprocessing`.**  At a common finer source the theorem is reduced to the narrow
domain `J` nonline, `0 ≤ w < r`, `w ≠ v`: either the fiber conclusion holds, or there is landing
data on the same mark, of area below `n`. -/
def Preprocessing : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    RibbonWidth χ ψ → ∀ C : CommonFiner χ ψ,
      MainFiber H χ ∨ ∃ L : Comparison.LandingData, L.μ = C.μ ∧ ¬ LineInner L.μ ∧
        LandsOn χ ψ L ∧ L.E.card < n

/-- `rt:lower-landing` followed by `rt:preprocessing`. -/
def LandingReduction : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    RibbonWidth χ ψ → ¬ LiteralInner χ ψ → ¬ DominoCase F χ →
    MainFiber H χ ∨ ∃ L : Comparison.LandingData, ¬ LineInner L.μ ∧ LandsOn χ ψ L ∧ L.E.card < n

theorem landingReduction_of (h1 : LowerLanding) (h2 : Preprocessing) : LandingReduction := by
  intro n F H χ ψ h hp hrw _ _
  rcases h1 n F H χ ψ h hp hrw with hf | ⟨⟨C⟩⟩
  · exact Or.inl hf
  · rcases h2 n F H χ ψ h hp hrw C with hf | ⟨L, _, hl, hon, hc⟩
    · exact Or.inl hf
    · exact Or.inr ⟨L, hl, hon, hc⟩

/-- The finite comparison at a nonline ordinary or empty finer. -/
def OrdinaryEmptyBranch : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    RibbonWidth χ ψ → ∀ L : Comparison.LandingData, ¬ LineInner L.μ → LandsOn χ ψ L →
      L.E.card < n → ¬ L.μ.case.IsMixed → MainFiber H χ

/-- The finite comparison at a nonline mixed finer. -/
def MixedBranch : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    RibbonWidth χ ψ → ∀ L : Comparison.LandingData, ¬ LineInner L.μ → LandsOn χ ψ L →
      L.E.card < n → L.μ.case.IsMixed → MainFiber H χ

/-- The nonliteral branch from landing and the two finite comparisons. -/
theorem nonliteral_of_landing (hr : RibbonInheritance) (hl : LandingReduction)
    (ho : OrdinaryEmptyBranch) (hm : MixedBranch) : NonliteralBranch := by
  intro n F H χ ψ h hp hlit hdom
  have hrw := hr n F H χ ψ h hp
  rcases hl n F H χ ψ h hp hrw hlit hdom with hf | ⟨L, hline, hon, hcard⟩
  · exact hf
  · by_cases hmix : L.μ.case.IsMixed
    · exact hm n F H χ ψ h hp hrw L hline hon hcard hmix
    · exact ho n F H χ ψ h hp hrw L hline hon hcard hmix

/-- **`thm:recognition`** from period rigidity, the literal and domino cases, landing, and the two
finite comparisons. -/
theorem recognition_of_landing (hp : PeriodRigidity) (hr : RibbonInheritance)
    (hl : LiteralBranch) (hd : DominoProbeLarge) (hs : DominoProbeSmall)
    (h1 : LowerLanding) (h2 : Preprocessing)
    (ho : OrdinaryEmptyBranch) (hm : MixedBranch) : Recognition :=
  recognition_of_branches hp hl hd hs
    (nonliteral_of_landing hr (landingReduction_of h1 h2) ho hm)

/-- `thm:recognition` with the domino probes discharged. -/
theorem recognition_of_landing_probed (hp : PeriodRigidity) (hr : RibbonInheritance)
    (hl : LiteralBranch) (h1 : LowerLanding) (h2 : Preprocessing)
    (ho : OrdinaryEmptyBranch) (hm : MixedBranch) : Recognition :=
  recognition_of_landing hp hr hl dominoProbeLarge dominoProbeSmall h1 h2 ho hm

end SkewRibbonRecognition
