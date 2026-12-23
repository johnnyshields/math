-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Charts/GluingInputs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Charts/GluingInputs.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Charts/GluingInputs.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.OuterIndependent
import SkewRibbonPeriod.LocalData

/-!
# Fibers, gauges and source minimality

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Marked charts and strict descent"
(`sec:charts`; `eq:gauge`, `prop:gluing-inputs`, `eq:holes`, `eq:cap-table`).

The four inputs of `prop:gluing-inputs` and the gauge identity are stated as the paper does and
proved from the full-mark results of `SkewGluing` and the outer-independent minimality lemma of
the ribbon-period package.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonPeriod MarkedInner

/-- **`eq:gauge`.**  At an ordinary double marking of one inner, the two readings of a composition
differ by the antitransposition of the outer, and the full fibers are exchanged by `ι`. -/
theorem gauge {ωa ωb : MarkedInner} (hE : ωa.E = ωb.E) (ha : ωa.case = .a)
    (hb : ωb.case = .b) (hv : ωa.v = ωb.v + eCell) :
    (∀ {D : Diagram}, D.Nonempty → ωa.compose D = ωb.compose (antitranspose D)) ∧
    ∀ Q : Lambda, fiberClass cellSchur ωa Q = fiberClass cellSchur ωb (schurInvolution Q) :=
  ⟨fun hD => MarkedInner.compose_antitranspose_gauge hD hE ha hb hv,
    fun Q => fiberClass_gauge hE ha hb hv Q⟩

/-- **`prop:gluing-inputs` (1).**  Two proper charts of the same parent with equal periods define
the same full fiber; on one composite, two legal marks of equal period are translates or the two
ordinary gauges. -/
theorem gluing_inputs_equal_period {χ₁ χ₂ : Chart} {F : Diagram} (h₁ : χ₁.IsProperLegal)
    (h₂ : χ₂.IsProperLegal) (hF₁ : χ₁.IsChartOf F) (hF₂ : χ₂.IsChartOf F)
    (hq : χ₁.period = χ₂.period) :
    fiberClass cellSchur χ₁.ω (cellSchur χ₁.D) = fiberClass cellSchur χ₂.ω (cellSchur χ₂.D) :=
  Chart.IsProperLegal.equal_periods_same_fiber h₁ h₂ hF₁ hF₂ hq

/-- **`prop:gluing-inputs` (1), the marks.** -/
theorem gluing_inputs_marks {ω ω' : MarkedInner} {D D' : Diagram} (h : ω.IsLegal)
    (h' : ω'.IsLegal) (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (hq : ω'.period = ω.period) {t : ℤ × ℤ}
    (hF : ω'.compose D' = SkewGluing.translate t (ω.compose D)) :
    ∃ δ : ℤ × ℤ, ω'.E = SkewGluing.translate δ ω.E ∧
      (ω' = ω.translate δ ∨
        (0 < ω.width ∧
          ((ω.case = .a ∧ ω'.case = .b ∧ ω.v = ω'.v + eCell) ∨
            (ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ω.v + eCell)))) :=
  IsLegal.equal_periods_cases h h' hD hD' hq hF

/-- **`prop:gluing-inputs` (2).**  If `U = V ∘_ω E` and a legal mark `η` on `U` has displacement of
content divisible by the period of `ω`, there is a descended legal mark `μ` on `V` through which
composition through `η` reassociates to composition through `ω`. -/
theorem gluing_inputs_descent {ω η : MarkedInner} {V : Diagram} (hω : ω.IsLegal)
    (hV : IsConnectedSkew V) (hη : η.IsLegal) (hU : η.E = ω.compose V) {a : ℤ}
    (ha : content η.v = a * ω.period) :
    ∃ (μ : MarkedInner) (γ : Diagram → Diagram), IsReassociation ω η V μ γ :=
  IsLegal.aligned hω hV hη hU ha

/-- **`prop:gluing-inputs` (3).**  If a chart of a parent is source-minimal, every proper chart of
that parent has its fiber contained in the prescribed fiber. -/
theorem gluing_inputs_domination {P : Lambda} {F : Diagram} (hF : connectedClass P F)
    {χ : Chart} (hχ : χ.IsSourceMinimal F) {χ' : Chart} (h' : χ'.IsProperLegal)
    (c' : χ'.IsChartOf F) :
    fiberClass cellSchur χ'.ω (cellSchur χ'.D) ⊆ fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  ((source_minimal_domination P ⟨F, hF⟩ χ hχ).1 χ' h' c')

/-- **`prop:gluing-inputs` (4).**  If the inner of a source-minimal chart is not a line, changing
its outer to any connected proper outer preserves source minimality, and its period divides every
proper period of the new parent. -/
theorem gluing_inputs_outer {χ : Chart} (hχ : χ.IsSourceMinimal χ.parent)
    (hnl : ¬ LineInner χ.ω) {V : Diagram} (hV : IsConnectedSkew V) (hVcard : 2 ≤ V.card) :
    (⟨V, χ.ω⟩ : Chart).IsSourceMinimal (χ.ω.compose V) ∧
    ∀ {ψ : Chart}, ψ.IsProperLegal → ψ.IsChartOf (χ.ω.compose V) → χ.period ∣ ψ.period :=
  ⟨hχ.outer_independent hnl hV hVcard, fun hψ cψ => hχ.outer_period_dvd hnl hV hVcard hψ cψ⟩

end SkewRibbonRecognition
