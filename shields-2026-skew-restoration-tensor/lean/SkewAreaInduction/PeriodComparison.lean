-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/PeriodComparison.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/PeriodComparison.lean (dependency closure of the cell admission)
import SkewMarkedFactor.DiscreteComparison
import SkewPeriodComparison.PrimitiveParallelFinish
import SkewAreaInduction.JointInduction
import SkewRibbonPeriod.Main.PeriodRigidityUnconditional
import SkewRibbonRecognition.Children.RecognitionMarked

/-!
# Period comparison: the ribbon-outer and discrete-outer cases

Formalizes the period-comparison residuals R3-a, R3-b, R4 and R5 in «Period comparison» of
`outline.txt`, over the objects of `SkewGluing`.

Two source-minimal charts `F = D ∘_ω E` and `H = C ∘_η U` of Schur-equal connected diagrams of
area `n + 1`, with the joint package `J(n)` below, are compared by period.  The cases are split by
the larger-period outer `D`: a ribbon (empty interior) or a discrete interior (isolated cells).

* `jointBelow_succ_iff`: the package `JointBelow (n + 1)` of the ribbon-period formalization is the
  joint package `J(n)` of `SkewAreaInduction.JointInduction`.
* `ribbon_period_rigidity` (**R3-a**, proved): with a ribbon larger-period outer and no proper
  line-inner chart in the class, the periods agree
  (`shields-2026-skew-ribbon-period.tex#thm:main`).
* `ribbonRecognition` (**R3-b**): the periods agree and the second diagram lies in the
  prescribed full fiber.  `ribbonEqualPeriodRecognition` is its equal-period specialization.
* `primitivePeriodComparison` (**R4**, primitive empty comparison, proved).
* `DiscreteOuterEqualPeriod` (**R5**), its strengthening `DiscreteEqualPeriodStrong` (lower keys
  and the two displayed inners nonline; rotation mates and equal keys), and
  `discreteTransportProbes` (part (ii) of
  `shields-2026-skew-marked-factor.tex#thm:discrete-transport`).  `KeyAssembly` proves R5 from
  those probes.

Sorry-free.
-/

namespace SkewAreaInduction

open SkewGluing

/-! ### The package of the ribbon-period formalization -/

/-- `JointBelow (n + 1)`, the package `𝖩_{<n+1}` of
`shields-2026-skew-ribbon-period.tex#def:joint`, is the joint package `J(n)`.
The two quantify over the same classes because area
is constant on a connected Schur class (`card_eq_of_cellSchur_eq`). -/
theorem jointBelow_succ_iff (n : ℕ) : SkewRibbonPeriod.JointBelow (n + 1) ↔ JointPackage n := by
  constructor
  · intro hJ
    have hAt : ∀ F : Diagram, IsConnectedSkew F → F.card ≤ n →
        SkewRibbonPeriod.JointAt (cellSchur F) := fun F hF hFn =>
      hJ (cellSchur F) fun G hG => by
        rw [← card_eq_of_cellSchur_eq hF hG.1 hG.2.symm]; omega
    have hR : RestoreLE n := fun F G hF hG h hFn hch =>
      (hAt F hF hFn).1 ⟨F, ⟨hF, rfl⟩, hch⟩ G ⟨hG, h.symm⟩
    have hE : ExistsLE n := fun F G hF hG h hFn hrot => by
      obtain ⟨K, ⟨hK, hKP⟩, hch⟩ :=
        (hAt F hF hFn).2.1 ⟨F, G, ⟨hF, rfl⟩, ⟨hG, h.symm⟩, hrot⟩
      exact ⟨K, hK, hKP, hch⟩
    refine ⟨(terminalRigidityLE_iff n).mpr ⟨hR, hE⟩, ?_⟩
    intro F G hF hG h hFn hchF hchG χ χ' hχ hχ'
    exact (hAt F hF hFn).2.2 F G ⟨hF, rfl⟩ ⟨hG, h.symm⟩ hchF hchG χ χ' hχ hχ'
  · rintro ⟨hTR, hK⟩ P hP
    obtain ⟨hR, hE⟩ := (terminalRigidityLE_iff n).mp hTR
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨F, ⟨hF, rfl⟩, hch⟩ G ⟨hG, hGP⟩
      exact hR F G hF hG hGP.symm (Nat.lt_succ_iff.mp (hP F ⟨hF, rfl⟩)) hch
    · rintro ⟨F, G, ⟨hF, rfl⟩, ⟨hG, hGP⟩, hrot⟩
      obtain ⟨K, hK, hKF, hch⟩ := hE F G hF hG hGP.symm (Nat.lt_succ_iff.mp (hP F ⟨hF, rfl⟩)) hrot
      exact ⟨K, ⟨hK, hKF⟩, hch⟩
    · rintro F G ⟨hF, rfl⟩ ⟨hG, hGP⟩ hchF hchG χ χ' hχ hχ'
      exact hK F G hF hG hGP.symm (Nat.lt_succ_iff.mp (hP F ⟨hF, rfl⟩)) hchF hchG χ χ' hχ hχ'

/-! ### R3-a: ribbon-outer period rigidity -/

/-- **R3-a, ribbon-outer period rigidity** (`thm:main` of `shields-2026-skew-ribbon-period.tex`).
Assume `J(n)`.  Let `F`, `H` be Schur-equal of area `n + 1`, with source-minimal charts `χ`, `χ'`
of periods `p ≥ q`, the outer of `χ` a ribbon (empty interior), and no member of the class with a
proper line-inner chart.  Then `p = q`. -/
theorem ribbon_period_rigidity {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointPackage n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G →
      ¬ SkewRibbonPeriod.HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : SkewRibbonPeriod.interior χ.D = ∅) :
    χ.period = χ'.period :=
  SkewRibbonPeriod.period_rigidity_unconditional ((jointBelow_succ_iff n).mpr hJ) hline hs hn hF
    hH hpq hD

/-! ### R3-b: ribbon-outer recognition -/

/-- **R3-b at equal periods**, the fiber conclusion of
`shields-2026-skew-ribbon-recognition.tex#thm:recognition`. -/
def RibbonEqualPeriodRecognition : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart), JointPackage n →
    (∀ G : Diagram, connectedClass (cellSchur F) G →
      ¬ SkewRibbonPeriod.HasProperLineInnerChart G) →
    cellSchur F = cellSchur H → F.card = n + 1 → χ.IsSourceMinimal F → χ'.IsSourceMinimal H →
    χ'.period ≤ χ.period → SkewRibbonPeriod.interior χ.D = ∅ → χ.period = χ'.period →
    H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)

/-- **R3-b, ribbon-outer recognition** (`shields-2026-skew-ribbon-recognition.tex#thm:recognition`):
the periods agree and `H ∈ 𝓕(ω, s_D)`. -/
def RibbonRecognition : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart), JointPackage n →
    (∀ G : Diagram, connectedClass (cellSchur F) G →
      ¬ SkewRibbonPeriod.HasProperLineInnerChart G) →
    cellSchur F = cellSchur H → F.card = n + 1 → χ.IsSourceMinimal F → χ'.IsSourceMinimal H →
    χ'.period ≤ χ.period → SkewRibbonPeriod.interior χ.D = ∅ →
    χ.period = χ'.period ∧ H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)

/-- The ribbon-recognition theorem in the area convention of the classification induction. -/
theorem ribbonRecognition : RibbonRecognition := by
  intro n F H χ ψ hJ hline hs hn hF hH hpq hD
  have hconn := hF.1.1
  exact SkewRibbonRecognition.recognition_final_marked (n + 1) F H χ ψ
    { joint := (jointBelow_succ_iff n).mpr hJ
      area := hn
      schur := hs
      minF := hF
      minH := hH
      ribbon := ⟨hconn, (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hconn.1).mp hD⟩
      noLine := hline
      periods := hpq }

/-- The prescribed full fiber at equal periods. -/
theorem ribbonEqualPeriodRecognition : RibbonEqualPeriodRecognition := by
  intro n F H χ ψ hJ hline hs hn hF hH hpq hD _
  exact (ribbonRecognition n F H χ ψ hJ hline hs hn hF hH hpq hD).2

/-! ### R4: discrete-outer period comparison -/

/-- A diagram has *discrete interior* when no two cells of its southeast interior are adjacent:
every interior component is a single cell.  The empty interior is allowed. -/
def HasDiscreteInterior (D : Diagram) : Prop :=
  ∀ x ∈ SkewRibbonPeriod.interior D, ∀ y ∈ SkewRibbonPeriod.interior D, ¬ CellAdj x y

/-- **Primitive period comparison** (`shields-2026-skew-period-comparison.tex#thm:primitive-lcm`).
For coprime `a > b ≥ 2` and `g ≥ 1` there are no
Schur-equal proper source-minimal empty-mark charts `F = D ∘_∅ E`, `H = C ∘_∅ U` with nonline
inners, ribbon outers, `N_E = a g`, `N_U = b g`, `|D| = b` and `|C| = a`. -/
def PrimitivePeriodComparison : Prop :=
  ∀ (a b g : ℕ), b < a → 2 ≤ b → Nat.Coprime a b → 1 ≤ g →
    ∀ (F H : Diagram) (χ ψ : Chart), χ.IsSourceMinimal F → ψ.IsSourceMinimal H →
      cellSchur F = cellSchur H → χ.ω.IsEmptyMark → ψ.ω.IsEmptyMark →
      ¬ (IsRowDiagram χ.ω.E ∨ IsColumnDiagram χ.ω.E) →
      ¬ (IsRowDiagram ψ.ω.E ∨ IsColumnDiagram ψ.ω.E) →
      SkewRibbonPeriod.interior χ.D = ∅ → SkewRibbonPeriod.interior ψ.D = ∅ →
      span χ.ω.E = a * g → span ψ.ω.E = b * g → χ.D.card = b → ψ.D.card = a → False

/-- The primitive comparison in the classification's chart placement convention. -/
theorem primitivePeriodComparison : PrimitivePeriodComparison := by
  intro a b g hab hb hcop _ F H χ ψ hχ hψ hs hω hη hnχ hnψ hD hC hE hU hDb hCa
  have literalMinimum {K : Diagram} {σ : Chart} (h : σ.IsSourceMinimal K) :
      σ.IsSourceMinimal σ.parent := by
    obtain ⟨z, hz⟩ := h.2.1
    exact (Chart.isSourceMinimal_translate_iff σ σ.parent z).mp (hz ▸ h)
  have hχR := SkewRibbonPeriod.isRibbon_of_card_eq_span hχ.1.1
    ((SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hχ.1.1.1).mp hD)
  have hψR := SkewRibbonPeriod.isRibbon_of_card_eq_span hψ.1.1
    ((SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hψ.1.1.1).mp hC)
  have hparents : cellSchur χ.parent = cellSchur ψ.parent := by
    obtain ⟨z, hz⟩ := hχ.2.1
    obtain ⟨w, hw⟩ := hψ.2.1
    simpa only [hz, hw, cellSchur_translate] using hs
  exact SkewPeriodComparison.PrimitiveParallelFinish.primitive_lcm
    (literalMinimum hχ) (literalMinimum hψ) ⟨hχ.1.2.2.2, hω.1⟩ ⟨hψ.1.2.2.2, hη.1⟩
    hnχ hnψ hχR hψR hb hab hcop hDb hCa hE hU hparents

/-! ### R5: discrete-outer equal-period comparison -/

/-- **R5, discrete-outer equal-period key equality** (`lem:r5-finish`), as consumed by the key
assembly.  Assume `J(n)`.  Let `F`, `H` be Schur-equal of area `n + 1`, with source-minimal charts
`χ`, `ψ` of a common period, no member of the class with a proper line-inner chart, and the outer
of `χ` with nonempty discrete interior.  Then the keys agree. -/
def DiscreteOuterEqualPeriod : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), JointPackage n →
    (∀ G : Diagram, connectedClass (cellSchur F) G →
      ¬ SkewRibbonPeriod.HasProperLineInnerChart G) →
    cellSchur F = cellSchur H → F.card = n + 1 → χ.IsSourceMinimal F → ψ.IsSourceMinimal H →
    ψ.period = χ.period → HasDiscreteInterior χ.D → (SkewRibbonPeriod.interior χ.D).Nonempty →
    χ.key = ψ.key

/-- **R5, strong form** (`lem:r5-finish`).  Assume `K_{≤n}`.  Let `F`, `H` be Schur-equal of area
`n + 1`, with source-minimal charts `χ = (D, ω)`, `ψ = (C, η)` of a common period, nonline inners
`E`, `U`, and `D^-` nonempty and discrete.  Then `U` is a translate of `E` or `E*`, and the keys
agree. -/
def DiscreteEqualPeriodStrong (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ ψ : Chart), KeyInvarianceLE n →
    cellSchur F = cellSchur H → F.card = n + 1 → χ.IsSourceMinimal F → ψ.IsSourceMinimal H →
    ψ.period = χ.period → ¬ LineInner χ.ω → ¬ LineInner ψ.ω →
    HasDiscreteInterior χ.D → (SkewRibbonPeriod.interior χ.D).Nonempty →
    RotationMates χ.ω.E ψ.ω.E ∧ χ.key = ψ.key

/-- **The discrete-outer probes** (part (ii) of
`shields-2026-skew-marked-factor.tex#thm:discrete-transport`).  Let `F = D ∘_ω E` and
`H = C ∘_η U` be proper legal
charts of a common period `p`, with `s_F = s_H` and `D^-` nonempty and discrete.  Then there are
connected outers `X`, `X'` with at least two cells such that `s_{X ∘_ω E} = s_{X' ∘_η U}` and
`|X ∘_ω E| ≤ |F| - p`.  No lower-area induction is needed. -/
def DiscreteTransportProbes : Prop :=
  ∀ (F H : Diagram) (χ ψ : Chart), cellSchur F = cellSchur H →
    χ.IsProperLegal → χ.IsChartOf F → ψ.IsProperLegal → ψ.IsChartOf H →
    ψ.period = χ.period → HasDiscreteInterior χ.D → (SkewRibbonPeriod.interior χ.D).Nonempty →
    ∃ X X' : Diagram, IsConnectedSkew X ∧ 2 ≤ X.card ∧ IsConnectedSkew X' ∧ 2 ≤ X'.card ∧
      cellSchur (χ.ω.compose X) = cellSchur (ψ.ω.compose X') ∧
      (χ.ω.compose X).card + χ.period.toNat ≤ F.card

/-- The marked-factor transport theorem supplies both proper probes and the area drop. -/
theorem discreteTransportProbes : DiscreteTransportProbes := by
  intro F H χ ψ hs hχ hF hψ hH hp hdisc hne
  have hχ' : χ.IsProperReadoutLegal := ⟨hχ.1, hχ.2.1, hχ.2.2.1, hχ.2.2.2.readoutLegal⟩
  have hψ' : ψ.IsProperReadoutLegal := ⟨hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.readoutLegal⟩
  obtain ⟨hpair, _, _, hsmall⟩ :=
    (SkewMarkedFactor.discrete_transport hχ' hψ' hF hH hdisc hne hs.symm hp).2.2.1
  exact ⟨_, _, hpair.properLeft.1, hpair.properLeft.2.1, hpair.properRight.1,
    hpair.properRight.2.1, hpair.schurEq, hsmall⟩

end SkewAreaInduction
