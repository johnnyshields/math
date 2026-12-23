-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/RootedTransport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/RootedTransport.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/RootedTransport.lean (dependency closure of the cell admission)
import GluingCore.MinimalFibers.Key
import GluingCore.OlsonHarris.Frontier
import SkewCornerDescent.SourceMinimal

/-!
# Rooted transport

Formalizes `shields-2026-skew-period-comparison.tex`, «Rooted transport and conditional
comparison» (`sec:assembly`: `prop:rooted-interface`, clause (2) of `prop:conditional-coverage`)
and the rooted finish `lem:oo-rooted-finish` of «Positive ordinary comparison»
(`sec:positive-oo`).

The lower-area assertions of `def:lower-package` are stated on one connected Schur class:
terminal rigidity and rooted-key invariance are `GluingCore.TerminalRigidity` and
`GluingCore.RootedKeyInvariance`; restoration and existence are `RootRestoration` and
`RootExistence` below.  Source-minimal domination, the component-key criterion and the
Olson-Harris composition theorem enter through their proofs in `GluingCore`, so none is a
hypothesis.  The rooted finish takes rooted-key invariance at the probe's class as its only
lower input, exactly as the paper's finish does.

Sorry-free.
-/

namespace SkewPeriodComparison

open GluingCore

/-! ### The lower assertions on one class -/

/-- **Restoration** on the connected class of `P`: if one member is rooted, every member is. -/
def RootRestoration (P : Lambda) : Prop :=
  (∃ F, connectedClass P F ∧ HasProperChart F) → ∀ G, connectedClass P G → HasProperChart G

/-- **Existence** on the connected class of `P`: a nonrotation class has a rooted member. -/
def RootExistence (P : Lambda) : Prop :=
  (∃ F G, connectedClass P F ∧ connectedClass P G ∧ ¬ RotationMates F G) →
    ∃ F, connectedClass P F ∧ HasProperChart F

/-- The rooted fiber identity `[F]_rooted = 𝓕_χ` at every rooted source of the class of `P`. -/
def RootedFiberIdentity (P : Lambda) : Prop :=
  ∀ (F : Diagram) (χ : Chart), connectedClass P F → χ.IsSourceMinimal F →
    ∀ G, (connectedClass P G ∧ HasProperChart G) ↔ G ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)

/-- The full fiber identity `[F] = 𝓕_χ` at every rooted source of the class of `P`. -/
def FullFiberIdentity (P : Lambda) : Prop :=
  ∀ (F : Diagram) (χ : Chart), connectedClass P F → χ.IsSourceMinimal F →
    ∀ G, connectedClass P G ↔ G ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)

/-- Rootedness passes between rotation mates. -/
theorem hasProperChart_of_rotationMates {F G : Diagram} (h : RotationMates F G)
    (hG : HasProperChart G) : HasProperChart F := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact (hasProperChart_translate_iff t).mp hG
  · have := ((hasProperChart_translate_iff t).mp hG).rotate
    rwa [GluingCore.rotate_rotate] at this

/-- Every member of the fiber of a source-minimal chart lies in the class and is rooted. -/
theorem fiber_subset_rooted {P : Lambda} {F : Diagram} {χ : Chart} (hF : connectedClass P F)
    (hχ : χ.IsSourceMinimal F) {G : Diagram}
    (hG : G ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)) :
    connectedClass P G ∧ HasProperChart G := by
  have hc := hχ.fiberClass_subset_connectedClass olsonHarrisComposition hG
  rw [hF.2] at hc
  obtain ⟨χ', h', c', -, -⟩ := exists_chart_of_mem_fiberClass hχ.1.2.2.2 hχ.1.2.2.1 hG
  exact ⟨hc, χ', h', c'⟩

/-- Two members of one proper fiber lie in one component of the common-factor graph. -/
theorem reachable_of_mem_fiber {P : Lambda} {F H : Diagram} (hF : connectedClass P F)
    (hH : connectedClass P H) {χ : Chart} (hχ : χ.IsProperLegal)
    (hFm : F ∈ fiberClass cellSchur χ.ω (cellSchur χ.D))
    (hHm : H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)) :
    (classGraph (connectedClass P)).Reachable (classOf ⟨F, hF⟩) (classOf ⟨H, hH⟩) := by
  by_cases heq : classOf (⟨F, hF⟩ : {F : Diagram // connectedClass P F}) = classOf ⟨H, hH⟩
  · rw [heq]
  · refine SimpleGraph.Adj.reachable ?_
    rw [classGraph_adj_iff]
    refine fiberClass_hasCommonFinalFactor hχ.2.2.2 hχ.2.2.1 hFm hHm ?_
    rintro ⟨t, ht⟩
    exact heq (classOf_eq_iff.mpr ⟨t, ht⟩)

/-! ### `prop:rooted-interface` -/

/-- **`prop:rooted-interface`, first clause.**  On a connected class, terminal rigidity is
equivalent to restoration together with existence. -/
theorem terminalRigidity_iff (P : Lambda) :
    TerminalRigidity P ↔ RootRestoration P ∧ RootExistence P := by
  constructor
  · intro hTR
    refine ⟨?_, ?_⟩
    · rintro ⟨F, hF, hFr⟩ G hG
      by_contra hGr
      exact hGr (hasProperChart_of_rotationMates (hTR G F hG hF hGr) hFr)
    · rintro ⟨F, G, hF, hG, hn⟩
      by_contra hno
      push Not at hno
      exact hn (hTR F G hF hG (hno F hF))
  · rintro ⟨hR, hE⟩ F G hF hG hFc
    by_contra hn
    obtain ⟨H, hH, hHr⟩ := hE ⟨F, G, hF, hG, hn⟩
    exact hFc (hR ⟨H, hH, hHr⟩ F hF)

/-- **`prop:rooted-interface`, the rooted identity.**  Rooted-key invariance on a class is
equivalent to `[F]_rooted = 𝓕_χ` at every rooted source and every source-minimal chart. -/
theorem rootedKeyInvariance_iff (P : Lambda) :
    RootedKeyInvariance P ↔ RootedFiberIdentity P := by
  constructor
  · intro hK F χ hF hχ G
    refine ⟨fun ⟨hG, hGr⟩ => ?_, fun hG => fiber_subset_rooted hF hχ hG⟩
    obtain ⟨χ', hχ'⟩ := exists_isSourceMinimal_of_rooted hGr
    have hk := hK F G hF hG ⟨χ, hχ.1, hχ.2.1⟩ hGr χ χ' hχ hχ'
    rw [fiberClass_eq_of_key_eq hk]
    exact hχ'.1.mem_fiberClass_parent hχ'.2.1
  · intro hI F H hF hH _ _ χ χ' hχ hχ'
    have hHm := (hI F χ hF hχ H).mp ⟨hH, ⟨χ', hχ'.1, hχ'.2.1⟩⟩
    have hFm := hχ.1.mem_fiberClass_parent hχ.2.1
    exact (component_key_iff olsonHarrisComposition hF hH hχ hχ').mpr
      (reachable_of_mem_fiber hF hH hχ.1 hFm hHm)

/-- **`prop:rooted-interface`, the full identity.**  Restoration together with rooted-key
invariance on a class is equivalent to `[F] = 𝓕_χ` at every rooted source. -/
theorem restoration_and_key_iff (P : Lambda) :
    RootRestoration P ∧ RootedKeyInvariance P ↔ FullFiberIdentity P := by
  rw [rootedKeyInvariance_iff]
  constructor
  · rintro ⟨hR, hI⟩ F χ hF hχ G
    exact ⟨fun hG => (hI F χ hF hχ G).mp ⟨hG, hR ⟨F, hF, χ, hχ.1, hχ.2.1⟩ G hG⟩,
      fun hG => (fiber_subset_rooted hF hχ hG).1⟩
  · intro hI
    refine ⟨?_, ?_⟩
    · rintro ⟨F, hF, hFr⟩ G hG
      obtain ⟨χ, hχ⟩ := exists_isSourceMinimal_of_rooted hFr
      exact (fiber_subset_rooted hF hχ ((hI F χ hF hχ G).mp hG)).2
    · intro F χ hF hχ G
      exact ⟨fun hG => (hI F χ hF hχ G).mp hG.1, fun hG => fiber_subset_rooted hF hχ hG⟩

/-! ### `lem:oo-rooted-finish` -/

theorem isRowDiagram_rotate {E : Diagram} :
    IsRowDiagram (GluingCore.rotate E) ↔ IsRowDiagram E := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨-r, fun x hx => ?_⟩
    have := hr (-x) (mem_rotate.mpr (by rwa [neg_neg]))
    simp only [Prod.fst_neg] at this
    omega
  · rintro ⟨r, hr⟩
    refine ⟨-r, fun x hx => ?_⟩
    have := hr (-x) (mem_rotate.mp hx)
    simp only [Prod.fst_neg] at this
    omega

theorem isColumnDiagram_rotate {E : Diagram} :
    IsColumnDiagram (GluingCore.rotate E) ↔ IsColumnDiagram E := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨-r, fun x hx => ?_⟩
    have := hr (-x) (mem_rotate.mpr (by rwa [neg_neg]))
    simp only [Prod.snd_neg] at this
    omega
  · rintro ⟨r, hr⟩
    refine ⟨-r, fun x hx => ?_⟩
    have := hr (-x) (mem_rotate.mp hx)
    simp only [Prod.snd_neg] at this
    omega

/-- Rotation preserves the line property of an inner. -/
theorem lineInner_rotate {ω : MarkedInner} : LineInner ω.rotate ↔ LineInner ω := by
  change IsRowDiagram (GluingCore.rotate ω.E) ∨ IsColumnDiagram (GluingCore.rotate ω.E) ↔ _
  rw [isRowDiagram_rotate, isColumnDiagram_rotate]
  rfl

/-- **`lem:oo-rooted-finish`.**  Let `χ = (D, ω)` be a source-minimal chart of its parent with
nonline inner `E` and period `p`, let `J` be a connected outer with `|J| ≥ 2`, and let `ψ`
be any proper legal chart, of period `q`, whose parent is Schur-equal to the probe
`X = J ∘_ω E`.  If rooted-key invariance holds on the class of `X`, then `p ∣ q`.

No source minimum or nonlinearity is required of `ψ`.  The transferred period-`p` chart of the
literal parent of `ψ` is shown source-minimal by comparing scores through the two fibers, and
same-parent divisibility finishes; neither restoration nor existence is used. -/
theorem rooted_finish {χ : Chart} (hχ : χ.IsSourceMinimal χ.parent) (hnl : ¬ LineInner χ.ω)
    {J : Diagram} (hJ : IsConnectedSkew J) (hJcard : 2 ≤ J.card)
    {ψ : Chart} (hψ : ψ.IsProperLegal)
    (hs : cellSchur (χ.ω.compose J) = cellSchur ψ.parent)
    (hRI : RootedKeyInvariance (cellSchur (χ.ω.compose J))) :
    χ.period ∣ ψ.period := by
  have hXmin : (⟨J, χ.ω⟩ : Chart).IsSourceMinimal (χ.ω.compose J) :=
    hχ.outer_independent hnl hJ hJcard
  have hXc : connectedClass (cellSchur (χ.ω.compose J)) (χ.ω.compose J) :=
    ⟨hχ.1.2.2.2.isConnectedSkew_compose hJ, rfl⟩
  have hYc : connectedClass (cellSchur (χ.ω.compose J)) ψ.parent :=
    ⟨hψ.2.2.2.isConnectedSkew_compose hψ.1, hs.symm⟩
  have hYr : HasProperChart ψ.parent := ⟨ψ, hψ, 0, translate_zero.symm⟩
  obtain ⟨τ, hτ⟩ := exists_isSourceMinimal_of_rooted hYr
  have hk := hRI _ _ hXc hYc ⟨_, hXmin.1, hXmin.2.1⟩ hYr _ τ hXmin hτ
  have hfib := fiberClass_eq_of_key_eq hk
  have hYm : ψ.parent ∈ fiberClass cellSchur (⟨J, χ.ω⟩ : Chart).ω
      (cellSchur (⟨J, χ.ω⟩ : Chart).D) := by
    rw [hfib]
    exact hτ.1.mem_fiberClass_parent hτ.2.1
  have hXm : χ.ω.compose J ∈ fiberClass cellSchur τ.ω (cellSchur τ.D) := by
    rw [← hfib]
    exact hXmin.1.mem_fiberClass_parent hXmin.2.1
  obtain ⟨χ', h', c', hω', -, hp'⟩ := exists_transfer_chart hXmin.1 hYm
  obtain ⟨τ', hτ', cτ', -, -, hpτ'⟩ := exists_transfer_chart hτ.1 hXm
  have hspan : span (χ.ω.compose J) = span ψ.parent :=
    span_eq_of_cellSchur_eq hXc.1 hYc.1 hs
  have hsc₁ : χ'.score = (⟨J, χ.ω⟩ : Chart).score := by
    rw [h'.score_eq c', hXmin.1.score_eq hXmin.2.1, hp', hspan]
  have hsc₂ : τ'.score = τ.score := by
    rw [hτ'.score_eq cτ', hτ.1.score_eq hτ.2.1, hpτ', hspan]
  have hmin' : χ'.IsSourceMinimal ψ.parent := by
    refine ⟨h', c', fun χ'' h'' c'' => ?_⟩
    calc χ'.score = (⟨J, χ.ω⟩ : Chart).score := hsc₁
      _ ≤ τ'.score := hXmin.2.2 τ' hτ' cτ'
      _ = τ.score := hsc₂
      _ ≤ χ''.score := hτ.2.2 χ'' h'' c''
  have hnl' : ¬ LineInner χ'.ω := by
    rcases hω' with e | e <;> rw [e]
    · exact hnl
    · rwa [lineInner_rotate]
  have hd := hmin'.period_dvd hnl' hψ ⟨0, translate_zero.symm⟩
  rw [hp'] at hd
  exact hd

/-- **`lem:oo-rooted-finish`, the contradiction.**  Under the same hypotheses `p > q` is
impossible. -/
theorem rooted_finish_not_lt {χ : Chart} (hχ : χ.IsSourceMinimal χ.parent)
    (hnl : ¬ LineInner χ.ω) {J : Diagram} (hJ : IsConnectedSkew J) (hJcard : 2 ≤ J.card)
    {ψ : Chart} (hψ : ψ.IsProperLegal)
    (hs : cellSchur (χ.ω.compose J) = cellSchur ψ.parent)
    (hRI : RootedKeyInvariance (cellSchur (χ.ω.compose J))) :
    ¬ ψ.period < χ.period := by
  have hd := rooted_finish hχ hnl hJ hJcard hψ hs hRI
  have hq : 0 < ψ.period := hψ.2.2.2.period_pos
  have := Int.le_of_dvd hq hd
  omega

/-- **`prop:conditional-coverage`, clause (2).**  Actual proper equal probes of area below `n`,
with source chart inherited from a source-minimal nonline inner, give `p ∣ q` under the
lower-area form of rooted-key invariance. -/
theorem conditional_coverage_probes {n : ℕ}
    (hK : ∀ G : Diagram, IsConnectedSkew G → G.card < n → RootedKeyInvariance (cellSchur G))
    {χ : Chart} (hχ : χ.IsSourceMinimal χ.parent) (hnl : ¬ LineInner χ.ω)
    {J : Diagram} (hJ : IsConnectedSkew J) (hJcard : 2 ≤ J.card)
    {ψ : Chart} (hψ : ψ.IsProperLegal)
    (hs : cellSchur (χ.ω.compose J) = cellSchur ψ.parent)
    (harea : (χ.ω.compose J).card < n) :
    χ.period ∣ ψ.period :=
  rooted_finish hχ hnl hJ hJcard hψ hs
    (hK _ (hχ.1.2.2.2.isConnectedSkew_compose hJ) harea)

end SkewPeriodComparison
