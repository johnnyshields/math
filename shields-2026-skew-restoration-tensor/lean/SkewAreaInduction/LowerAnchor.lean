-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/LowerAnchor.lean (imported by the absorbed window-exit modules)
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/LowerAnchor.lean (dependency closure of the cell admission)
import CornerGluing.TransportFactors
import SkewAreaInduction.RootTransport

/-!
# The unique embedded lower anchor

When a proper chart's outer interior is connected and has at least two cells, its composed child
occurs exactly once as a component function of the interior of any connected Schur mate. This
extraction uses no lower package and does not require the mate to have a chart. At a source minimum
with nonline inner, `lem:lower-rooted-transport` lands the actual component in the inherited child
fiber. This gives a chart of the component, not a chart of the whole mate.
-/

namespace SkewAreaInduction

open SkewGluing SkewCornerDescent.Matrix

/-- A connected noncell outer interior determines one actual component of any connected mate's
interior, with the child function and the same strict lower area. No chart of the mate is assumed. -/
theorem exists_unique_lower_anchor {F H : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hchart : χ.IsChartOf F)
    (hT : IsConnectedSkew (SkewRibbonPeriod.interior χ.D))
    (hT₂ : 2 ≤ (SkewRibbonPeriod.interior χ.D).card)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) :
    ∃! Y : Diagram, Y ∈ edgeComponents (SkewRibbonPeriod.interior H) ∧
      cellSchur Y = cellSchur (χ.ω.compose (SkewRibbonPeriod.interior χ.D)) ∧
      Y.card = (χ.ω.compose (SkewRibbonPeriod.interior χ.D)).card ∧ Y.card < F.card := by
  classical
  let T := SkewRibbonPeriod.interior χ.D
  let X := χ.ω.compose T
  let f := cellSchur X
  let μ := SkewRibbonPeriod.toCornerMark χ.ω
  have hω := hχ.2.2.2
  have hμ : μ.IsLegal := SkewRibbonPeriod.toCornerMark_isLegal hω
  have hX : IsConnectedSkew X := hω.isConnectedSkew_compose hT
  have hf : Irreducible f := SkewRibbonPeriod.irreducible_cellSchur_connected hX
  have hfcorner : f = CornerGluing.cellSchur (μ.compose T) (hμ.connected_compose hT).1 :=
    (SkewRibbonPeriod.cellSchur_eq_corner hX).trans
      (CornerGluing.cellSchur_congr (SkewRibbonPeriod.toCornerMark_compose χ.ω T).symm _ _)
  have hspan : μ.period ≤ (polynomialSpan f : ℤ) := by
    have hp : 0 < μ.period := hω.period_pos
    have hspanT : (2 : ℤ) ≤ (CornerGluing.span T : ℤ) := by
      exact_mod_cast CornerGluing.two_le_span_of_two_le_card hT hT₂
    rw [hfcorner, CornerGluing.polynomialSpan_cellSchur (hμ.connected_compose hT),
      CornerGluing.MarkedInner.span_compose hT hμ]
    exact (show μ.period ≤ 2 * μ.period by omega).trans
      ((mul_le_mul_of_nonneg_right hspanT hp.le).trans
        (le_add_of_nonneg_right (Int.natCast_nonneg μ.width)))
  have hcomponents : CornerGluing.edgeComponents (CornerGluing.diagramInterior χ.D) = {T} :=
    CornerGluing.edgeComponents_eq_singleton hT.2
  have hTmem : T ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior χ.D) := by
    rw [hcomponents, Finset.mem_singleton]
  let c₀ : {C // C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior χ.D)} := ⟨T, hTmem⟩
  have hmult : emultiplicity f
      (CornerGluing.cellSchur (CornerGluing.diagramInterior (μ.compose χ.D))
        (hμ.connected_compose hχ.1).1.interior) = 1 := by
    rw [hμ.highSpan_multiplicity_count hχ.1 hχ.2.1 hf hspan]
    refine (Finset.sum_eq_single_of_mem c₀ (Finset.mem_attach _ _) ?_).trans ?_
    · intro C _ hne
      have he : C.1 = T := by simpa only [hcomponents, Finset.mem_singleton] using C.2
      exact (hne (Subtype.ext he)).elim
    · rw [hfcorner]
      exact ite_eq_left (Associated.refl _)
  let I := SkewRibbonPeriod.interior H
  have hI : CornerGluing.IsSkew I := CornerGluing.IsSkew.interior hH.1
  have hparent := hω.isConnectedSkew_compose hχ.1
  have hcorner := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq hparent hH
    ((cellSchur_parent_eq hchart).trans hs)
  have htransport := CornerGluing.cellSchur_congr
    (congrArg CornerGluing.diagramInterior (SkewRibbonPeriod.toCornerMark_compose χ.ω χ.D))
    (hμ.connected_compose hχ.1).1.interior (CornerGluing.IsSkew.interior hparent.1)
  have hone : emultiplicity f (cellSchur I) = 1 := by
    have htransport' : CornerGluing.cellSchur (CornerGluing.diagramInterior (μ.compose χ.D))
          (hμ.connected_compose hχ.1).1.interior = cellSchur I :=
      htransport.trans (hcorner.trans (SkewRibbonPeriod.cornerCellSchur_eq hI))
    rw [← htransport']
    exact hmult
  have hYconn {Y : Diagram} (hY : Y ∈ edgeComponents I) : IsConnectedSkew Y :=
    isConnectedSkew_component hI hY
  have hprod : cellSchur I = ∏ Y ∈ edgeComponents I, cellSchur Y := by
    rw [cellSchur_eq_prod hI]
    exact Finset.prod_congr rfl fun _ hY => (cellSchur_of_isConnectedSkew (hYconn hY)).symm
  let matching := (edgeComponents I).filter fun Y => cellSchur Y = f
  have hcount : emultiplicity f (cellSchur I) = (matching.card : ℕ∞) := by
    rw [hprod, Finset.emultiplicity_prod hf.prime]
    calc
      _ = ∑ Y ∈ edgeComponents I, if cellSchur Y = f then (1 : ℕ∞) else 0 := by
        apply Finset.sum_congr rfl
        intro Y hY
        split_ifs with he
        · rw [he]
          simpa only [pow_one, Nat.cast_one] using emultiplicity_pow_self_of_prime hf.prime 1
        · refine emultiplicity_eq_zero.mpr ?_
          intro hd
          apply he
          have hYc := hYconn hY
          have hass := hf.associated_of_dvd (SkewRibbonPeriod.irreducible_cellSchur_connected hYc) hd
          change Associated (cellSchur X) (cellSchur Y) at hass
          change cellSchur Y = cellSchur X
          rw [SkewRibbonPeriod.cellSchur_eq_corner hX, SkewRibbonPeriod.cellSchur_eq_corner hYc]
            at hass ⊢
          exact (CornerGluing.cellSchur_eq_of_associated hX.1 hYc.1 hass).symm
      _ = _ := Finset.sum_boole _ _
  have hcard : matching.card = 1 := by
    simpa only [ENat.toNat_natCast, ENat.toNat_one] using
      congrArg ENat.toNat (hcount.symm.trans hone)
  obtain ⟨Y, hYm, huniq⟩ := Finset.card_eq_one_iff_existsUnique.mp hcard
  have ⟨hY, he⟩ := Finset.mem_filter.mp hYm
  have harea : Y.card = X.card := card_eq_of_cellSchur_eq (hYconn hY) hX he
  have hlt : X.card < F.card := card_compose_component_lt hχ hchart hTmem
  refine ⟨Y, ⟨hY, he, harea, by rw [harea]; exact hlt⟩, ?_⟩
  intro Z hZ
  exact huniq Z (Finset.mem_filter.mpr ⟨hZ.1, hZ.2.1⟩)

/-- The inherited child chart is source-minimal. At strict lower area, `J(n)` puts the actual
embedded anchor in its prescribed fiber and supplies a proper chart of that component. The chart
retains the whole mark, up to rotation, and realizes the given component up to translation. -/
theorem lower_anchor_mem_fiber_and_chart {n : ℕ} (hJ : JointPackage n) {F H Y : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hnl : ¬ LineInner χ.ω) (harea : F.card = n + 1)
    (hT : IsConnectedSkew (SkewRibbonPeriod.interior χ.D))
    (hT₂ : 2 ≤ (SkewRibbonPeriod.interior χ.D).card)
    (hH : IsConnectedSkew H) (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hs : cellSchur Y = cellSchur (χ.ω.compose (SkewRibbonPeriod.interior χ.D))) :
    Y ∈ fiberClass cellSchur χ.ω (cellSchur (SkewRibbonPeriod.interior χ.D)) ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf Y ∧
        (ψ.ω = χ.ω ∨ ψ.ω = χ.ω.rotate) ∧ cellSchur ψ.D = cellSchur (SkewRibbonPeriod.interior χ.D) := by
  have hTmem : SkewRibbonPeriod.interior χ.D ∈ edgeComponents (SkewRibbonPeriod.interior χ.D) := by
    rw [edgeComponents_eq_singleton hT.2, Finset.mem_singleton]
  have hlt := card_compose_component_lt hχ.1 hχ.2.1 hTmem
  rw [harea] at hlt
  have hmin := SkewRibbonPeriod.outerIndependentMinimality χ F hχ (fun h => hnl (Or.inl h))
    (fun h => hnl (Or.inr h)) _ hT hT₂
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hmem := mem_fiber_of_strict_lower_mate hJ (isConnectedSkew_of_isSourceMinimal hmin) hYc
    hs.symm hlt hmin
  exact ⟨hmem, exists_chart_of_mem_fiberClass hχ.1.2.2.2 hχ.1.2.2.1 hmem⟩

end SkewAreaInduction
