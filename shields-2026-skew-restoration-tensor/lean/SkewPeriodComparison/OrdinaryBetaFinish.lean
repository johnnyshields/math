-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/OrdinaryBetaFinish.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/OrdinaryBetaFinish.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/OrdinaryBetaFinish.lean (dependency closure of the cell admission)
import SkewPeriodComparison.OrdinaryProbes
import SkewPeriodComparison.RootedTransport

/-!
# The ordinary uniform-ribbon finish

The uniform-ribbon beta branch of `thm:positive-oo` takes the corner power from
`prop:oo-residue-reduction`, constructs actual smaller probes by `thm:ordinary-probes`,
and applies `lem:oo-rooted-finish` in their class.
-/

namespace SkewPeriodComparison.OrdinaryBetaFinish

open SkewGluing SkewRibbonPeriod

/-- On the actual supplied ordinary charts, a ribbon component of span at least two, its
inherited inner function, and the exact corner power suffice for period divisibility under
lower rooted-key invariance. Only the source must be source-minimal and have a nonline inner.
The fine probe is used as a proper chart, without any minimum or line condition. -/
theorem ordinary_beta_finish {ω η : MarkedInner} {D C V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hmin : (GluingCore.Chart.mk D (toCornerMark ω).toGluing).IsSourceMinimal
      ((toCornerMark ω).toGluing.compose D))
    (hnl : ¬ GluingCore.LineInner (toCornerMark ω).toGluing)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D)
    (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hV : Plan.IsRibbon V)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    (hm : 2 ≤ span V)
    (hκ : cellSchur (CornerGluing.diagramInterior C) =
      cellSchur V ^ (CornerGluing.diagramInterior D).card)
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {a b : ℕ} {d : ℤ} (hcop : IsCoprime (a : ℤ) b) (hd : 0 < d) (hb : 2 ≤ b)
    (hp : ω.period = a * d) (hq : η.period = b * d)
    (hK : ∀ G : Diagram, GluingCore.IsConnectedSkew G → G.card < (ω.compose D).card →
      GluingCore.RootedKeyInvariance (GluingCore.cellSchur G)) :
    ω.period ∣ η.period := by
  have hωr : (Chart.mk D ω).IsProperReadoutLegal :=
    ⟨hω.1, hω.2.1, hω.2.2.1, hω.2.2.2.readoutLegal⟩
  have hηr : (Chart.mk C η).IsProperReadoutLegal :=
    ⟨hη.1, hη.2.1, hη.2.2.1, hη.2.2.2.readoutLegal⟩
  obtain ⟨_, -, -, -, J, B, -, -, -, -, hJ, hB, hJC, hBC, hs, -, hle, hlt⟩ :=
    OrdinaryProbes.ordinary_probes hωr hηr hoω hoη hPar hdis ht hV hVmem
      (by omega) hκ hinner hcop hd hb hp hq
  let ψ := GluingCore.Chart.mk B (toCornerMark η).toGluing
  have hψ : ψ.IsProperLegal :=
    ⟨hB.1, hB.2.1, hη.2.2.1, (toCornerMark_isLegal hη.2.2.2).toGluing⟩
  have hJcomp : (toCornerMark ω).toGluing.compose J = ω.compose J :=
    ((toCornerMark ω).toGluing_compose J).trans (toCornerMark_compose ω J)
  have hBcomp : ψ.parent = η.compose B :=
    ((toCornerMark η).toGluing_compose B).trans (toCornerMark_compose η B)
  have schurBridge {G : Diagram} (hG : IsConnectedSkew G) :
      cellSchur G = GluingCore.cellSchur G :=
    (cellSchur_eq_corner hG).trans (CornerGluing.cellSchur_eq_gluing G hG.1)
  have hs' : GluingCore.cellSchur ((toCornerMark ω).toGluing.compose J) =
      GluingCore.cellSchur ψ.parent := by
    rw [hJcomp, hBcomp]
    exact (schurBridge hJC).symm.trans (hs.trans (schurBridge hBC))
  have hArea : ((toCornerMark ω).toGluing.compose J).card < (ω.compose D).card := by
    rw [hJcomp]
    exact hle.trans_lt hlt
  exact conditional_coverage_probes hK hmin hnl hJ.1 hJ.2.1 hψ hs' hArea

end SkewPeriodComparison.OrdinaryBetaFinish
