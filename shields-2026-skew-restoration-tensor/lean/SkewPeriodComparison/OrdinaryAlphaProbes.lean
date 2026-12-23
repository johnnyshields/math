-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/OrdinaryAlphaProbes.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/OrdinaryAlphaProbes.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/OrdinaryAlphaProbes.lean (dependency closure of the cell admission)
import SkewPeriodComparison.CornerData
import SkewPeriodComparison.OrdinaryProbes
import SkewPeriodComparison.RootedTransport
import SkewRibbonPeriod.Reduction.NonlineExitCaseA

/-!
# One-cell ordinary comparison

The ordinary one-cell branch of `prop:older-probe-consumers` and `thm:positive-oo`.
The candidate lemma supplies the discrete fine interior. Since the component span is one,
there are no interior cuts in either endpoint collar. The ordinary section-grid construction
then produces the smaller probes directly, without regrouping overlapping row powers.
-/

namespace SkewPeriodComparison.OrdinaryAlphaProbes

open SkewGluing SkewRibbonPeriod

/-- Equal inners give actual smaller proper ordinary probes, of outer sizes `b + 1` and
`a + 1` for the coprime period grid. No minimum of either of the resulting charts is assumed. -/
theorem ordinary_alpha_probes {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur ω.E = cellSchur η.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period) :
    ∃ a b d K : ℕ, ω.period = (a : ℤ) * d ∧ η.period = (b : ℤ) * d ∧
      Nat.Coprime a b ∧ 2 ≤ b ∧ b < a ∧ 0 < d ∧
      (CornerGluing.diagramInterior D).card + 1 ≤ K ∧
      span D = 1 + b * K ∧ span C = 1 + a * K ∧
      ∃ J B : Diagram, Plan.IsRibbon J ∧ Plan.IsRibbon B ∧
        J.card = b + 1 ∧ B.card = a + 1 ∧
        (Chart.mk J ω).IsProperLegal ∧ (Chart.mk B η).IsProperLegal ∧
        cellSchur (ω.compose J) = cellSchur (η.compose B) ∧
        (ω.compose J).card = (η.compose B).card ∧
        (ω.compose J).card ≤ (ω.compose D).card - b * ω.period.toNat * (K - 1) ∧
        (ω.compose J).card < (ω.compose D).card := by
  have hωl : ω.IsLegal := hω.2.2.2
  have hηl : η.IsLegal := hη.2.2.2
  have hF := hωl.isConnectedSkew_compose hω.1
  have hH := hηl.isConnectedSkew_compose hη.1
  have hsp := span_eq_of_cellSchur_eq hF hH hPar
  have hc := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq hF hH hPar
  have hi : CornerGluing.cellSchur ω.E hωl.1.1.1 = CornerGluing.cellSchur η.E hηl.1.1.1 :=
    (cellSchur_eq_corner hωl.1.1).symm.trans (hinner.trans (cellSchur_eq_corner hηl.1.1))
  have hc' : CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMark ω).compose D))
      ((toCornerMark_isLegal hωl).connected_compose hω.1).1.interior =
      CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMark η).compose C))
      ((toCornerMark_isLegal hηl).connected_compose hη.1).1.interior := by
    convert hc using 2 <;> rw [toCornerMark_compose]
  obtain ⟨hCdis, hCt, -, -, -⟩ := SkewPeriodComparison.alpha_row_candidate
    (D := D) (R := C)
    (toCornerMark_isLegal hωl) (toCornerMark_isLegal hηl) hω.1 hη.1 hω.2.1 hη.2.1 hlt hdis
    (by rw [toCornerMark_compose, toCornerMark_compose]; exact hsp) hc' hi
  have hCCard : 0 < (CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).card := by
    rw [← CornerGluing.MarkedInner.interior_card_eq_component_card hCdis, hCt]
    exact ht
  obtain ⟨V, hVmem⟩ := Finset.card_pos.mp hCCard
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hCdis V hVmem)
  have hsV : span V = 1 := by simp [hv, span, contents]
  have hV : Plan.IsRibbon V := ⟨hv ▸ isConnectedSkew_singleton v, (hCdis V hVmem).trans hsV.symm⟩
  have hκ : cellSchur (CornerGluing.diagramInterior C) =
      cellSchur V ^ (CornerGluing.diagramInterior D).card := by
    have h := CornerGluing.cellSchur_interior_of_discrete (D := C) hη.1 hCdis
    rw [cornerCellSchur_eq] at h
    have he := CornerGluing.card_eq_span_add_interior (D := C) hη.1.1
    change C.card = span C + (CornerGluing.diagramInterior C).card at he
    have hs : C.card - CornerGluing.span C = (CornerGluing.diagramInterior C).card := by
      change C.card - span C = _
      omega
    rw [h, hs, hCt, hv, cellSchur_singleton]
  have hVinner : cellSchur (η.compose V) = cellSchur ω.E := by
    rw [hv, SkewMarkedFactor.cellSchur_compose_single]
    exact hinner.symm
  have hp₀ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hωl.period_pos.le
  have hq₀ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hηl.period_pos.le
  have hq : 0 < η.period.toNat := by have := hηl.period_pos; omega
  have hqp : η.period.toNat < ω.period.toNat := by omega
  have hnd' : ¬ η.period.toNat ∣ ω.period.toNat := by
    intro h
    exact hnd (by simpa only [hp₀, hq₀] using Int.natCast_dvd_natCast.mpr h)
  obtain ⟨a, b, d, hp, hq', hcop, hb, hba, hd⟩ := gcd_data hq hqp hnd'
  have hp' : ω.period = (a : ℤ) * d := hp₀.symm.trans (by exact_mod_cast hp)
  have hq'' : η.period = (b : ℤ) * d := hq₀.symm.trans (by exact_mod_cast hq')
  obtain ⟨K, hK, hDspan, hCspan, J, B, hJ, hB, hJcard, hBcard, hJl, hBl, -, -, hs, ha, hle, hlt'⟩ :=
    OrdinaryProbes.ordinary_probes ⟨hω.1, hω.2.1, hω.2.2.1, hωl.readoutLegal⟩
      ⟨hη.1, hη.2.1, hη.2.2.1, hηl.readoutLegal⟩ hoω hoη hPar hdis ht hV hVmem
      (by omega) hκ hVinner hcop.isCoprime (by exact_mod_cast hd) hb hp' hq''
  exact ⟨a, b, d, K, hp', hq'', hcop, hb, hba, hd, hK, hDspan, by simpa only [hsV] using hCspan,
    J, B, hJ, hB, hJcard, by simpa only [hsV] using hBcard,
    ⟨hJl.1, hJl.2.1, hω.2.2.1, hωl⟩, ⟨hBl.1, hBl.2.1, hη.2.2.1, hηl⟩, hs, ha, hle,
    hle.trans_lt hlt'⟩

private theorem gluing_compose (ω : MarkedInner) (D : Diagram) :
    (toCornerMark ω).toGluing.compose D = ω.compose D :=
  ((toCornerMark ω).toGluing_compose D).trans (toCornerMark_compose ω D)

private theorem gluing_schur {D : Diagram} (hD : IsConnectedSkew D) :
    cellSchur D = GluingCore.cellSchur D :=
  (cellSchur_eq_corner hD).trans (CornerGluing.cellSchur_eq_gluing D hD.1)

/-- The strictly nondividing one-cell branch is excluded by lower rooted-key invariance.
The minimum of the supplied source chart is stated in the substrate of the rooted finish. -/
theorem ordinary_alpha_not_lt {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hmin : (GluingCore.Chart.mk D (toCornerMark ω).toGluing).IsSourceMinimal
      ((toCornerMark ω).toGluing.compose D))
    (hnl : ¬ GluingCore.LineInner (toCornerMark ω).toGluing)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur ω.E = cellSchur η.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (ht : 0 < (CornerGluing.diagramInterior D).card) (hnd : ¬ η.period ∣ ω.period)
    (hK : ∀ G : Diagram, GluingCore.IsConnectedSkew G → G.card < (ω.compose D).card →
      GluingCore.RootedKeyInvariance (GluingCore.cellSchur G)) :
    ¬ η.period < ω.period := by
  intro hlt
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, J, B, -, -, -, -, hJ, hB, hEq, -, -, hArea⟩ :=
    ordinary_alpha_probes hω hη hoω hoη hPar hinner hdis ht hlt hnd
  let ψ := GluingCore.Chart.mk B (toCornerMark η).toGluing
  have hψ : ψ.IsProperLegal :=
    ⟨hB.1, hB.2.1, hB.2.2.1, (toCornerMark_isLegal hB.2.2.2).toGluing⟩
  have hs : GluingCore.cellSchur ((toCornerMark ω).toGluing.compose J) =
      GluingCore.cellSchur ψ.parent := by
    change GluingCore.cellSchur ((toCornerMark ω).toGluing.compose J) =
      GluingCore.cellSchur ((toCornerMark η).toGluing.compose B)
    rw [gluing_compose, gluing_compose]
    exact (gluing_schur (hJ.2.2.2.isConnectedSkew_compose hJ.1)).symm.trans
      (hEq.trans (gluing_schur (hB.2.2.2.isConnectedSkew_compose hB.1)))
  have hA : ((toCornerMark ω).toGluing.compose J).card < (ω.compose D).card := by
    rwa [gluing_compose]
  have hdiv : ω.period ∣ η.period :=
    conditional_coverage_probes hK hmin hnl hJ.1 hJ.2.1 hψ hs hA
  exact (not_lt_of_ge (Int.le_of_dvd hη.2.2.2.period_pos hdiv)) hlt

end SkewPeriodComparison.OrdinaryAlphaProbes
