-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/MixedAlphaProbes.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/MixedAlphaProbes.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/MixedAlphaProbes.lean (dependency closure of the cell admission)
import SkewPeriodComparison.AlphaSectionGrid
import SkewPeriodComparison.OrdinaryAlphaProbes
import SkewPeriodComparison.UniformPositiveGapProbes

/-!
# One-cell probes with mixed attachments

The one-cell branch of `prop:older-probe-consumers`: the actual candidate rows supplied by
`lem:alpha-section-grid` are regrouped in candidate order. In the ordinary/mixed branch, the
mixed fine chart kills the common Hall derivative, so recognition does not require changing
an ordinary gauge. The rooted comparison is applied only after proving strict area descent.
-/

namespace SkewPeriodComparison.MixedAlphaProbes

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open AlphaSectionGrid OutsideHighRay ProbeHighRayRealization UniformPositiveGapProbes
open SkewGluing.Plan (pDeriv)

private theorem candidate_rows {C : Diagram} {n : ℕ} (P : CornerGluing.Profile n) (v : ℤ × ℤ)
    (hCP : C = translate v P.cells) :
    (actualRows C).map Finset.card = P.rowMultiset := by
  classical
  let key (i : Fin (n + 1)) : ℤ := v.1 + (i : ℕ)
  have hkey : Function.Injective key := by
    intro i j h
    apply Fin.ext
    change v.1 + ((i : ℕ) : ℤ) = v.1 + ((j : ℕ) : ℤ) at h
    omega
  have hrows : (univ : Finset (Fin (n + 1))).image key = C.image Prod.fst := by
    change _ = GluingCore.rowSet C
    rw [show C = GluingCore.translate v P.toGluing.cells from hCP,
      GluingCore.rowSet_translate_cells]
    ext r
    simp only [mem_image, mem_univ, true_and, mem_Icc]
    constructor
    · rintro ⟨i, rfl⟩
      have hi := i.isLt
      dsimp [key]
      omega
    · rintro ⟨hl, hu⟩
      refine ⟨⟨(r - v.1).toNat, by omega⟩, ?_⟩
      dsimp [key]
      omega
  rw [actualRows, ← hrows, image_val_of_injOn hkey.injOn, Multiset.map_map,
    Multiset.map_map, CornerGluing.Profile.rowMultiset]
  congr 1
  funext i
  change (actualRow C (key i)).card = P.r i
  rw [actualRow_card, show C = GluingCore.translate v P.toGluing.cells from hCP]
  exact GluingCore.rowLength_translate_cells P.toGluing v i

private theorem candidate_data {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur ω.E = cellSchur η.E)
    (hdis : CornerGluing.HasDiscreteInterior D) (hlt : η.period < ω.period) :
    CornerGluing.HasDiscreteInterior C ∧
      (CornerGluing.diagramInterior C).card = (CornerGluing.diagramInterior D).card ∧
      ∀ (n : ℕ) (P : CornerGluing.Profile n) (v : ℤ × ℤ), C = translate v P.cells →
        ∀ i, P.g i = 1 := by
  have hωl := hω.2.2.2
  have hηl := hη.2.2.2
  have hF := hωl.isConnectedSkew_compose hω.1
  have hG := hηl.isConnectedSkew_compose hη.1
  have hc := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq hF hG hPar
  have hi : CornerGluing.cellSchur ω.E hωl.1.1.1 = CornerGluing.cellSchur η.E hηl.1.1.1 :=
    (cellSchur_eq_corner hωl.1.1).symm.trans (hinner.trans (cellSchur_eq_corner hηl.1.1))
  have hc' : CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMark ω).compose D))
      ((toCornerMark_isLegal hωl).connected_compose hω.1).1.interior =
      CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMark η).compose C))
      ((toCornerMark_isLegal hηl).connected_compose hη.1).1.interior := by
    convert hc using 2 <;> rw [toCornerMark_compose]
  obtain ⟨hCd, hCt, hgap, -, -⟩ := SkewPeriodComparison.alpha_row_candidate
    (toCornerMark_isLegal hωl) (toCornerMark_isLegal hηl) hω.1 hη.1 hω.2.1 hη.2.1 hlt hdis
    (by rw [toCornerMark_compose, toCornerMark_compose]; exact span_eq_of_cellSchur_eq hF hG hPar)
    hc' hi
  exact ⟨hCd, hCt, hgap⟩

/-- With at least one mixed attachment, the one-cell grid gives proper ribbon probes in the
supplied marks. Their equality and strict area descent do not require lower rooted-key
invariance. The candidate probe is the actual row power of length `a + 1`. -/
theorem mixed_alpha_probes {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hmix : ω.case.IsMixed ∨ η.case.IsMixed)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur ω.E = cellSchur η.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period) :
    ∃ a b d K : ℕ, ω.period = (a : ℤ) * d ∧ η.period = (b : ℤ) * d ∧
      Nat.Coprime a b ∧ 2 ≤ b ∧ b < a ∧ 0 < d ∧
      (CornerGluing.diagramInterior D).card + 1 ≤ K ∧
      span D = 1 + b * K ∧ span C = 1 + a * K ∧
      ∃ J F : Diagram, Plan.IsRibbon J ∧ Plan.IsRibbon F ∧
        J.card = b + 1 ∧ F.card = a + 1 ∧
        (Chart.mk J ω).IsProperLegal ∧ (Chart.mk F η).IsProperLegal ∧
        cellSchur (ω.compose J) = cellSchur (η.compose F) ∧
        (ω.compose J).card = (η.compose F).card ∧
        (ω.compose J).card ≤ (ω.compose D).card - b * ω.period.toNat * (K - 1) ∧
        (ω.compose J).card < (ω.compose D).card := by
  classical
  let t := (CornerGluing.diagramInterior D).card
  have hωl := hω.2.2.2
  have hηl := hη.2.2.2
  obtain ⟨a, b, d, hp, hq, -, hcop, hb, hba, hd, B, hband, hmatch⟩ :=
    alpha_section_grid hω hη hPar hinner hdis ht hlt hnd
  obtain ⟨hCdis, hCt, hCgap⟩ := candidate_data hω hη hPar hinner hdis hlt
  obtain ⟨n, P, v, hCP⟩ := CornerGluing.IsConnectedSkew.exists_profile_cells hη.1
  let k (i : Fin (t + 1)) := ((B.length i : ℕ) - 1) / b
  have decode (i : Fin (t + 1)) {r : ℕ} (he : (B.length i : ℕ) = 1 + b * r) :
      k i = r := by
    dsimp only [k]
    rw [he, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega : 0 < b)]
  have hk (i : Fin (t + 1)) : 0 < k i ∧ (B.length i : ℕ) = 1 + b * k i := by
    obtain ⟨_, -, -, r, hr, hi, -⟩ := Multiset.exists_mem_of_rel_of_mem hmatch
      (show i ∈ (univ : Finset (Fin (t + 1))).val from mem_univ i)
    rw [decode i hi]
    exact ⟨hr, hi⟩
  let W : BandLattice :=
    { t := t
      a := b
      m := 1
      k i := if hi : i < t + 1 then k ⟨i, hi⟩ else 1
      t_pos := ht
      m_pos := Nat.one_pos
      spacing := by omega
      k_pos i := by
        split_ifs
        · exact (hk _).1
        · exact Nat.one_pos }
  have hWk (i : Fin (t + 1)) : W.k i = k i := by
    change (if hi : (i : ℕ) < t + 1 then k ⟨i, hi⟩ else 1) = k i
    rw [dite_eq_left i.isLt]
  have hGrid : SectionGrid W B :=
    SectionGrid.of_singletons W B rfl (fun i => by
      change (B.length i : ℕ) = 1 + b * W.k i
      rw [hWk i]
      exact (hk i).2) (fun i => hband _ _ rfl)
  have hrel : Multiset.Rel (fun (i : Fin (t + 1)) (R : Diagram) => 1 + a * W.k i = R.card)
      (univ : Finset (Fin (t + 1))).val (actualRows C) := by
    refine hmatch.mono fun i _ R _ hi => ?_
    obtain ⟨-, r, -, hl, hR⟩ := hi
    rw [hWk i, decode i hl, hR]
  have hlengths : (univ : Finset (Fin (t + 1))).val.map
      (fun i : Fin (t + 1) => 1 + a * W.k (i : ℕ)) = (actualRows C).map Finset.card :=
    Multiset.rel_eq.mp ((Multiset.rel_map
      (f := fun i : Fin (t + 1) => 1 + a * W.k (i : ℕ))
      (g := fun R : Diagram => R.card)).mpr hrel)
  have hrows := (candidate_rows P v hCP).symm.trans hlengths.symm
  let V : Diagram := {((0 : ℤ), (0 : ℤ))}
  have hVspan : span V = 1 := by simp [V, span, contents]
  have hV : Plan.IsRibbon V := ⟨isConnectedSkew_singleton _, by rw [hVspan]; simp [V]⟩
  have hVinner : cellSchur (η.compose V) = cellSchur ω.E :=
    (SkewMarkedFactor.cellSchur_compose_single η (0, 0)).trans hinner.symm
  have hcomponents : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      cellSchur Z = cellSchur V := by
    intro Z hZ
    obtain ⟨z, rfl⟩ := card_eq_one.mp (hCdis Z hZ)
    simp only [V, cellSchur_singleton]
  have hCt' : (CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).card = W.t :=
    (CornerGluing.MarkedInner.interior_card_eq_component_card hCdis).symm.trans hCt
  have hclockZ : (b : ℤ) * ω.period = (a : ℤ) * η.period := by
    rw [hp, hq]
    ring
  have hclock : b * ω.period.toNat = a * η.period.toNat := by
    have e : (b : ℤ) * (ω.period.toNat : ℤ) = (a : ℤ) * (η.period.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hωl.period_pos.le, Int.toNat_of_nonneg hηl.period_pos.le]
      exact hclockZ
    exact_mod_cast e
  let K := ∑ i ∈ range (W.t + 1), W.k i
  have hKt : W.t + 1 ≤ K := by
    simpa [K] using (Finset.sum_le_sum (s := range (W.t + 1))
      (f := fun _ => 1) (g := W.k) (fun i _ => W.k_pos i))
  have hK : 2 ≤ K := by have := W.t_pos; omega
  have hshift : W.shift = b * (K - 1) := shift_eq_of_total W rfl
  have hDspan : span D = 1 + b * K :=
    (OrdinaryNarrowFinish.source_span_on_grid W B
      (OutsideDeterminant.heightTwo_of_discrete B.translation B.diagram_eq hdis) hGrid).trans rfl
  have hCspan : span C = 1 + a * K := by
    have hF := hωl.isConnectedSkew_compose hω.1
    have hG := hηl.isConnectedSkew_compose hη.1
    have hs := MarkedInner.span_compose hω.1 hωl
    rw [span_eq_of_cellSchur_eq hF hG hPar, MarkedInner.span_compose hη.1 hηl,
      hDspan, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hs
    have he := hωl.1.span_eq.symm.trans
      ((congrArg (fun j : ℕ => (j : ℤ)) (span_eq_of_cellSchur_eq hωl.1.1 hηl.1.1 hinner)).trans
        hηl.1.span_eq)
    have hmul : (span C : ℤ) * η.period = (1 + (a : ℤ) * K) * η.period := by
      linear_combination hs + he + (K : ℤ) * hclockZ
    have hout := mul_right_cancel₀ hηl.period_pos.ne' hmul
    exact_mod_cast hout
  refine ⟨a, b, d, K, hp, hq, hcop, hb, hba, hd, hKt, hDspan, hCspan, ?_⟩
  have probes {χω χη : Lambda} {ρω ρη : ℤ}
      (hωCov : WeightedCov ω χω (ρω : ℚ)) (hηCov : WeightedCov η χη (ρη : ℚ))
      (hphase : |(ρω : ℚ)| < (ω.period : ℚ))
      (hθ : 0 < ρω ∨ pDeriv W.shift (cellSchur D) = 0) :=
    positive_gap_weighted_probes (a := a) hω hη hωCov hηCov hphase hPar hVinner hdis hV hcomponents
      hb (by omega) (by rw [hVspan]; omega) hclock W B hGrid rfl rfl rfl hCt' P v hCP
      (by simpa only [hVspan] using hCgap n P v hCP) (by simpa only [hVspan] using hrows) hθ
  by_cases hmω : ω.case.IsMixed
  · obtain ⟨s, u, hφ⟩ := (dForm_legalNonempty hωl hmω).exists_phases
    have hw := weightedCov_mixed hωl hmω hφ
    have hphase := MixedLongIdentity.mixed_long_phase_bound hωl hmω hφ
    have hθ := Or.inl (b := pDeriv W.shift (cellSchur D) = 0)
      (mixed_covariance_paper hωl hmω hφ).1.1
    by_cases hmη : η.case.IsMixed
    · obtain ⟨s', u', hφ'⟩ := (dForm_legalNonempty hηl hmη).exists_phases
      simpa only [hVspan] using probes hw (weightedCov_mixed hηl hmη hφ') hphase hθ
    · simpa only [hVspan] using probes hw (weightedCov_ordinary hηl hmη) hphase hθ
  · have hmη := hmix.resolve_left hmω
    obtain ⟨s, u, hφ⟩ := (dForm_legalNonempty hηl hmη).exists_phases
    have hEqual : W.shift * ω.period.toNat = a * (K - 1) * η.period.toNat := by
      rw [hshift, Nat.mul_right_comm b, hclock, Nat.mul_right_comm a]
    have hzero := source_hall_zero_of_mixed_fine hωl hηl hmω hmη hω.1 hη.1 hPar
      (W.m_pos.trans W.component_lt_shift) (Nat.mul_pos (by omega) (by omega)) hEqual
    simpa only [hVspan] using probes (weightedCov_ordinary hωl hmω)
      (weightedCov_mixed hηl hmη hφ) (MixedLongIdentity.ordinary_long_phase_bound hωl)
      (Or.inr hzero)

/-- The strictly nondividing one-cell branch of `prop:older-probe-consumers`, in every
attachment type. Only the source minimum and the smaller rooted-key hypothesis are needed
for the final comparison. -/
theorem alpha_not_lt {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hmin : (GluingCore.Chart.mk D (toCornerMark ω).toGluing).IsSourceMinimal
      ((toCornerMark ω).toGluing.compose D))
    (hnl : ¬ GluingCore.LineInner (toCornerMark ω).toGluing)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur ω.E = cellSchur η.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (ht : 0 < (CornerGluing.diagramInterior D).card) (hnd : ¬ η.period ∣ ω.period)
    (hKeys : ∀ G : Diagram, GluingCore.IsConnectedSkew G → G.card < (ω.compose D).card →
      GluingCore.RootedKeyInvariance (GluingCore.cellSchur G)) :
    ¬ η.period < ω.period := by
  by_cases hmix : ω.case.IsMixed ∨ η.case.IsMixed
  · intro hlt
    obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, J, F, hJ, hF, -, -, hJl, hFl,
      hEq, -, -, hArea⟩ := mixed_alpha_probes hω hη hmix hPar hinner hdis ht hlt hnd
    exact MixedProbeConsumers.mixed_zero_join_rooted_exclusion hFl hJ.1 hJl.2.1
      (hJl.2.2.2.isConnectedSkew_compose hJ.1) (hFl.2.2.2.isConnectedSkew_compose hF.1)
      hEq hArea hlt hmin hnl hKeys
  · exact OrdinaryAlphaProbes.ordinary_alpha_not_lt hω hη hmin hnl
      (fun h => hmix (Or.inl h)) (fun h => hmix (Or.inr h)) hPar hinner hdis ht hnd hKeys

end SkewPeriodComparison.MixedAlphaProbes
