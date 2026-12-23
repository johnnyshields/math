-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CoreChartOffset.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CoreChartOffset.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CoreChartOffset.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CoreCoinPhases
import SkewRibbonPeriod.Core.CoreChartAny
import SkewRibbonPeriod.Core.CoreChartB
import SkewRibbonPeriod.Reduction.DescentCharge

/-!
# The core chart of an ordinary chart keeps its absolute offset

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "Core construction retains the two phase
positions up to interchange".

`core_chart_offset`: a proper legal ordinary chart `ρ` with nonempty copy has a core chart `ψ` of
the same period and width on the core of its parent, and when `ψ` is ordinary the two read-outer
offsets have one absolute value.  The constructions are those of `core_chart_a_any` and
`core_chart_of_b`, with the phases of the constructed mark exposed
(`SlotWords.exists_root_outer_phases`); a mixed core chart is recorded without an offset.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.OrdinaryFold MarkedInnerFacts SkewGluing.MarkedInner SkewMarkedFactor

variable {ω : MarkedInner} {D : Diagram}

theorem readoutOffset_case_a {η : MarkedInner} (hl : η.IsLegalNonempty) (ha : η.case = .a)
    {s t : ℤ} (hph : η.IsPhases s t) : readoutOffset η = s - t := by
  unfold readoutOffset
  simp only [ha, reduceCtorEq, ite_false]
  exact ordTheta_eq_phases hl hph

theorem readoutOffset_case_b {η : MarkedInner} (hl : η.IsLegalNonempty) (hb : η.case = .b)
    {s t : ℤ} (hph : η.anti.IsPhases s t) : readoutOffset η = t - s := by
  have hna : η.anti.IsLegalNonempty :=
    ⟨isLegal_anti hl.1 hl.2, by rw [anti_W]; exact hl.2.image _⟩
  unfold readoutOffset
  simp only [hb, ite_true]
  rw [ordTheta_eq_phases hna hph]
  ring

/-- **The core chart of a positive case-(a) mark, with its offset.** -/
theorem core_chart_a_offset (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram (ω.compose D)) ∧
      ψ.ω.period = ω.period ∧ ψ.ω.width = ω.width ∧
      (ψ.ω.IsOrdinary → |readoutOffset ψ.ω| = |readoutOffset ω|) := by
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hθ := readoutOffset_case_a hl hca hph
  by_cases hst : s = t
  · obtain ⟨ψ, h1, h2, h3, h4, h5, h6, -, -, h8⟩ := core_chart_coin_phases hl hD hD2 hca hph hst
    exact ⟨ψ, h1, h2, h3, h6, fun _ => by rw [readoutOffset_case_a ⟨h1.2.2.2, h5⟩ h4 h8, hθ]⟩
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  have hwd := SkewGluing.ordFold_wordData_wA_wB hP
  have hwp := hl.width_lt_period
  have hpc := hl.1.period_toNat_cast
  have hN := hl.span_compose_nat hD
  have hpN : ω.period.toNat ≤ span (ω.compose D) := by
    rw [hN]; have := Nat.mul_le_mul_right ω.period.toNat hD2; omega
  have hbit : ∀ a : ℕ, a < ω.period.toNat →
      (gA (ω.compose D) a = 0 ∨ gA (ω.compose D) a = 1) ∧
      (gB (ω.compose D) a = 0 ∨ gB (ω.compose D) a = 1) := by
    intro a ha
    unfold gA gB
    by_cases h0 : a = 0
    · simp [h0]
    · simp only [h0, if_false]
      exact hwd.bits a (by omega) (by omega)
  have hpc' : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hpc
  rcases (hbit t.toNat (by omega)).2 with hb | hb <;>
    rcases (hbit s.toNat (by omega)).1 with ha | ha
  · -- both bits zero: a case-(a) core chart
    obtain ⟨A0, B0, hsw⟩ := core_slotWords_a hl hD hD2 hca hph hst hb ha
    obtain ⟨ψ, h1, h2, h3, h4, h5, h6, -, h8⟩ := hsw.exists_root_outer_phases
      (F := coreDiagram (ω.compose D)) (coreDiagram_isConnectedSkew hP) (span_coreDiagram hP)
      (fun k hk1 hk2 => wordA_coreDiagram hP hk1 hk2)
      (fun k hk1 hk2 => wordB_coreDiagram hP hk1 hk2)
    have hper : ψ.ω.period = ω.period := by
      have : ψ.period = (ω.period.toNat : ℤ) := by rw [h3]
      rw [← hpc]; exact this
    have e1 : ((s.toNat : ℕ) : ℤ) = s := by omega
    have e2 : ((t.toNat : ℕ) : ℤ) = t := by omega
    rw [e1, e2] at h8
    exact ⟨ψ, h1, h2, hper, h6, fun _ => by rw [readoutOffset_case_a ⟨h1.2.2.2, h5⟩ h4 h8, hθ]⟩
  · -- a mixed core chart
    obtain ⟨ψ, a1, a2, a3, a4, a5, -, -⟩ := core_chart_d_full hl hD hD2 hca hph hst hb ha
    refine ⟨ψ, a1, a2, a3, a5, fun ho => absurd (Or.inr a4) ho⟩
  · obtain ⟨ψ, a1, a2, a3, a4, a5, -, -⟩ := core_chart_c_full hl hD hD2 hca hph hst hb ha
    refine ⟨ψ, a1, a2, a3, a5, fun ho => absurd (Or.inl a4) ho⟩
  · -- both bits one: a case-(b) core chart
    obtain ⟨A0, B0, hsw⟩ := core_slotWords_b hl hD hD2 hca hph hst hb ha
    have hX : IsConnectedSkew (coreDiagram (ω.compose D)) := coreDiagram_isConnectedSkew hP
    have hsp := span_coreDiagram hP
    obtain ⟨χ', h1, h2, h3, h4, h5, h6, -, h8⟩ := hsw.exists_root_outer_phases
      (F := antitranspose (coreDiagram (ω.compose D))) (isConnectedSkew_antitranspose hX)
      (by rw [span_antitranspose, hsp])
      (fun k hk1 hk2 => by
        rw [ordFold_wordA_antitranspose hX (by exact_mod_cast hk1) (by
          rw [hsp]; exact_mod_cast hk2), wordB_coreDiagram hP hk1 hk2]; rfl)
      (fun k hk1 hk2 => by
        rw [ordFold_wordB_antitranspose hX (by exact_mod_cast hk1) (by
          rw [hsp]; exact_mod_cast hk2), wordA_coreDiagram hP hk1 hk2]; rfl)
    have hord : ¬ χ'.ω.case.IsMixed := by simp [h4, AttachCase.IsMixed]
    have e1 : ((s.toNat : ℕ) : ℤ) = s := by omega
    have e2 : ((t.toNat : ℕ) : ℤ) = t := by omega
    rw [e1, e2] at h8
    have hψl : χ'.at.ω.IsLegalNonempty :=
      ⟨(h1.at h5).2.2.2, by change (χ'.ω.anti.W).Nonempty; rw [anti_W]; exact h5.image _⟩
    have hψb : χ'.at.ω.case = .b := by
      change χ'.ω.case.anti = .b; simp [h4, AttachCase.anti]
    have hph' : χ'.at.ω.anti.IsPhases s t := by
      change χ'.ω.anti.anti.IsPhases s t; rw [anti_anti]; exact h8
    refine ⟨χ'.at, h1.at h5, ?_, ?_, ?_, fun _ => ?_⟩
    · have := Chart.IsChartOf.at h1 hord h2
      rwa [antitranspose_antitranspose] at this
    · change χ'.ω.anti.period = ω.period
      rw [period_anti]
      have : χ'.period = (ω.period.toNat : ℤ) := by rw [h3]
      rw [← hpc]; exact this
    · change χ'.ω.anti.width = ω.width
      rw [width_anti]; exact h6
    · rw [readoutOffset_case_b hψl hψb hph', hθ, abs_sub_comm]

/-- **The core chart of an ordinary chart, with its offset.** -/
theorem core_chart_offset {ρ : Chart} (hρ : ρ.IsProperLegal) (ho : ρ.ω.IsOrdinary)
    (hW : ρ.ω.W.Nonempty) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram ρ.parent) ∧
      ψ.ω.period = ρ.ω.period ∧ ψ.ω.width = ρ.ω.width ∧
      (ψ.ω.IsOrdinary → |readoutOffset ψ.ω| = |readoutOffset ρ.ω|) := by
  have hD2 : 2 ≤ span ρ.D := two_le_span_of_two_le_card hρ.1 hρ.2.1
  by_cases ha : ρ.ω.case = .a
  · exact core_chart_a_offset ⟨hρ.2.2.2, hW⟩ hρ.1 hD2 ha
  have hb : ρ.ω.case = .b := by
    unfold MarkedInner.IsOrdinary AttachCase.IsMixed at ho
    cases hc : ρ.ω.case <;> simp_all
  have hat := hρ.at hW
  have hcaa : ρ.at.ω.case = .a := by change ρ.ω.case.anti = .a; rw [hb]; rfl
  have hatl : ρ.at.ω.IsLegalNonempty :=
    ⟨hat.2.2.2, by change (ρ.ω.anti.W).Nonempty; rw [anti_W]; exact hW.image _⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := core_chart_a_offset hatl hρ.1 hD2 hcaa
  have hP : IsConnectedSkew ρ.parent := hρ.2.2.2.isConnectedSkew_compose hρ.1
  have hpar : ρ.at.parent = antitranspose ρ.parent := Chart.at_parent hρ ho
  refine ⟨ψ, h1, ?_, ?_, ?_, fun hψo => ?_⟩
  · change ψ.IsChartOf (coreDiagram (ρ.at.ω.compose ρ.at.D)) at h2
    have e : ρ.at.ω.compose ρ.at.D = ρ.at.parent := rfl
    rw [e, hpar, coreDiagram_antitranspose hP] at h2; exact h2
  · rw [h3]; exact period_anti ρ.ω
  · rw [h4]; exact width_anti ρ.ω
  · rw [h5 hψo]
    obtain ⟨s, t, hph⟩ := hatl.exists_phases
    rw [readoutOffset_case_a hatl hcaa hph]
    have hl : ρ.ω.IsLegalNonempty := ⟨hρ.2.2.2, hW⟩
    have hph' : ρ.ω.anti.IsPhases s t := hph
    rw [readoutOffset_case_b hl hb hph', abs_sub_comm]

end SkewRibbonPeriod
