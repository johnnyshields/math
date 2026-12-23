-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/One/MixedCoreGap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/One/MixedCoreGap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/One/MixedCoreGap.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.MixedCoreOffset
import SkewRibbonPeriod.Core.CoreUniform
import SkewRibbonPeriod.ClassQuotient.Reassociation
import SkewRibbonPeriod.Reduction.CoreChartAll

/-!
# The core chart of a mixed chart carries the phase gap

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "Core construction retains the two phase
positions up to interchange", for a mixed mark.

`mixed_core_gap`: a positive mixed chart with phases `s, t` has a core chart of the same period
and width whose read-outer offset, when that chart is ordinary, has absolute value `s - t`.  This is
`mixed_core_offset` with the value of the offset recorded rather than only its nonvanishing; the
case-(d) construction exposes the phases `s, t` of the core chart, and case (c) is case (d) after
rotation, which sends `(s, t)` to `(w - t, w - s)` and keeps `s - t`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.OrdinaryFold MarkedInnerFacts SkewGluing.MarkedInner SkewMarkedFactor

/-- The core chart of a positive mixed chart: once ordinary, its read-outer offset has the
absolute value `s - t` of the phase gap of the mark. -/
def CoreGapChart (F : Diagram) (p : ℤ) (w : ℕ) (s t : ℤ) : Prop :=
  ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram F) ∧ ψ.period = p ∧
    ψ.ω.width = w ∧ (ψ.ω.IsOrdinary → |readoutOffset ψ.ω| = s - t)

/-- **Case (d).** -/
theorem mixed_core_gap_d {ω : MarkedInner} {D : Diagram} (hl : ω.IsLegalNonempty)
    (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D) (hcd : ω.case = .d) {s t : ℤ}
    (hph : ω.IsPhases s t) :
    CoreGapChart (ω.compose D) ω.period ω.width s t := by
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hlt := hl.phases_lt (Or.inr hcd) hph
  have hwp := hl.width_lt_period
  have hpc := hl.1.period_toNat_cast
  have htp : t.toNat < ω.period.toNat := by omega
  have hsp : s.toNat < ω.period.toNat := by omega
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  have hX : IsConnectedSkew (coreDiagram (ω.compose D)) := coreDiagram_isConnectedSkew hP
  have e1 : ((s.toNat : ℕ) : ℤ) = s := by omega
  have e2 : ((t.toNat : ℕ) : ℤ) = t := by omega
  rcases gB_bit hl hD hD2 htp with hb | hb <;> rcases gB_bit hl hD hD2 hsp with hb' | hb'
  · obtain ⟨ψ, a1, a2, a3, a4, a5, -, -⟩ := core_chart_dd_full hl hD hD2 hcd hph hb hb'
    exact ⟨ψ, a1, a2, a3, a5, fun ho => absurd (Or.inr a4) ho⟩
  · -- bits `(0, 1)`: a case-(a) core chart with phases `s, t`
    obtain ⟨A0, B0, hsw⟩ := core_slotWords_d01 hl hD hD2 hcd hph hb hb'
    obtain ⟨ψ, h1, h2, h3, h4, h5, h6, -, h8⟩ := hsw.exists_root_outer_phases
      (F := coreDiagram (ω.compose D)) hX (span_coreDiagram hP)
      (fun k hk1 hk2 => wordA_coreDiagram hP hk1 hk2)
      (fun k hk1 hk2 => wordB_coreDiagram hP hk1 hk2)
    rw [e1, e2] at h8
    refine ⟨ψ, h1, h2, by rw [h3]; exact hpc, h6, fun _ => ?_⟩
    rw [readoutOffset_case_a ⟨h1.2.2.2, h5⟩ h4 h8, abs_of_pos (by omega)]
  · -- bits `(1, 0)`: a case-(b) core chart with phases `s, t`
    obtain ⟨A0, B0, hsw⟩ := core_slotWords_d10 hl hD hD2 hcd hph hb hb'
    have hsp' := span_coreDiagram hP
    obtain ⟨χ', h1, h2, h3, h4, h5, h6, -, h8⟩ := hsw.exists_root_outer_phases
      (F := antitranspose (coreDiagram (ω.compose D))) (isConnectedSkew_antitranspose hX)
      (by rw [span_antitranspose, hsp'])
      (fun k hk1 hk2 => by
        rw [ordFold_wordA_antitranspose hX (by exact_mod_cast hk1) (by
          rw [hsp']; exact_mod_cast hk2), wordB_coreDiagram hP hk1 hk2]; rfl)
      (fun k hk1 hk2 => by
        rw [ordFold_wordB_antitranspose hX (by exact_mod_cast hk1) (by
          rw [hsp']; exact_mod_cast hk2), wordA_coreDiagram hP hk1 hk2]; rfl)
    have hord : ¬ χ'.ω.case.IsMixed := by simp [h4, AttachCase.IsMixed]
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
    · rw [readoutOffset_case_b hψl hψb hph', abs_of_neg (by omega)]
      ring
  · obtain ⟨ψ, a1, a2, a3, a4, a5, -, -⟩ := core_chart_d11_full hl hD hD2 hcd hph hb hb'
    exact ⟨ψ, a1, a2, a3, a5, fun ho => absurd (Or.inl a4) ho⟩

/-- **The core chart of a positive mixed chart has nonzero offset once ordinary.** -/
theorem mixed_core_gap {ρ : Chart} (hρ : ρ.IsProperLegal) (hm : ρ.ω.case.IsMixed) {s t : ℤ}
    (hph : ρ.ω.IsPhases s t) :
    CoreGapChart ρ.parent ρ.period ρ.ω.width s t := by
  obtain ⟨hD, hDc, hEc, hω⟩ := hρ
  have hD2 : 2 ≤ span ρ.D := two_le_span_of_two_le_card hD hDc
  have hl : ρ.ω.IsLegalNonempty := ⟨hω, W_nonempty_of_mixed ⟨hD, hDc, hEc, hω⟩ hm⟩
  rcases hm with hc | hd
  swap
  · exact mixed_core_gap_d hl hD hD2 hd hph
  -- case (c): rotate to case (d)
  have hρ : ρ.IsProperLegal := ⟨hD, hDc, hEc, hω⟩
  have hlr : ρ.ω.rotate.IsLegalNonempty := hl.rotate
  have hcd : ρ.ω.rotate.case = .d := by change ρ.ω.case.rotate = .d; rw [hc]; rfl
  have hDR : IsConnectedSkew (rotate ρ.D) := isConnectedSkew_rotate hD
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ :=
    mixed_core_gap_d hlr hDR (by rw [span_rotate]; exact hD2) hcd (hl.isPhases_rotate hph)
  -- the rotated parent
  have hRP : ρ.rotate.IsChartOf (rotate ρ.parent) :=
    Chart.isChartOf_rotate hρ ⟨0, (SkewGluing.translate_zero).symm⟩
  obtain ⟨t₀, ht₀⟩ := hRP
  have hP : IsConnectedSkew ρ.parent := hω.isConnectedSkew_compose hD
  have eC : coreDiagram (ρ.ω.rotate.compose (rotate ρ.D)) =
      coreDiagram (rotate ρ.parent) := by
    rw [ht₀]
    exact (coreDiagram_translate (hlr.1.isConnectedSkew_compose hDR) t₀).symm
  rw [eC] at h2
  obtain ⟨u, hu⟩ := coreDiagram_rotate hP
  rw [hu] at h2
  have h2' := Chart.isChartOf_rotate h1 h2
  rw [rotate_translate_eq, SkewGluing.rotate_rotate] at h2'
  obtain ⟨t₁, ht₁⟩ := h2'
  refine ⟨ψ.rotate, h1.rotate, ⟨t₁ + u, ?_⟩, ?_, ?_, fun ho => ?_⟩
  · have := congrArg (SkewGluing.translate u) ht₁
    rwa [SkewGluing.translate_translate, SkewGluing.translate_translate, add_neg_cancel,
      SkewGluing.translate_zero, add_comm u t₁] at this
  · change ψ.ω.rotate.period = ρ.ω.period
    rw [period_rotate]; change ψ.period = _; rw [h3, period_rotate]
  · change ψ.ω.rotate.width = ρ.ω.width
    rw [width_rotate, h4, width_rotate]
  · have hψo : ψ.ω.IsOrdinary := by
      have := isOrdinary_rotate ho
      change ψ.ω.rotate.rotate.IsOrdinary at this
      rwa [MarkedInner.rotate_rotate] at this
    change |readoutOffset ψ.ω.rotate| = s - t
    rw [readoutOffset_rotate h1.2.2.2 hψo, h5 hψo]
    ring

end SkewRibbonPeriod
