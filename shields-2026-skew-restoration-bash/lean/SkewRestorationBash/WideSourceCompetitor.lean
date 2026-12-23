/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.WideEmptyFold
import SkewRestorationBash.WideNonemptyFold

/-!
# The proper competitor from a wide residue fold

The two aligned lifts preserve the marked inner up to translation. Its
width is the actual common remainder, not merely a smaller chart score.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

private theorem width_difference_dvd_of_chart {ω : MarkedInner} {ψ : Chart}
    (hω : ω.IsLegal) (hψ : ψ.IsProperLegal) (hψE : ψ.IsChartOf ω.E)
    {g : ℤ} (hpg : g ∣ ω.period) (hqg : g ∣ ψ.period) :
    g ∣ ω.widthZ - ψ.ω.widthZ := by
  obtain ⟨v, hv⟩ := hψE
  have hN : (span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.span_eq
  have hN' : (span ω.E : ℤ) = (span ψ.D : ℤ) * ψ.period + ψ.ω.widthZ := by
    have he : ω.E = SkewGluing.translate v (ψ.ω.compose ψ.D) := hv
    rw [he, span_translate]
    exact MarkedInner.span_compose_Z hψ.2.2.2 hψ.1
  have hd : ω.widthZ - ψ.ω.widthZ = (span ψ.D : ℤ) * ψ.period - ω.period := by omega
  rw [hd]
  exact dvd_sub (dvd_mul_of_dvd_right hqg _) hpg

/-- Lift a proper gcd-period fold from the actual lower inner to the unchanged
original source, retaining both strict area bounds and the exact width residue. -/
theorem wide_source_competitor_of_fold {F : Diagram} {χ ψ κ : Chart}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F)
    (hψ : ψ.IsProperLegal) (hψE : ψ.IsChartOf χ.ω.E)
    (hκ : κ.IsProperLegal) (hκK : κ.IsChartOf ψ.ω.E)
    (hper : κ.period = (Int.gcd χ.period ψ.period : ℤ))
    (hw : Int.gcd χ.period ψ.period ≤ χ.ω.width) :
    ∃ δ : Chart, δ.IsProperLegal ∧ δ.IsChartOf F ∧
      δ.period = Int.gcd χ.period ψ.period ∧
      δ.ω.width = ψ.ω.width % Int.gcd χ.period ψ.period ∧
      δ.ω.width = χ.ω.width % Int.gcd χ.period ψ.period ∧
      δ.ω.width < χ.ω.width ∧ δ.D.card < F.card ∧ δ.ω.E.card < F.card := by
  let g := Int.gcd χ.period ψ.period
  have hqg : (g : ℤ) ∣ ψ.period := Int.gcd_dvd_right _ _
  have hpg : (g : ℤ) ∣ χ.period := Int.gcd_dvd_left _ _
  obtain ⟨ξ, _, _, u, hξ, hξE, hξMark, hξper, _, _, _, _⟩ :=
    FoldSupplied.exists_lifted_chart hψ hκ hψE hκK (by rw [hper]; exact hqg)
  obtain ⟨δ, _, _, v, hδ, hδF, hδMark, hδper, _, _, _, _⟩ :=
    FoldSupplied.exists_lifted_chart hχ hξ hF hξE (by rw [hξper, hper]; exact hpg)
  have hdper : δ.period = (g : ℤ) := hδper.trans (hξper.trans hper)
  have hdw : δ.ω.width = κ.ω.width := by
    rw [hδMark, width_translate, hξMark, width_translate]
  have hwκZ : (κ.ω.width : ℤ) < (g : ℤ) := by
    have h := hκ.2.2.2.2.2.1.2
    change (κ.ω.width : ℤ) < κ.period at h
    rwa [hper] at h
  have hwκ : κ.ω.width < g := by exact_mod_cast hwκZ
  have hκg : (g : ℤ) ∣ κ.period := by
    rw [hper]
  have hK := width_difference_dvd_of_chart hψ.2.2.2 hκ hκK hqg hκg
  have hE := width_difference_dvd_of_chart hχ.2.2.2 hψ hψE hpg hqg
  have congK := PeriodWords.emod_eq_of_dvd_sub hK
  have congE := PeriodWords.emod_eq_of_dvd_sub hE
  change (ψ.ω.width : ℤ) % (g : ℤ) = (κ.ω.width : ℤ) % (g : ℤ) at congK
  change (χ.ω.width : ℤ) % (g : ℤ) = (ψ.ω.width : ℤ) % (g : ℤ) at congE
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hwκZ] at congK
  have wK : ψ.ω.width % g = κ.ω.width := by
    rw [← Int.natCast_mod] at congK
    exact_mod_cast congK
  have wE : χ.ω.width % g = ψ.ω.width % g := by
    rw [← Int.natCast_mod, ← Int.natCast_mod] at congE
    exact_mod_cast congE
  refine ⟨δ, hδ, hδF, hdper, hdw.trans wK.symm, hdw.trans (wK.symm.trans wE.symm), ?_,
    hδ.outer_card_lt_of_chartOf hδF, hδ.inner_card_lt_of_chartOf hδF⟩
  rw [hdw]
  exact hwκ.trans_le hw

/-- `a26wide:source-exits` and the EMPTY extension from `a26admit:large-band`:
construct the proper original-source competitor, with its exact gcd period,
its common width remainder, and both strict areas, before comparing scores. -/
theorem actual_wide_source_competitor {F : Diagram} {χ ψ : Chart}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F)
    (hψ : ψ.IsProperLegal) (hψE : ψ.IsChartOf χ.ω.E)
    (hq : 2 ≤ ψ.period) (hnd : ¬ ψ.period.toNat ∣ χ.period.toNat)
    (hg₂ : 2 ≤ Int.gcd χ.period ψ.period)
    (hwide :
      (ψ.ω.W.Nonempty ∧ ((¬ χ.ω.case.IsMixed ∧ ψ.period - 1 ≤ χ.ω.widthZ) ∨
        2 * ψ.period - 1 ≤ χ.ω.widthZ)) ∨
      (ψ.ω.W = ∅ ∧ 2 * ψ.period - 1 ≤ χ.ω.widthZ)) :
    ∃ δ : Chart, δ.IsProperLegal ∧ δ.IsChartOf F ∧
      δ.period = Int.gcd χ.period ψ.period ∧
      δ.ω.width = ψ.ω.width % Int.gcd χ.period ψ.period ∧
      δ.ω.width = χ.ω.width % Int.gcd χ.period ψ.period ∧
      δ.ω.width < χ.ω.width ∧ δ.D.card < F.card ∧ δ.ω.E.card < F.card := by
  let g := Int.gcd χ.period ψ.period
  have hgq : (g : ℤ) ∣ ψ.period := Int.gcd_dvd_right _ _
  have hgp : (g : ℤ) ∣ χ.period := Int.gcd_dvd_left _ _
  have hqDiv : g ∣ ψ.period.toNat := Int.natCast_dvd_natCast.mp (hψ.period_toNat.symm ▸ hgq)
  have hpDiv : g ∣ χ.period.toNat := Int.natCast_dvd_natCast.mp (hχ.period_toNat.symm ▸ hgp)
  have hglt : g < ψ.period.toNat := by
    apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqDiv)
    intro he
    exact hnd (he ▸ hpDiv)
  have hw : ψ.period - 1 ≤ χ.ω.widthZ := by
    rcases hwide with ⟨_, ⟨_, he⟩ | he⟩ | ⟨_, he⟩ <;> omega
  have hω : χ.ω.IsLegalNonempty := by
    refine ⟨hχ.2.2.2, Finset.nonempty_iff_ne_empty.mpr ?_⟩
    intro he
    have h := (show χ.ω.IsLegalEmpty from ⟨hχ.2.2.2, he⟩).width_zero
    omega
  have hgw : g ≤ χ.ω.width := by
    have hgZ : (g : ℤ) < ψ.period := by
      rw [← hψ.period_toNat]
      exact_mod_cast hglt
    have hc : (χ.ω.width : ℤ) = χ.ω.widthZ := rfl
    exact_mod_cast (show (g : ℤ) ≤ (χ.ω.width : ℤ) by omega)
  obtain ⟨v, hv⟩ := hψE
  have hE : χ.ω.E = SkewGluing.translate v (ψ.ω.compose ψ.D) := hv
  obtain ⟨κ, hκ, hκK, hκp⟩ : ∃ κ : Chart,
      κ.IsProperLegal ∧ κ.IsChartOf ψ.ω.E ∧ κ.period = (g : ℤ) := by
    rcases hwide with ⟨hW, hb⟩ | ⟨hW, hb⟩
    · exact actual_nonempty_wide_fold hω ⟨hψ.2.2.2, hW⟩ hψ.1 hq hE hb hg₂ hglt
    · obtain ⟨κ, hκ, hκK, hκp, _⟩ :=
        actual_empty_wide_fold hω ⟨hψ.2.2.2, hW⟩ hψ.1 hq hE hb hg₂ hglt
      exact ⟨κ, hκ, hκK, hκp⟩
  exact wide_source_competitor_of_fold hχ hF hψ ⟨v, hv⟩ hκ hκK hκp hgw

end SkewRestorationBash
