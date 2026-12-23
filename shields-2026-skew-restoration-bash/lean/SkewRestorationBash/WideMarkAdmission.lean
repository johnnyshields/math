/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CellMarkSmallBand
import SkewRestorationBash.EqualHeadAdmission
import SkewRestorationBash.LineHeadAgreement
import SkewRestorationBash.WideCoprimeLine
import SkewRestorationBash.WideEmptyFold
import SkewRestorationBash.WideNonemptyFold

/-!
# Original mark admission in the wide band

At the actual nondividing lower entrance, gcd greater than one produces a
fold on the original source, contrary to its minimum. The coprime case is
an actual lower line. Its full boundary congruences force the two original
heads to agree, so the occurrence-free prefix square admits the mark.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- `a26admit:large-band`: source minimality excludes the actual ordinary,
mixed, and EMPTY folds. The remaining lower diagram is literally a line. -/
theorem actual_wide_lower_line {F : Diagram} {χ ψ : Chart}
    (hχ : χ.IsSourceMinimal F) (hψ : ψ.IsProperLegal) (hψE : ψ.IsChartOf χ.ω.E)
    (hq : 2 ≤ ψ.period) (hw : 2 * ψ.period - 1 ≤ χ.ω.widthZ)
    (hnd : ¬ ψ.period.toNat ∣ χ.period.toNat) :
    IsRowDiagram ψ.ω.E ∨ IsColumnDiagram ψ.ω.E := by
  have hω := hχ.1.2.2.2
  have hwp : 0 < χ.ω.widthZ := by omega
  have hω' : χ.ω.IsLegalNonempty := by
    refine ⟨hω, Finset.nonempty_iff_ne_empty.mpr ?_⟩
    intro he
    exact (ne_of_gt hwp) ((show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero)
  have hq₀ : 0 < ψ.period := by omega
  have hg₀ := Int.gcd_pos_of_ne_zero_right χ.period hq₀.ne'
  by_cases hg : Int.gcd χ.period ψ.period = 1
  · obtain ⟨v, hv⟩ := hψE
    have hE : χ.ω.E = SkewGluing.translate v (ψ.ω.compose ψ.D) := hv
    exact actual_coprime_wide_line hω' hψ.2.2.2 hψ.1 hq hE hw hg
  have hg₂ : 2 ≤ Int.gcd χ.period ψ.period := by omega
  by_cases hW : ψ.ω.W = ∅
  · exact (actual_empty_wide_source_exit hχ hψ hψE hq hW hw hnd hg₂).elim
  · exact (actual_nonempty_wide_source_exit hχ hψ hψE hq
      (Finset.nonempty_iff_ne_empty.mpr hW) (Or.inr hw) hnd hg₂).elim

/-- The actual nondividing line branch of `a26wide:line-refinement` supplies
the original mark on any connected coequal inner, at every legal width. -/
theorem actual_line_refinement_mark_admission {ω η : MarkedInner} (hω : ω.IsLegal)
    (hη : η.IsLegal) (hline : IsRowDiagram η.E ∨ IsColumnDiagram η.E)
    (hq : 2 ≤ η.period) {A Y : Diagram} (hA : IsConnectedSkew A) (hY : IsConnectedSkew Y)
    {v : ℤ × ℤ} (hE : ω.E = SkewGluing.translate v (η.compose A))
    (hnd : ¬ η.period ∣ ω.period) (hSchur : cellSchur ω.E = cellSchur Y) :
    let α := ω.translate (-(sw ω.E))
    let β : MarkedInner := ⟨SkewGluing.normalize Y, α.W, ω.v, ω.case⟩
    let γ := β.translate (sw Y)
    γ.IsLegal ∧ γ.E = Y ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
      γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  by_cases hW : ω.W = ∅
  · have hwZ := (show ω.IsLegalEmpty from ⟨hω, hW⟩).width_zero
    have hw : ω.width = 0 := by
      change (ω.width : ℤ) = 0 at hwZ
      exact_mod_cast hwZ
    exact zero_width_mark_transfer hω hY hSchur hw
  · have hω' : ω.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.mpr hW⟩
    have hheads : ∀ k : ℕ, k ≤ ω.width →
        Xw ω.E (k : ℤ) = Xw (SkewGluing.rotate ω.E) (k : ℤ) ∧
        Yw ω.E (k : ℤ) = Yw (SkewGluing.rotate ω.E) (k : ℤ) := by
      rcases hline with h | h
      · exact (row_refinement_forces_parallel_heads hω' hη h hq hA hE hnd).2.2
      · exact (column_refinement_forces_parallel_heads hω' hη h hq hA hE hnd).2.2
    exact (occurrence_free_equal_head_admission hω' hY hSchur hheads).2.2.2

/-- The actual wide-band lower fork suffices to recover both original windows
and transfer the complete original mark to an arbitrary connected coequal
inner. No chart, occurrence, or preliminary cut on the mate is required. -/
theorem actual_wide_mark_admission {F Y : Diagram} {χ ψ : Chart}
    (hχ : χ.IsSourceMinimal F) (hψ : ψ.IsProperLegal) (hψE : ψ.IsChartOf χ.ω.E)
    (hq : 2 ≤ ψ.period) (hw : 2 * ψ.period - 1 ≤ χ.ω.widthZ)
    (hnd : ¬ ψ.period.toNat ∣ χ.period.toNat)
    (hY : IsConnectedSkew Y) (hSchur : cellSchur χ.ω.E = cellSchur Y) :
    let α := χ.ω.translate (-(sw χ.ω.E))
    let β : MarkedInner := ⟨SkewGluing.normalize Y, α.W, χ.ω.v, χ.ω.case⟩
    let γ := β.translate (sw Y)
    HasPhysicalSquareCutBefore Y (χ.ω.width + 1) ∧
      HasPhysicalSquareCutBefore (SkewGluing.rotate Y) (χ.ω.width + 1) ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E) χ.ω.width ∧
      γ.IsLegal ∧ γ.E = Y ∧ γ.period = χ.ω.period ∧ γ.width = χ.ω.width ∧
        γ.case = χ.ω.case ∧ γ.v = χ.ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  have hω := hχ.1.2.2.2
  have hwp : 0 < χ.ω.widthZ := by omega
  have hω' : χ.ω.IsLegalNonempty := by
    refine ⟨hω, Finset.nonempty_iff_ne_empty.mpr ?_⟩
    intro he
    exact (ne_of_gt hwp) ((show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero)
  have hndZ : ¬ ψ.ω.period ∣ χ.ω.period := by
    intro he
    apply hnd
    apply Int.natCast_dvd_natCast.mp
    rw [hψ.period_toNat, hχ.1.period_toNat]
    exact he
  have hline := actual_wide_lower_line hχ hψ hψE hq hw hnd
  obtain ⟨v, hv⟩ := hψE
  have hE : χ.ω.E = SkewGluing.translate v (ψ.ω.compose ψ.D) := hv
  apply occurrence_free_equal_head_admission hω' hY hSchur
  rcases hline with h | h
  · exact (row_refinement_forces_parallel_heads hω' hψ.2.2.2 h hq hψ.1 hE hndZ).2.2
  · exact (column_refinement_forces_parallel_heads hω' hψ.2.2.2 h hq hψ.1 hE hndZ).2.2

end SkewRestorationBash
