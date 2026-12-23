/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteFinal
import SkewRestorationBash.Exit.OneTailNonAsymmetricCases
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerHH5

/-!
# The lower-only HH live-site exit, conditional on private stationarity

The use-site form of `ordinary_one_tail_chart_of_balanced_live_site`: the statement of the
lower-only HH exit (attachment case (a), phases `(s, 0)` with `s < w`), with the asymmetric hypothesis
replaced by balance (`¬OneTailAsymmetric χ`) and a live site (`OneTailLiveSite χ`).  The source
need not be the composed source itself: a translate of it is allowed, as in the asymmetric chain.

**Conditional on the supplier `hPriv`** of the private stationarity of the specified mate
(`rs:two-window-cutoff`), which is the only open input.  Intermediate form.

Sorry-free.
-/

open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section LowerHH

/-- The lower-only HH exit at a balanced live site. -/
def RibbonOrdinaryOneTailLiveSiteLowerHHExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart) (s : ℤ), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.case = .a → χ.ω.IsPhases s 0 → s < χ.ω.widthZ → ¬ OneTailAsymmetric χ →
    OneTailLiveSite χ → ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty

/-- The intrinsic pole of the marked part exists. -/
theorem exists_marked_pole {ω : MarkedInner} (hω : ω.IsLegalNonempty) :
    ∃ α : markedCapLowerField ω.width,
      noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2 := by
  have hW := hω.nonemptyMark.2.1
  have hw : 0 < ω.width := by
    have h : (1 : ℤ) ≤ (ω.width : ℤ) := hω.width_pos
    omega
  have ht : (cellProfile ω.W).2.xi 0 = (ω.width : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hW).symm
  let P := (cellProfile ω.W).2
  exact ⟨liveSchurRoot (livePhysicalLowerLetters ω.width)
    (noTailPanelRows P ht) (noTailPanelCols P ht) (noTailProperLower P ht)⁻¹,
    (ordinary_no_tail_intrinsic_anchor P ht hw).2⟩

/-- **The lower-only HH live-site exit, conditional on the private stationarity of the mate.** -/
theorem liveSite_lowerHH_exit_of_private
    (hPriv : ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ),
      χ.IsSourceMinimal (χ.ω.compose χ.D) → IsConnectedSkew H →
      cellSchur (χ.ω.compose χ.D) = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ →
      χ.ω.W.Nonempty → χ.ω.case = .a → χ.ω.IsPhases s₀ 0 → s₀ < χ.ω.widthZ →
      span (χ.ω.compose χ.D) = N + 1 → span H = N + 1 → ¬ OneTailAsymmetric χ →
      OneTailLiveSite χ → OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    RibbonOrdinaryOneTailLiveSiteLowerHHExit := by
  intro F H χ s hχ hH hEq hI hW hHH hph hshort hna hlive
  obtain ⟨v, hv⟩ := hχ.2.1
  have ht : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    (Chart.isSourceMinimal_translate_iff χ (χ.ω.compose χ.D) v).mp (by rwa [← ht])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ₀
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    rw [ht, cellSchur_translate] at hEq
    exact hEq
  obtain ⟨N, hNF⟩ : ∃ N, span (χ.ω.compose χ.D) = N + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF₀; omega⟩
  obtain ⟨hM, hw0, -, -, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ₀ hW hI hH hEq₀
  have hNH : span H = N + 1 := by
    have := (span_eq_of_cellSchur_eq hF₀ hH hEq₀).symm
    omega
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hω : χ.ω.IsLegalNonempty := ⟨hχ₀.1.2.2.2, hW⟩
  obtain ⟨α, hα⟩ := exists_marked_pole hω
  obtain ⟨j₀, hj₀, hjM₀, hlf₀⟩ := hlive
  have hna' : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j := by
    intro j hj hjM
    by_contra hne
    exact hna ⟨j, hj, hjM, hne⟩
  exact ordinary_one_tail_chart_of_balanced_live_site hχ₀ hW hHH hI hH hEq₀ hph hshort hNF hNH α
    hα hj₀ hjM₀ hlf₀ hna' hd₀ hd₁
    (hPriv H χ s N hχ₀ hH hEq₀ hI hW hHH hph hshort hNF hNH hna ⟨j₀, hj₀, hjM₀, hlf₀⟩)

end LowerHH

end SkewRestorationBash
