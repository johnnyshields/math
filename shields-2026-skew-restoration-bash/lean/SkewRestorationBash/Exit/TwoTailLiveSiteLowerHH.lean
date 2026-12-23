/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteLowerHH
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailLiveSiteFinal
import SkewRestorationBash.Exit.OneTailNonAsymmetricCases
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerHH5

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/LiveSiteLowerHH.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The two-tail HH live-site exit, conditional on private stationarity

The use-site form of `tt_ordinary_one_tail_chart_of_balanced_live_site`: the statement of the
two-tail HH exit (attachment case (a), phases `(s, t)` with `s < w`, `0 < t`, nonspanning zero board), with the asymmetric hypothesis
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

/-- The two-tail HH exit at a balanced live site, nonspanning zero board. -/
def tt_RibbonOrdinaryOneTailLiveSiteLowerHHExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart) (s t : ℤ), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.case = .a → χ.ω.IsPhases s t → TwoTailSector χ.ω s t → ¬ OneTailAsymmetric χ →
    OneTailLiveSite χ → ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty

/-- **The two-tail HH live-site exit, nonspanning zero board, conditional on the private stationarity of the mate.** -/
theorem tt_liveSite_lowerHH_exit_of_private
    (hPriv : ∀ (H : Diagram) (χ : Chart) (s₀ t : ℤ) (N : ℕ),
      χ.IsSourceMinimal (χ.ω.compose χ.D) → IsConnectedSkew H →
      cellSchur (χ.ω.compose χ.D) = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ →
      χ.ω.W.Nonempty → χ.ω.case = .a → χ.ω.IsPhases s₀ t → TwoTailSector χ.ω s₀ t →
      span (χ.ω.compose χ.D) = N + 1 → span H = N + 1 → ¬ OneTailAsymmetric χ →
      OneTailLiveSite χ → OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    tt_RibbonOrdinaryOneTailLiveSiteLowerHHExit := by
  intro F H χ s t hχ hH hEq hI hW hHH hph hTT hna hlive
  have hshort := hTT.1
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
  exact tt_ordinary_one_tail_chart_of_balanced_live_site hχ₀ hW hHH hI hH hEq₀ hph hTT hshort hNF hNH α
    hα hj₀ hjM₀ hlf₀ hna' hd₀ hd₁
    (hPriv H χ s t N hχ₀ hH hEq₀ hI hW hHH hph hTT hNF hNH hna ⟨j₀, hj₀, hjM₀, hlf₀⟩)

end LowerHH

end SkewRestorationBash
