/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.ChartDecoding
import SkewAreaInduction.CurrentRootTransport

/-!
# The chart and prescribed-fiber receipts

Formalizes the decoder handoff in `rs:word-test` and the strict-area and prescribed-fiber steps
in `rs:fiber`. The word test takes a given legal marked inner and both complete closed words
on the specified mate. The resulting chart uses the actual cell composition, including the
mixed supplements. The current-area key comparison is used only after a proper chart of the
specified mate is available.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- The two occupied factors of an actual proper chart lie in `[2, |H| - 1]` (`rs:fiber`). -/
theorem chart_factor_bounds {H : Diagram} {ψ : Chart}
    (hproper : ψ.IsProperLegal) (hchart : ψ.IsChartOf H) :
    (2 ≤ ψ.D.card ∧ ψ.D.card ≤ H.card - 1) ∧
      (2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card ≤ H.card - 1) := by
  exact ⟨⟨hproper.2.1, Nat.le_pred_of_lt (hproper.outer_card_lt_of_chartOf hchart)⟩,
    ⟨hproper.2.2.1, Nat.le_pred_of_lt (hproper.inner_card_lt_of_chartOf hchart)⟩⟩

/-- An actual proper chart of the specified mate gives membership in the fiber of the prescribed
source minimum (`rs:fiber`). Here `n + 1` is the original occupied area. -/
theorem prescribed_fiber_of_chart {n : ℕ} (hJ : JointPackage n)
    {F H : Diagram} {χ ψ : Chart} (hχ : χ.IsSourceMinimal F)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1)
    (hH : IsConnectedSkew H) (hproper : ψ.IsProperLegal) (hchart : ψ.IsChartOf H) :
    H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  mem_fiber_of_current_rooted_mate hJ (isConnectedSkew_of_isSourceMinimal hχ) hH hs hn hχ
    ⟨ψ, hproper, hchart⟩

/-- Recover a proper chart of the specified mate from both literal native closed words
(`rs:word-test`), then return both occupied-area bounds and the prescribed fiber (`rs:fiber`).
Only the given legal mark and its fixed word slots are used in the decoder. -/
theorem prescribed_fiber_of_native_words {n : ℕ} (hJ : JointPackage n)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    {ω : MarkedInner} (hω : ω.IsLegal) (hf : 2 ≤ ω.period)
    {s t : ℤ} (hph : ω.HasPhases s t) {m : ℕ} (hm : 2 ≤ m)
    (hN : (span H : ℤ) = m * ω.period + ω.widthZ)
    (hnat : ∀ k : ℤ, 0 ≤ k → k ≤ (span H : ℤ) →
      (k % ω.period ∉ holesB ω.case s t → Xw H k = Xw ω.E (natPos ω.period m k)) ∧
      (k % ω.period ∉ holesA ω.case s t → Yw H k = Yw ω.E (natPos ω.period m k))) :
    ∃ ψ : Chart, ψ.ω = ω ∧ span ψ.D = m ∧ ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
      (2 ≤ ψ.D.card ∧ ψ.D.card ≤ n) ∧ (2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card ≤ n) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  obtain ⟨ψ, hmark, hspan, hproper, hchart, _, _⟩ :=
    proper_chart_of_native_words hω hf hph hH hm hN hnat
  have hHn : H.card = n + 1 :=
    (SkewAreaInduction.card_eq_of_cellSchur_eq
      (isConnectedSkew_of_isSourceMinimal hχ) hH hs).symm.trans hn
  have hb := chart_factor_bounds hproper hchart
  rw [hHn, Nat.add_sub_cancel] at hb
  exact ⟨ψ, hmark, hspan, hproper, hchart, hb.1, hb.2,
    prescribed_fiber_of_chart hJ hχ hs hn hH hproper hchart⟩

end SkewRestorationBash
