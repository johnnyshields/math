/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailBootstrap
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerHH2

/-!
# The calibrated root of the source mark

The root `α` at which the intrinsic monic of the mark is the affine factor depends on the mark
alone, so it is obtained from the untranslated composition and serves every translate of it.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing

theorem calibrated_root_exists {F H : Diagram} {χ : Chart} {s : ℤ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) (hph : χ.ω.IsPhases s 0) {j : ℕ} (hj : 0 < j)
    (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j) :
    ∃ α : markedCapLowerField χ.ω.width,
      noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2 := by
  let F₀ := χ.ω.compose χ.D
  obtain ⟨v, hv⟩ := hχ.2.1
  have ht : F = translate v F₀ := hv
  have hc : χ.IsSourceMinimal F₀ := (Chart.isSourceMinimal_translate_iff χ F₀ v).mp
    (by rwa [← ht])
  have hEq₀ : cellSchur F₀ = cellSchur H := by
    rwa [ht, cellSchur_translate] at hEq
  have hω : χ.ω.IsLegalNonempty := ⟨hc.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hc.1.two_le_period
  have hgrid := ordinary_one_tail_original_grid hc hW hI hH hEq₀
  dsimp only at hgrid
  obtain ⟨-, -, -, -, hHspan, -⟩ := hgrid
  have hN : span H - 1 + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    have := span_pos hH
    omega
  obtain ⟨-, -, -, -, -, α, -, -, -, -, hMono, -⟩ :=
    ordinary_one_tail_first_live_of_original hω hHH hp hc.1.1 hI hph hH hEq₀ hj hjM hAs hN
  exact ⟨α, hMono⟩

end SkewRestorationBash
