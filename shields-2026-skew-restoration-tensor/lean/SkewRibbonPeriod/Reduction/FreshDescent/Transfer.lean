-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/FreshDescent/Transfer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/FreshDescent/Transfer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/FreshDescent/Transfer.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.FreshDescent.Strip
import SkewGluing.MainTheorems
import SkewRibbonPeriod.Reduction.NonlineExit

/-!
# The same marked factor at the other parent

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:fresh-descent`): "full transport supplies the same marked factor at both
parents".  In a class whose source-minimal fibers are full, a source-minimal chart `ψ` of `F`
transports to a source-minimal chart `ψ'` of any other member `H`, with the same marked inner up
to rotation and the same outer function.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem key_period {χ χ' : Chart} (h : χ.key = χ'.key) : χ.ω.period = χ'.ω.period :=
  key_period_eq h

/-- **Full transport of a fresh minimum.** -/
theorem fresh_transport {F H : Diagram} {ψ : Chart} (hF : FullFiberClass F)
    (hψ : ψ.IsSourceMinimal F) (hHc : IsConnectedSkew H) (hHs : cellSchur H = cellSchur F)
    (hHroot : HasProperChart H) :
    ∃ (ψ' : Chart) (t : ℤ × ℤ), ψ'.IsSourceMinimal H ∧ ψ'.period = ψ.period ∧
      cellSchur ψ'.D = cellSchur ψ.D ∧ (ψ'.ω = ψ.ω ∨ ψ'.ω = ψ.ω.rotate) ∧
      H = translate t ψ'.parent := by
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hψ.2.1
    exact isConnectedSkew_translate _ (hψ.1.2.2.2.isConnectedSkew_compose hψ.1.1)
  have hcl : connectedClass (cellSchur F) H := ⟨hHc, hHs⟩
  have hfib := (hF ψ hψ H).1 hcl
  obtain ⟨F', ⟨A, hAc, hA2, hAs, hF'⟩, t, hHt⟩ := id hfib
  -- the transported chart
  have hψl := hψ.1.2.2.2
  have hψE := hψ.1.2.2.1
  obtain ⟨ω', hω'l, hω'E, hω'c, hω'p, hF'e⟩ : ∃ ω' : MarkedInner, ω'.IsLegal ∧ 2 ≤ ω'.E.card ∧
      (ω' = ψ.ω ∨ ω' = ψ.ω.rotate) ∧ ω'.period = ψ.ω.period ∧ F' = ω'.compose A := by
    rcases hF' with rfl | rfl
    · exact ⟨ψ.ω, hψl, hψE, Or.inl rfl, rfl, rfl⟩
    · refine ⟨ψ.ω.rotate, isLegal_rotate hψl, ?_, Or.inr rfl, rfl, rfl⟩
      change 2 ≤ (SkewGluing.rotate ψ.ω.E).card
      rw [Chart.card_rotate]; exact hψE
  let ψ₀ : Chart := ⟨A, ω'⟩
  have hψ₀p : ψ₀.IsProperLegal := ⟨hAc, hA2, hω'E, hω'l⟩
  have hψ₀H : ψ₀.IsChartOf H := ⟨t, hHt.trans (by rw [hF'e]; rfl)⟩
  -- a source-minimal chart at H has the same key as ψ
  obtain ⟨ψ'', hψ''⟩ := Chart.exists_isSourceMinimal (F := H) hHroot
  have hroot : HasProperChart F := ⟨ψ, hψ.1, hψ.2.1⟩
  have hreach := ((source_minimal_domination (cellSchur F) ⟨F, ⟨hFc, rfl⟩⟩ ψ hψ).2
    ⟨H, hcl⟩).1.mpr (hfib)
  have hkey := (component_key.2 (cellSchur F) ⟨F, ⟨hFc, rfl⟩⟩ ⟨H, hcl⟩ hroot hHroot).2 hreach
  obtain ⟨χa, χb, ha, hb, hk⟩ := hkey
  have k1 := component_key.1 F hFc χa ψ ha hψ
  have k2 := component_key.1 H hHc χb ψ'' hb hψ''
  have hkψ : ψ.key = ψ''.key := by rw [← k1, hk, k2]
  have hper : ψ''.ω.period = ψ.ω.period := (key_period hkψ).symm
  have hscore : ψ₀.score = ψ''.score := by
    rw [Chart.IsProperLegal.score_eq hψ₀p hψ₀H, Chart.IsProperLegal.score_eq hψ''.1 hψ''.2.1]
    have : ψ₀.period = ψ''.period := by
      change ω'.period = ψ''.ω.period
      rw [hω'p, hper]
    rw [this]
  refine ⟨ψ₀, t, ⟨hψ₀p, hψ₀H, fun χ'' h1 h2 => ?_⟩, ?_, ?_, hω'c, ?_⟩
  · rw [hscore]; exact hψ''.2.2 χ'' h1 h2
  · change ω'.period = ψ.ω.period; exact hω'p
  · exact hAs
  · rw [hHt, hF'e]; rfl

end SkewRibbonPeriod
