-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/LowerFull.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/LowerFull.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/LowerFull.lean (spanning ribbon head inclusions)
import SkewRibbonPeriod.Defs

/-!
# Full fibers below the current area

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `lem:lower-full`).

Under `JointBelow n`, a connected diagram of area less than `n` is either chartless with its
whole connected Schur class its rotation mates, or every prescribed source-minimal chart has the
entire connected Schur class as its fiber.  The proof follows the paper: rootedness transfer and
the component-key and domination theorems of `SkewGluing`.

This is the full-fiber dichotomy of the lemma.  Its factor-reversal exhaustion clause is
`towers_exhaust_below`, and the two together are `lower_full_with_exhaustion`
(`SkewRibbonPeriod.CoreClass.FactorReversal`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- Every member of the connected Schur class of a connected diagram `G` of area `< n` has area
`< n`. -/
theorem class_card_lt {n : ℕ} {G H : Diagram} (hG : IsConnectedSkew G) (hn : G.card < n)
    (hH : connectedClass (cellSchur G) H) : H.card < n := by
  have := SkewGluing.card_eq_of_cellSchur_eq hG hH.1.1 hH.2
  omega

theorem jointAt_of_below {n : ℕ} (hJ : JointBelow n) {G : Diagram} (hG : IsConnectedSkew G)
    (hn : G.card < n) : JointAt (cellSchur G) :=
  hJ _ fun _ hH => class_card_lt hG hn hH

/-- **`lem:lower-full`.**  Under `JointBelow n`, a connected diagram `G` of area less than `n` is
either chartless, with connected Schur class its rotation mates, or rooted with every
source-minimal chart `χ` having full fiber: the connected Schur class of `G` is exactly the
fiber `𝓕(ω, s_D)` read up to translation. -/
theorem lower_full {n : ℕ} (hJ : JointBelow n) {G : Diagram} (hG : IsConnectedSkew G)
    (hn : G.card < n) :
    (¬ HasProperChart G ∧ ∀ H, connectedClass (cellSchur G) H → RotationMates G H) ∨
    (HasProperChart G ∧ ∀ χ : Chart, χ.IsSourceMinimal G → ∀ H,
      connectedClass (cellSchur G) H ↔ H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)) := by
  obtain ⟨hT, hE, hK⟩ := jointAt_of_below hJ hG hn
  have hGc : connectedClass (cellSchur G) G := ⟨hG, rfl⟩
  by_cases hr : HasProperChart G
  · right
    refine ⟨hr, fun χ hχ H => ?_⟩
    have hHr : connectedClass (cellSchur G) H → HasProperChart H := fun hH =>
      hT ⟨G, hGc, hr⟩ H hH
    constructor
    · intro hH
      obtain ⟨χ', hχ'⟩ := Chart.exists_isSourceMinimal (F := H) (hHr hH)
      have hkey := hK G H hGc hH hr (hHr hH) χ χ' hχ hχ'
      have hreach := (component_key.2 (cellSchur G) ⟨G, hGc⟩ ⟨H, hH⟩ hr (hHr hH)).1
        ⟨χ, χ', hχ, hχ', hkey⟩
      exact (((source_minimal_domination (cellSchur G) ⟨G, hGc⟩ χ hχ).2 ⟨H, hH⟩).1).1 hreach
    · intro hH
      exact (hχ.fiberClass_subset_connectedClass olsonHarrisComposition hH)
  · left
    refine ⟨hr, fun H hH => ?_⟩
    by_contra hnot
    have hex := hE ⟨G, H, hGc, hH, hnot⟩
    obtain ⟨F, hF, hFr⟩ := hex
    exact hr (by
      have := hT ⟨F, hF, hFr⟩ G hGc
      exact this)

end SkewRibbonPeriod
