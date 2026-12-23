-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBLists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBLists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBLists.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBSources

/-!
# The native lists of a case-(b) ordinary finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart` and `ph:gradient` (the
opposite field "uses `s* = v - t`"): in case `(b)` the closed words satisfy `Y_J(s) = 1` and
`X_J(t) = 0` (`ordinaryB_slots`), so the native column list of the square system removes the phase
`s`, not `t`: `C = (Y_J ∩ [0, r)) \ {s}`.  Source: `landing_native_counts` of
`Comparison/LandingFirstRespLists.lean`, whose proof reads only `ordinary_counts`, `tail_count`
and `mixed_heights`, none of which depends on the case.

* `nativeColsB`: the case-(b) native columns.
* `caseB_s_mem_betaY`: `s ∈ Y_J`.
* `caseB_native_counts`: `|C| = |X_J ∩ (0, r)|` and the same number of entries beyond the width.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

/-- The native columns `C = (Y_J ∩ [0, r)) \ {s}` of a case-(b) finer. -/
noncomputable def nativeColsB (μ : MarkedInner) (s : ℤ) : Finset ℤ :=
  ((betaY μ.E).filter (· < μ.period)).erase s

section ListsB

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .b) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)
include hl hc hph hW

theorem caseB_s_mem_betaY : s ∈ betaY μ.E := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinaryB_phases hl hc hph hW
  obtain ⟨hY, -, -, -⟩ := ordinaryB_slots hl hc hph hW
  rw [mem_betaY_iff_Yw hJ]
  exact ⟨by omega, by omega, hY⟩

theorem caseB_native_counts :
    (nativeColsB μ s).card = (nativeRows μ).card ∧
      ((nativeColsB μ s).filter (fun y => (μ.width : ℤ) + 1 ≤ y)).card
        = ((nativeRows μ).filter (fun y => (μ.width : ℤ) + 1 ≤ y)).card := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hv1, hq, -⟩ := mixed_heights hl
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinaryB_phases hl hc hph hW
  have hcnt := ordinary_counts hJ hr1 (by omega) hq (caseB_s_mem_betaY hl hc hph hW) (by omega)
  refine ⟨hcnt.1, ?_⟩
  have htail := tail_count hJ (r := μ.period) (θ := (μ.width : ℤ) + 1) (by omega) (by omega)
    (by omega)
  rw [show (μ.width : ℤ) + 1 - 1 = μ.width by ring, hv1, hq, sub_self] at htail
  have hX : ((nativeRows μ).filter (fun y => (μ.width : ℤ) + 1 ≤ y)).card
      = ((((betaX μ.E).filter (· < μ.period)).filter (fun x => (μ.width : ℤ) + 1 ≤ x))).card :=
    rfl
  have hY : ((nativeColsB μ s).filter (fun y => (μ.width : ℤ) + 1 ≤ y))
      = (((betaY μ.E).filter (· < μ.period)).filter (fun x => (μ.width : ℤ) + 1 ≤ x)) := by
    ext y
    simp only [nativeColsB, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨-, h⟩, h2⟩; exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩; exact ⟨⟨by omega, h⟩, h2⟩
  rw [hY, hX]
  omega

end ListsB

end SkewRibbonRecognition.Comparison
