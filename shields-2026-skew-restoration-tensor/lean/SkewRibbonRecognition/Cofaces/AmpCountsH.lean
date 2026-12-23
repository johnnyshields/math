-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpCountsH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpCountsH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpCountsH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpCounts
import SkewRibbonRecognition.Cofaces.OrdWordsH

/-!
# The window of the extended system, at phases of either kind

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: `amp_window_counts`
for phases of either kind.  At the empty mark `v = 0`, `t = 0`, both windows are empty.

* `ampBp_empty`, `ampCp_empty`, `amp_window_countsH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {μ : MarkedInner}

theorem ampBp_eq_empty_of_width (hl : μ.IsLegal) (hv : μ.width = 0) : ampBp μ = ∅ := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
  have := ((mem_betaX_iff_Xw hJ x).mp h1).1
  rw [hv] at h2
  simp at h2
  omega

theorem ampCp_eq_empty_of_width (hl : μ.IsLegal) (hv : μ.width = 0) : ampCp μ 0 = ∅ := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨hne, h1⟩ := Finset.mem_erase.mp hx
  obtain ⟨h2, h3⟩ := Finset.mem_filter.mp h1
  have := ((mem_betaY_iff_Yw hJ x).mp h2).1
  rw [hv] at h3
  simp at h3
  omega

theorem amp_window_countsH (hl : μ.IsLegal) (hca : μ.case = .a) {s t : ℤ}
    (hph : μ.HasPhases s t) :
    (ampCp μ t).card = (ampBp μ).card ∧ ∀ θ, cnt (ampCp μ t) θ ≤ cnt (ampBp μ) θ := by
  rcases hph with ⟨hW, hs0, ht0⟩ | ⟨hW, hphi⟩
  · have hv : μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW
    subst ht0
    rw [ampBp_eq_empty_of_width hl hv, ampCp_eq_empty_of_width hl hv]
    exact ⟨rfl, fun θ => by simp [cnt]⟩
  · exact amp_window_counts hl hW hca hphi

end SkewRibbonRecognition
