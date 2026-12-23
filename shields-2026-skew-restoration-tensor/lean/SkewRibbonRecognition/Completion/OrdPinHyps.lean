-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinHyps.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinHyps.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinHyps.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinAlphabet
import SkewRibbonRecognition.Cofaces.TwoCopyOrdinary

/-!
# Hypotheses of the antitranspose evaluation, from the phases

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: for an ordinary finer with
phases `(s, t)`, the clock `s` is a missing row below the width, and neither `L` nor `L.anti` is
mixed.

* `clock_mem_lowP`, `not_mixed_of_case_a`, `not_mixed_anti_of_case_a`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {L : LandingData}

theorem not_mixed_of_case_a (hca : L.μ.case = .a) : ¬ L.μ.case.IsMixed := by
  simp [hca, AttachCase.IsMixed]

theorem not_mixed_anti_of_case_a (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) :
    ¬ (L.anti hW).μ.case.IsMixed := by
  change ¬ L.μ.anti.case.IsMixed
  simp [MarkedInner.anti, hca, AttachCase.anti, AttachCase.IsMixed]

theorem clock_mem_lowP (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) : s ∈ lowPPositions L := by
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, hXs, -⟩ := ordWords hl hW hca hph
  unfold lowPPositions
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, fun h => ?_⟩
  rw [mem_betaX_iff_Xw hJ] at h
  omega

end SkewRibbonRecognition.Comparison
