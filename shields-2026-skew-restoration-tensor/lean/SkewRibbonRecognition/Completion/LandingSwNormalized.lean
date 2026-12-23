-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LandingSwNormalized.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LandingSwNormalized.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LandingSwNormalized.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LandingNormalize
import SkewGluing.MarkTransfer

/-!
# The southwest corner of a composite with a normalized outer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing`: "the first and last `r`
source windows ... come from the same literal `J`".

* `sw_compose_origin`: for a legal mark with nonempty inner and a connected outer `D`,
  `sw (ω.compose D) = sw ω.E + ω.origin D (sw D)`, in all four attachment cases.
* `origin_sw_zero`: the origin at a southwest corner `(0, 0)` is zero.
* `LandingData.sw_normalizeV`: `sw L.normalizeV.E = sw L.normalizeV.U`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem sw_compose_origin {ω : MarkedInner} {D : Diagram} (h : ω.IsLegal)
    (hE : IsConnectedSkew ω.E) (hD : IsConnectedSkew D) :
    sw (ω.compose D) = sw ω.E + ω.origin D (sw D) := by
  have hq := h.period_pos
  have hDne := hD.2.1
  have hF := h.isConnectedSkew_compose hD
  have hFne := hF.2.1
  have hmin := h.minContent_compose hD
  have hmem := sw_mem hFne
  have hc : content (sw (ω.compose D)) = minContent ω.E + minContent D * ω.period := by
    rw [content_sw hFne, hmin]
  have hwin := h.compose_first_window hD
  have hmem' : sw (ω.compose D) ∈ (ω.compose D).filter
      (fun x => content x ≤ minContent ω.E + minContent D * ω.period + ω.period - 1) := by
    rw [Finset.mem_filter]
    exact ⟨hmem, by omega⟩
  rw [hwin, mem_translate, Finset.mem_filter] at hmem'
  have hco : content (ω.origin D (sw D)) = minContent D * ω.period := by
    rw [MarkedInner.content_origin, content_sw hDne]
  have hc2 : content (sw (ω.compose D) - ω.origin D (sw D)) = minContent ω.E := by
    rw [SkewGluing.MarkedInner.content_sub, hc, hco]; ring
  have := SkewGluing.MarkedInner.eq_sw_of_content hE hmem'.1 hc2
  rw [← this]
  abel

theorem origin_sw_zero {ω : MarkedInner} {D : Diagram} (hD : IsConnectedSkew D)
    (h0 : sw D = (0, 0)) : ω.origin D (sw D) = 0 := by
  have hDne := hD.2.1
  have hc : minContent D = 0 := by rw [← content_sw hDne, h0]; simp [content]
  by_cases hmix : ω.case.IsMixed
  · rw [(MarkedInner.origin_ends_mixed hmix hD).1, hc]; simp
  · have ha : ω.case = .a ∨ ω.case = .b := by
      cases hca : ω.case <;> simp_all [AttachCase.IsMixed]
    rw [h0]
    rcases ha with ha | ha <;> simp [MarkedInner.origin, ha, content]

theorem sw_normalize_zero {D : Diagram} (hD : IsConnectedSkew D) :
    sw (SkewGluing.normalize D) = (0, 0) := by
  unfold SkewGluing.normalize
  rw [sw_translate hD.2.1]
  ext <;> simp

/-- **The sources of the normalized landing have the same southwest corner.** -/
theorem Comparison.LandingData.sw_normalizeV (L : LandingData) :
    sw L.normalizeV.E = sw L.normalizeV.U := by
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  have h1 := sw_compose_origin L.legal hE (SkewGluing.isConnectedSkew_normalize L.connV)
  have h2 := sw_compose_origin L.legal hE (SkewGluing.isConnectedSkew_normalize L.connV')
  have o1 := origin_sw_zero (ω := L.μ) (SkewGluing.isConnectedSkew_normalize L.connV)
    (sw_normalize_zero L.connV)
  have o2 := origin_sw_zero (ω := L.μ) (SkewGluing.isConnectedSkew_normalize L.connV')
    (sw_normalize_zero L.connV')
  change sw (L.μ.compose (SkewGluing.normalize L.V)) = sw (L.μ.compose (SkewGluing.normalize L.V'))
  rw [h1, h2, o1, o2]

end SkewRibbonRecognition
