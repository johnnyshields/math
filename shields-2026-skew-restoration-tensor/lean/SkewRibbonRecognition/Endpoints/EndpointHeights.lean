-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/EndpointHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/EndpointHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/EndpointHeights.lean (dependency closure of the cell admission)
import SkewGluing.MainTheorems
import SkewRibbonRecognition.Comparison.Sources
import SkewRibbonRecognition.Endpoints.PinchesAssembly

/-!
# The endpoint incidence formulas

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:pinches`).

On a marked diagonal `a < w` of a legal nonempty mark with middle phases `s`, `t`, the diagonal of
the inner diagram `E` exceeds that of the lower copy `W` by one cell exactly when `s ≤ a`, and on
the diagonal `a + q` it exceeds the upper copy by one cell exactly when `a < t`.  The first and
last `q` diagonals of a composite are those of `E`, so on the landing data these give the two
endpoint incidence formulas `h_E(w) = h_W(w) + [s ≤ w]` and `h_E(Q - 1) = h_W(δ - 1) + [t ≥ δ]`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewGluing.MarkedInner SkewRibbonRecognition.Comparison

variable {ω : MarkedInner}

/-- On a lower marked diagonal the height of `E` is the height of `W` plus the indicator of the
lower middle tail, and the tail starts at the phase `s`. -/
theorem height_E_lower (h : ω.IsLegalNonempty) {s t : ℤ} (hph : ω.IsPhases s t)
    {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ ω.widthZ - 1) :
    height ω.E (minContent ω.E + a) =
      height ω.W (minContent ω.E + a) + (if s ≤ a then 1 else 0) := by
  have hthin := h.thin_lower a h0 h1
  have hint := h.interval_lower h0 h1
  have htail := hph.2.2.2.2.1 a h0 h1
  unfold TailLower at htail
  unfold height
  rw [h.diagHi_W h0 h1, h.diagLo_W h0 h1]
  unfold dLo dHi at *
  unfold lo hi at *
  split_ifs with hs
  · have := htail.mpr hs
    omega
  · have : ¬ (0 < ω.lo (a + ω.period) - ω.rowShift - ω.lo a ∨
        ω.hi (a + ω.period) - ω.rowShift - ω.hi a < 0) := fun hh => hs (htail.mp hh)
    unfold lo hi at this
    omega

/-- On an upper marked diagonal the height of `E` is the height of the upper copy plus the
indicator of the upper middle tail, and the tail is the residues below `t`. -/
theorem height_E_upper (h : ω.IsLegalNonempty) {s t : ℤ} (hph : ω.IsPhases s t)
    {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ ω.widthZ - 1) :
    height ω.E (minContent ω.E + (a + ω.period)) =
      height ω.upper (minContent ω.E + (a + ω.period)) + (if a < t then 1 else 0) := by
  have hthin := h.thin_upper h0 h1
  have hint := h.interval_upper h0 h1
  have htail := hph.2.2.2.2.2 a h0 h1
  unfold TailUpper at htail
  unfold height
  rw [h.diagHi_upper h0 h1, h.diagLo_upper h0 h1]
  unfold dLo dHi at *
  unfold lo hi at *
  split_ifs with hs
  · have := htail.mpr hs
    omega
  · have : ¬ (ω.lo (a + ω.period) - ω.rowShift - ω.lo a < 0 ∨
        0 < ω.hi (a + ω.period) - ω.rowShift - ω.hi a) := fun hh => hs (htail.mp hh)
    unfold lo hi at this
    omega

/-- The upper copy is a translate of the lower copy by `v`, of content `q`. -/
theorem height_upper (h : ω.IsLegalNonempty) {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ ω.widthZ - 1) :
    height ω.upper (minContent ω.E + (a + ω.period)) = height ω.W (minContent ω.E + a) := by
  obtain ⟨r, hr⟩ := h.exists_W h0 h1
  have hmem : minContent ω.E + a ∈ contents ω.W := by
    have := content_mem_contents hr
    rwa [content_cell] at this
  have e : minContent ω.E + (a + ω.period) = (minContent ω.E + a) + content ω.v := by
    unfold period; ring
  unfold upper height
  rw [e, diagHi_translate _ _ hmem, diagLo_translate _ _ hmem]
  omega

/-- The height of the normalization at a relative content is the height at that content. -/
theorem heightAt_eq {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ} (h0 : 0 ≤ k)
    (h1 : k < (span D : ℤ)) : heightAt D k = height D (minContent D + k) := by
  have hmem : minContent D + k ∈ contents D := by
    have := span_eq_of_isConnectedSkew hD
    have := minContent_le (maxContent_mem hD.2.1)
    exact ((isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff).mpr (by omega)
  have hc : content (-(sw D)) = -minContent D := by
    rw [← content_sw hD.2.1]; simp [content]; ring
  have h1' := diagHi_translate (-(sw D)) _ hmem
  have h2' := diagLo_translate (-(sw D)) _ hmem
  rw [hc, show minContent D + k + -minContent D = k by ring] at h1' h2'
  unfold heightAt height SkewGluing.normalize
  omega

end SkewRibbonRecognition.Endpoints
