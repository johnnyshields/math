-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CopiesOverlap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CopiesOverlap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CopiesOverlap.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.EndpointWords

/-!
# Overlaps of translates of the finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`), the endpoint area law.

For a legal nonempty mark with phases `s = w₀`, `t = 0`, every cell of `E` on a diagonal at least `q`
above the least content lies in the upper copy, so a translate of `E` by a shift of content at least
`q` meets `E` in at most `|W|` cells.  Also `|E| ≥ 2|W| + 1`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner}

theorem cells_high_in_upper (h : ω.IsLegalNonempty) (hph : ω.IsPhases ω.widthZ 0) {x : ℤ × ℤ}
    (hx : x ∈ ω.E) (hc : minContent ω.E + ω.period ≤ content x) : x ∈ ω.upper := by
  obtain ⟨a, r, rfl⟩ := ω.exists_cell x
  rw [content_cell] at hc
  rw [h.mem_E] at hx
  have hq := h.width_lt_period
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + ω.period := ⟨a - ω.period, by ring⟩
  have d := dLo_dHi_zero h hph (a := a') (by omega) (by omega)
  unfold MarkedInner.dLo MarkedInner.dHi at d
  rw [h.mem_upper, h.mem_W]
  omega

theorem card_inter_le (h : ω.IsLegalNonempty) (hph : ω.IsPhases ω.widthZ 0) {u : ℤ × ℤ}
    (hu : ω.period ≤ content u) : (ω.E ∩ translate u ω.E).card ≤ ω.W.card := by
  have hsub : ω.E ∩ translate u ω.E ⊆ ω.upper := by
    intro x hx
    rw [Finset.mem_inter] at hx
    have h2 := mem_translate.mp hx.2
    have hmin : minContent ω.E ≤ content (x - u) := minContent_le (content_mem_contents h2)
    rw [content_sub] at hmin
    exact cells_high_in_upper h hph hx.1 (by omega)
  calc _ ≤ ω.upper.card := Finset.card_le_card hsub
    _ = ω.W.card := by
      unfold MarkedInner.upper SkewGluing.translate
      exact Finset.card_image_of_injective _ (add_left_injective _)

theorem two_mul_card_add_one_le (h : ω.IsLegalNonempty) : 2 * ω.W.card + 1 ≤ ω.E.card := by
  have hn := h.nonemptyMark
  have hWE : ω.W ⊆ ω.E := hn.2.2.1
  have hUE : ω.upper ⊆ ω.E := hn.2.2.2.1
  have hq := h.width_lt_period
  have hspW : (span ω.W : ℤ) = ω.widthZ := rfl
  have hWc := h.nonemptyMark.2.1
  have hmax : maxContent ω.W = minContent ω.E + ω.widthZ - 1 := by
    have := span_eq_of_isConnectedSkew hWc
    rw [h.minContent_W] at this
    omega
  have hdisj : Disjoint ω.W ω.upper := by
    rw [Finset.disjoint_left]
    intro x hxW hxU
    have h1 : content x ≤ maxContent ω.W := le_maxContent (content_mem_contents hxW)
    have h2 := mem_translate.mp hxU
    have h3 : minContent ω.W ≤ content (x - ω.v) := minContent_le (content_mem_contents h2)
    rw [content_sub, h.minContent_W] at h3
    have : content ω.v = ω.period := rfl
    omega
  have hcardU : ω.upper.card = ω.W.card := by
    unfold MarkedInner.upper SkewGluing.translate
    exact Finset.card_image_of_injective _ (add_left_injective _)
  have hmid : (ω.middle).Nonempty := by
    refine ⟨ω.cell ω.widthZ (ω.lo ω.widthZ), ?_⟩
    have hl := h.lo_le_hi (a := ω.widthZ) (by have := h.width_pos; omega) (by omega)
    exact (h.mem_middle_private (le_refl _) hq).mpr ⟨le_refl _, hl⟩
  have hsub : ω.W ∪ ω.upper ⊆ ω.E := Finset.union_subset hWE hUE
  have := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcardU] at this
  have hm : 0 < (ω.E \ (ω.W ∪ ω.upper)).card := Finset.card_pos.mpr hmid
  omega

/-- Two translates of `E` by shifts of content at least `q` apart cover at least `2|E| - |W|`
cells. -/
theorem two_mul_card_le_union (h : ω.IsLegalNonempty) (hph : ω.IsPhases ω.widthZ 0)
    {u : ℤ × ℤ} (hu : ω.period ≤ content u) :
    2 * ω.E.card ≤ (ω.E ∪ translate u ω.E).card + ω.W.card := by
  have h1 := Finset.card_union_add_card_inter ω.E (translate u ω.E)
  have h2 : (translate u ω.E).card = ω.E.card := by
    unfold SkewGluing.translate
    exact Finset.card_image_of_injective _ (add_left_injective _)
  have h3 := card_inter_le h hph hu
  omega

/-- **The area of the source.**  If `V` has span at least two, `E = V ∘ J` contains two translates
of `J` by shifts of content at least `q` apart, so `2|J| ≤ |E| + |W|`. -/
theorem two_mul_card_le_compose (h : ω.IsLegalNonempty) (hph : ω.IsPhases ω.widthZ 0)
    (hcase : ω.case = .a) {V : Diagram} (hV : IsConnectedSkew V) (hsp : 2 ≤ (span V : ℤ)) :
    2 * ω.E.card ≤ (ω.compose V).card + ω.W.card := by
  have hVne := hV.2.1
  have hq := h.width_lt_period
  have hspV := span_eq_of_isConnectedSkew hV
  have hc0 : content (sw V) = minContent V := content_sw hVne
  have hc1 : content (ne V) = maxContent V := content_ne hVne
  have hlt : minContent V + 1 ≤ maxContent V := by omega
  set o0 := ω.origin V (sw V) with ho0
  set o1 := ω.origin V (ne V) with ho1
  have hu : ω.period ≤ content (o1 - o0) := by
    have e0 : o0 = content (sw V) • ω.v + (sw V).1 • eCell := by
      rw [ho0]; unfold MarkedInner.origin; rw [hcase]
    have e1 : o1 = content (ne V) • ω.v + (ne V).1 • eCell := by
      rw [ho1]; unfold MarkedInner.origin; rw [hcase]
    have hce : ∀ m : ℤ, content (m • eCell) = 0 := fun m => by simp [content, eCell]
    have hcv : content ω.v = ω.period := rfl
    have k0 : content o0 = minContent V * ω.period := by
      rw [e0, content_add, content_smul, hce, hc0, hcv]; ring
    have k1 : content o1 = maxContent V * ω.period := by
      rw [e1, content_add, content_smul, hce, hc1, hcv]; ring
    rw [content_sub, k0, k1]
    have hqp : 0 < ω.period := h.1.period_pos
    have hd : 1 ≤ maxContent V - minContent V := by omega
    nlinarith [mul_le_mul_of_nonneg_right hd hqp.le]
  have h2 := two_mul_card_le_union h hph hu
  have hsub : translate o0 (ω.E ∪ translate (o1 - o0) ω.E) ⊆ ω.compose V := by
    intro x hx
    rw [mem_compose hVne]
    have hx' := SkewGluing.mem_translate.mp hx
    rcases Finset.mem_union.mp hx' with h1 | h1
    · exact Or.inl ⟨sw V, sw_mem hVne, SkewGluing.mem_translate.mpr h1⟩
    · refine Or.inl ⟨ne V, ne_mem hVne, SkewGluing.mem_translate.mpr ?_⟩
      have := SkewGluing.mem_translate.mp h1
      have e : x - o1 = x - o0 - (o1 - o0) := by abel
      rw [e]; exact this
  have hcard : (translate o0 (ω.E ∪ translate (o1 - o0) ω.E)).card =
      (ω.E ∪ translate (o1 - o0) ω.E).card := by
    unfold SkewGluing.translate
    exact Finset.card_image_of_injective _ (add_left_injective _)
  have := Finset.card_le_card hsub
  omega

end SkewRibbonRecognition.Endpoints
