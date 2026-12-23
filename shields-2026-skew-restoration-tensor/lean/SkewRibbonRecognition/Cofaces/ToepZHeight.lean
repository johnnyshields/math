-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepZHeight.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepZHeight.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepZHeight.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedBaselineZ
import SkewRibbonRecognition.Cofaces.ToepHeadBound

/-!
# The height of the two-copy diagram below its last window

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: for a legal case-(d)
mark the beta lists of `Z = Row₂ ∘_μ J` have height one at `2r - 1`.  The rows below `2r` are two
copies of `B₊ ∪ B₋`, the columns below `2r` are two copies of `C₊ ∪ C₋` with `t`, `s` and `r + s`,
and the mark rows exceed the mark columns by one.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section Z

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem height_twoCopy_d_pred :
    SkewRibbonPeriod.height (betaX (twoCopy ω)) (betaY (twoCopy ω)) (2 * ω.period - 1) = 1 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hBp : ∀ k ∈ ordBp ω, 1 ≤ k ∧ k ≤ ω.width := fun k hk => by
    simp only [ordBp, Finset.mem_filter, Finset.mem_Icc] at hk; exact hk.1
  have hBm : ∀ k ∈ ordBm ω, (ω.width : ℤ) < k ∧ k < ω.period := fun k hk => by
    simp only [ordBm, Finset.mem_filter, Finset.mem_Ioo] at hk; exact hk.1
  have hCp : ∀ k ∈ mixCp ω s t, 0 ≤ k ∧ k ≤ ω.width ∧ k ≠ s ∧ k ≠ t := fun k hk => by
    rw [mem_mixCp] at hk; exact ⟨hk.1.1, hk.1.2, hk.2.2.1, hk.2.2.2⟩
  have hCm : ∀ k ∈ ordCm ω, (ω.width : ℤ) < k ∧ k < ω.period := fun k hk => by
    simp only [ordCm, Finset.mem_filter, Finset.mem_Ioo] at hk; exact hk.1
  have hcB := card_ordBp_eq_mixCp hl hc hph
  have hcm := card_ordBm_eq_ordCm hl hc hph
  have hBd : Disjoint (ordBp ω) (ordBm ω) := Finset.disjoint_left.2 fun k h1 h2 => by
    have := hBp k h1; have := hBm k h2; omega
  have hCd : Disjoint (mixCp ω s t) (ordCm ω) := Finset.disjoint_left.2 fun k h1 h2 => by
    have := hCp k h1; have := hCm k h2; omega
  have hBc : (ordBp ω ∪ ordBm ω).card = (ordBp ω).card + (ordBm ω).card :=
    Finset.card_union_of_disjoint hBd
  have hCc : (mixCp ω s t ∪ ordCm ω).card = (mixCp ω s t).card + (ordCm ω).card :=
    Finset.card_union_of_disjoint hCd
  have hBr : ∀ k ∈ ordBp ω ∪ ordBm ω, 1 ≤ k ∧ k < ω.period := fun k hk => by
    rcases Finset.mem_union.1 hk with h | h
    · have := hBp k h; omega
    · have := hBm k h; omega
  have hCr : ∀ k ∈ mixCp ω s t ∪ ordCm ω, 0 ≤ k ∧ k < ω.period := fun k hk => by
    rcases Finset.mem_union.1 hk with h | h
    · have := hCp k h; omega
    · have := hCm k h; omega
  have hXs : (betaX (twoCopy ω)).filter (· ≤ 2 * ω.period - 1) =
      (ordBp ω ∪ ordBm ω) ∪ (ordBp ω ∪ ordBm ω).image (ω.period + ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union, mem_image_add]
    rw [mem_betaX_twoCopy_d hl hc hph]
    constructor
    · rintro ⟨h | h | h | h | h, hk⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · have := hBp _ h; omega
    · rintro ((h | h) | h | h)
      · exact ⟨Or.inl h, by have := hBp _ h; omega⟩
      · exact ⟨Or.inr (Or.inl h), by have := hBm _ h; omega⟩
      · exact ⟨Or.inr (Or.inr (Or.inl h)), by have := hBp _ h; omega⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl h))), by have := hBm _ h; omega⟩
  have hXd : Disjoint (ordBp ω ∪ ordBm ω) ((ordBp ω ∪ ordBm ω).image (ω.period + ·)) :=
    Finset.disjoint_left.2 fun k h1 h2 => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h2
      have := hBr _ h1; have := hBr _ hb; omega
  have hXcard : (((betaX (twoCopy ω)).filter (· ≤ 2 * ω.period - 1)).card : ℤ) =
      2 * ((ordBp ω).card + (ordBm ω).card) := by
    rw [hXs, Finset.card_union_of_disjoint hXd,
      Finset.card_image_of_injective _ (add_right_injective _), hBc]
    push_cast; ring
  have hYs : (betaY (twoCopy ω)).filter (· ≤ 2 * ω.period - 1) =
      insert t (insert s (mixCp ω s t ∪ ordCm ω)) ∪
        (insert s (mixCp ω s t ∪ ordCm ω)).image (ω.period + ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, mem_image_add]
    rw [mem_betaY_twoCopy_d hl hc hph]
    constructor
    · rintro ⟨(h | h | h | h | h) | h | h | h, hk⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · have := hCp _ h; omega
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (by omega))
    · rintro ((h | h | h | h) | h | h | h)
      · exact ⟨Or.inr (Or.inl h), by omega⟩
      · exact ⟨Or.inr (Or.inr (Or.inl h)), by omega⟩
      · exact ⟨Or.inl (Or.inl h), by have := hCp _ h; omega⟩
      · exact ⟨Or.inl (Or.inr (Or.inl h)), by have := hCm _ h; omega⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (by omega))), by omega⟩
      · exact ⟨Or.inl (Or.inr (Or.inr (Or.inl h))), by have := hCp _ h; omega⟩
      · exact ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h)))), by have := hCm _ h; omega⟩
  have hYd : Disjoint (insert t (insert s (mixCp ω s t ∪ ordCm ω)))
      ((insert s (mixCp ω s t ∪ ordCm ω)).image (ω.period + ·)) :=
    Finset.disjoint_left.2 fun k h1 h2 => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h2
      simp only [Finset.mem_insert, Finset.mem_union] at h1 hb
      have h3 : ω.period + b < ω.period := by
        rcases h1 with h | h | h | h
        · omega
        · omega
        · have := hCp _ h; omega
        · have := hCm _ h; omega
      have h4 : 0 ≤ b := by
        rcases hb with h | h | h
        · omega
        · have := hCp _ h; omega
        · have := hCm _ h; omega
      omega
  have hYcard : (((betaY (twoCopy ω)).filter (· ≤ 2 * ω.period - 1)).card : ℤ) =
      2 * ((mixCp ω s t).card + (ordCm ω).card) + 3 := by
    have hts' : t ∉ insert s (mixCp ω s t ∪ ordCm ω) := by
      simp only [Finset.mem_insert, Finset.mem_union, not_or]
      refine ⟨by omega, fun h => (hCp _ h).2.2.2 rfl, fun h => ?_⟩
      have := hCm _ h; omega
    have hsC : s ∉ mixCp ω s t ∪ ordCm ω := by
      simp only [Finset.mem_union, not_or]
      refine ⟨fun h => (hCp _ h).2.2.1 rfl, fun h => ?_⟩
      have := hCm _ h; omega
    rw [hYs, Finset.card_union_of_disjoint hYd, Finset.card_image_of_injective _ (add_right_injective _),
      Finset.card_insert_of_notMem hts', Finset.card_insert_of_notMem hsC, hCc]
    push_cast; ring
  unfold SkewRibbonPeriod.height
  rw [hXcard, hYcard]
  push_cast [hcB, hcm]
  ring

end Z

end SkewRibbonRecognition
