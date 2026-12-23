-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedTwoCopyCounts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedTwoCopyCounts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedTwoCopyCounts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedTwoCopyFlags

/-!
# The block sizes of the two-copy matrix of a case-(d) mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: the rows and columns
of the Jacobi–Trudi matrix of `Z = Row₂ ∘_μ J` are listed by the flags `X_Z`, `Y_Z`.  The mark
rows `X_W = X_J ∩ [1, v]` outnumber the mark columns `C₊ = (Y_J ∩ [0, v]) \ {s, t}` by one
(`card_ordBp_eq_mixCp`), and the private rows and columns are equinumerous
(`card_ordBm_eq_ordCm`).  So the rows number `3|X_W| + 2|B₋|` and the columns
`3|C₊| + 2|C₋| + 3`, the same.

* `card_ordBp_eq_mixCp`, `card_ordBm_eq_ordCm`, `card_twoCopy_rows_eq_cols_d`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

section Counts

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

/-- The mark rows outnumber the mark columns by one. -/
theorem card_ordBp_eq_mixCp : (ordBp ω).card = (mixCp ω s t).card + 1 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hY1, hY2, -, -⟩ := mixed_slots hl hc hph
  have hE := hl.1.1
  have hsum := sum_word_card hE (a := 0) (b := (ω.width : ℤ)) le_rfl (by omega)
  have hh : ∑ i ∈ Finset.Icc (0 : ℤ) ω.width, (Yw ω.E i - Xw ω.E i) = 1 := by
    have := (mixed_heights hl).1
    exact this
  rw [hsum] at hh
  have hX : (Finset.Icc (0 : ℤ) ω.width).filter (fun i => Xw ω.E i = 1) = ordBp ω := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, ordBp]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      refine ⟨⟨?_, h1⟩, h2⟩
      rcases h0.lt_or_eq with h | h
      · omega
      · subst h; rw [Xw_zero] at h2; omega
    · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨⟨by omega, h1⟩, h2⟩
  set Y0 := (Finset.Icc (0 : ℤ) ω.width).filter (fun i => Yw ω.E i = 1) with hY0
  have hsY : s ∈ Y0 := by rw [hY0, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, hsv⟩, hY1⟩
  have htY : t ∈ Y0 := by rw [hY0, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨ht0, by omega⟩, hY2⟩
  have hC : mixCp ω s t = (Y0.erase s).erase t := by
    ext x
    simp only [mem_mixCp, Finset.mem_erase, hY0, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2, h3, h4⟩; exact ⟨h4, h3, ⟨h0, h1⟩, h2⟩
    · rintro ⟨h4, h3, ⟨h0, h1⟩, h2⟩; exact ⟨⟨h0, h1⟩, h2, h3, h4⟩
  have hcard : (mixCp ω s t).card + 2 = Y0.card := by
    rw [hC, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by omega, htY⟩),
      Finset.card_erase_of_mem hsY]
    have : 0 < Y0.card := Finset.card_pos.mpr ⟨s, hsY⟩
    have h2 : 1 < Y0.card := by
      by_contra hn
      have h1 : Y0.card = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have := Finset.mem_singleton.mp (ha ▸ hsY)
      have := Finset.mem_singleton.mp (ha ▸ htY)
      omega
    omega
  rw [hX] at hh
  omega

/-- The private rows and columns are equinumerous. -/
theorem card_ordBm_eq_ordCm : (ordBm ω).card = (ordCm ω).card := by
  have := legal_mid_card hl (μ := ω)
  unfold ordBm ordCm
  exact_mod_cast this.symm

/-- **The two-copy matrix of a case-(d) mark is square**: `3|X_W| + 2|B₋| = 3|C₊| + 2|C₋| + 3`. -/
theorem card_twoCopy_rows_eq_cols_d :
    3 * (ordBp ω).card + 2 * (ordBm ω).card = 3 * (mixCp ω s t).card + 2 * (ordCm ω).card + 3 := by
  have h1 := card_ordBp_eq_mixCp hl hc hph
  have h2 := card_ordBm_eq_ordCm hl hc hph
  omega

end Counts

end SkewRibbonRecognition.Comparison
