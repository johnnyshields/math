-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/RowMark.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/RowMark.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/RowMark.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.TwoCopyWords

/-!
# Horizontal row marks

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Whole currents and the first
complete grade" (`app:physical`, `ph:rectangular-splice`), the hypothesis "legal horizontal row
mark `Row_w`": at positive width both marked copies lie in one actual end row.

* `IsRowMark`: every cell of the lower copy `W₋` lies in one row (vacuous for the empty mark).
* `endRows_of_rowMark`: a legal case (a) row mark has single-row end windows, `EndRows`.  The
  low row flags and high column flags are excluded by the monotonicity of the diagonal ends; a
  low column flag would make the first cell of the middle a vertical attachment, and a high row
  flag would make its last cell one, contrary to case (a).
* `twoCopyFlags_of_rowMark`, `cellSchur_twoCopy_of_rowMark`: `ph:rectangular-splice` with the
  paper's own hypothesis.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

/-- A horizontal row mark: the lower marked copy lies in one row.  The upper copy, a translate,
then lies in one row as well. -/
def IsRowMark (ω : MarkedInner) : Prop :=
  ∀ x ∈ ω.W, ∀ y ∈ ω.W, x.1 = y.1

theorem isRowMark_of_isEmptyMark {ω : MarkedInner} (h : ω.IsEmptyMark) : IsRowMark ω := by
  intro x hx
  rw [h.1] at hx
  simp at hx

section Cells

variable {ω : MarkedInner} (hl : ω.IsLegal) (hne : ω.IsNonemptyMark) (hrow : IsRowMark ω)
include hl hne hrow

/-- The lower copy of a row mark is the full row segment on the contents `[c₀, c₀ + w - 1]`. -/
theorem rowMark_lower_cell {c : ℤ} (h1 : minContent ω.E ≤ c)
    (h2 : c < minContent ω.E + ω.width) : ((sw ω.E).1, (sw ω.E).1 + c) ∈ ω.W := by
  obtain ⟨hWne, hW, hWE, -, hsw, -, -⟩ := hne
  have hE := hl.1.1
  have hD := isConnectedSkew_iff_diagonal.mp hW
  have hsub : contents ω.W ⊆ contents ω.E := Finset.image_subset_image hWE
  have hmin : minContent ω.W = minContent ω.E := by
    apply le_antisymm
    · have := content_mem_contents hsw
      rw [content_sw hE.2.1] at this
      exact minContent_le this
    · exact minContent_le (hsub (minContent_mem hWne))
  have hspan := span_eq_of_isConnectedSkew hW
  have hc : c ∈ contents ω.W := by
    refine hD.mem_contents_iff.mpr ⟨by omega, ?_⟩
    unfold MarkedInner.width at h2
    omega
  obtain ⟨i, hi⟩ := mem_contents_iff.mp hc
  have hrw : i = (sw ω.E).1 := hrow _ hi _ hsw
  rwa [hrw] at hi

/-- The upper copy of a row mark is the full row segment on `[c₀ + Q, c₀ + Q + w - 1]`. -/
theorem rowMark_upper_cell {c : ℤ} (h1 : minContent ω.E + ω.period ≤ c)
    (h2 : c < minContent ω.E + ω.period + ω.width) :
    ((sw ω.E).1 + ω.v.1, (sw ω.E).1 + ω.v.1 + c) ∈ ω.upper := by
  unfold MarkedInner.upper
  rw [mem_translate]
  have e : ((sw ω.E).1 + ω.v.1, (sw ω.E).1 + ω.v.1 + c) - ω.v =
      ((sw ω.E).1, (sw ω.E).1 + (c - ω.period)) := by
    ext <;> simp [MarkedInner.period, content]; ring
  rw [e]
  exact rowMark_lower_cell hl hne hrow (by omega) (by omega)

omit hl in
theorem rowMark_lower_row {x : ℤ × ℤ} (hx : x ∈ ω.W) : x.1 = (sw ω.E).1 :=
  hrow _ hx _ hne.2.2.2.2.1

omit hl in
theorem rowMark_upper_row {x : ℤ × ℤ} (hx : x ∈ ω.upper) : x.1 = (sw ω.E).1 + ω.v.1 := by
  unfold MarkedInner.upper at hx
  rw [mem_translate] at hx
  have := rowMark_lower_row hne hrow hx
  simp only [Prod.fst_sub] at this
  omega

end Cells

/-- **A legal horizontal row mark has single-row end windows.** -/
theorem endRows_of_rowMark {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .a)
    (hrow : IsRowMark ω) : EndRows ω := by
  rcases hl.1.2 with hemp | hne
  · have hw : ω.width = 0 := by unfold MarkedInner.width; rw [hemp.1]; rfl
    intro k hk
    rw [hw] at hk
    omega
  have hE := hl.1.1
  have hEne : ω.E.Nonempty := hE.2.1
  have hDE := isConnectedSkew_iff_diagonal.mp hE
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hspE := span_eq_of_isConnectedSkew hE
  have hbd := (hne.content_bounds hE).1
  set m := minContent ω.E with hm
  set i0 := (sw ω.E).1 with hi0
  have hmemE : ∀ c, m ≤ c → c ≤ maxContent ω.E → c ∈ contents ω.E := fun c h1 h2 =>
    hDE.mem_contents_iff.mpr ⟨h1, h2⟩
  have hWE := hne.2.2.1
  have hUE := hne.2.2.2.1
  have hatt := (hne.2.2.2.2.2.2.1 hc)
  -- the upper copy's contents
  have hubd : ∀ x ∈ ω.upper, m + ω.period ≤ content x ∧ content x < m + ω.period + ω.width := by
    intro x hx
    have hx' := hx
    unfold MarkedInner.upper at hx'
    rw [mem_translate] at hx'
    have := hbd _ hx'
    have e : content (x - ω.v) = content x - ω.period := by
      simp [content, MarkedInner.period]; ring
    rw [e] at this
    omega
  have hcellx : ∀ x : ℤ × ℤ, x = (x.1, x.1 + content x) := fun x => by
    ext <;> simp [content]
  intro k hk
  rcases hk with ⟨hk0, hkw⟩ | ⟨hkQ, hkS⟩
  · -- the low window `0 < k < w`
    have hXw : Xw ω.E k = diagHi ω.E (m + k - 1) - diagHi ω.E (m + k) := by
      rw [Xw_of_mem (by omega) (by omega)]
      unfold wordB bitB; rfl
    have hYw : Yw ω.E k = diagLo ω.E (m + k - 1) - diagLo ω.E (m + k) := by
      rw [Yw_of_mem (by omega) (by omega)]
      unfold wordA bitA; rfl
    have hmc : m ∈ contents ω.E := minContent_mem hEne
    have hm1 : m - 1 ∉ contents ω.E := fun h => by have := minContent_le h; omega
    have hsing := hDE.2.2.2.2 m hmc (Or.inl hm1)
    have hswE : (sw ω.E).1 = diagLo ω.E m := rfl
    constructor
    · -- row flags: the bottom row reaches content `m + k`
      have h1 := (hDE.diagHi_anti hmc (hmemE (m + k - 1) (by omega) (by omega)) (by omega)).1
      have hcell := hWE (rowMark_lower_cell hl hne hrow (c := m + k) (by omega) (by omega))
      have h2 := le_diagHi hcell (show i0 + (m + k) - i0 = m + k by ring)
      rcases Xw_bit hE (k := k) (by omega) (by omega) with h | h
      · exact h
      · omega
    · -- column flags: a row starting at `m + k` makes the lower attachment vertical
      rcases Yw_bit hE (k := k) (by omega) (by omega) with h | h
      · exact h
      exfalso
      have hmk := hmemE (m + k) (by omega) (by omega)
      set l := diagLo ω.E (m + k)
      have hcE : (l, l + (m + k)) ∈ ω.E := diagLo_mem hmk
      have hlow := hWE (rowMark_lower_cell hl hne hrow (c := m + k - 1) (by omega) (by omega))
      have hlo := diagLo_le hlow (show i0 + (m + k - 1) - i0 = m + k - 1 by ring)
      have hcW : (l, l + (m + k)) ∉ ω.W := by
        intro hW
        have := rowMark_lower_row hne hrow hW
        simp only at this
        omega
      have hcU : (l, l + (m + k)) ∉ ω.upper := by
        intro hU
        have := (hubd _ hU).1
        simp only [content] at this
        omega
      have hcO : (l, l + (m + k)) ∈ ω.middle := by
        unfold MarkedInner.middle
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        exact ⟨hcE, hcW, hcU⟩
      have hminO := minContent_le (content_mem_contents hcO)
      obtain ⟨x, hxO, hxmin, hxW⟩ := hatt.1
      have hrx := rowMark_lower_row hne hrow hxW
      have hbx := hbd _ hxW
      simp only [content] at hbx hrx hminO
      have hxc : content x ≤ m + k := by
        rw [hxmin]; simpa [content] using hminO
      have hxW' : x ∈ ω.W := by
        rw [hcellx x, hrx]
        exact rowMark_lower_cell hl hne hrow (by unfold content; omega) (by omega)
      unfold MarkedInner.middle at hxO
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hxO
      exact hxO.2.1 hxW'
  · -- the high window `Q < k < S`
    have hkS' : k < (span ω.E : ℤ) := by omega
    have hXw : Xw ω.E k = diagHi ω.E (m + k - 1) - diagHi ω.E (m + k) := by
      rw [Xw_of_mem (by omega) hkS']
      unfold wordB bitB; rfl
    have hYw : Yw ω.E k = diagLo ω.E (m + k - 1) - diagLo ω.E (m + k) := by
      rw [Yw_of_mem (by omega) hkS']
      unfold wordA bitA; rfl
    have hMc : maxContent ω.E ∈ contents ω.E := maxContent_mem hEne
    have hneU := hne.2.2.2.2.2.1
    have hner : (ne ω.E).1 = i0 + ω.v.1 := rowMark_upper_row hne hrow hneU
    have hneE : (ne ω.E).1 = diagLo ω.E (maxContent ω.E) := rfl
    constructor
    · -- row flags: a row ending at `m + k - 1` makes the upper attachment vertical
      rcases Xw_bit hE (k := k) (by omega) (by omega) with h | h
      · exact h
      exfalso
      have hmk1 := hmemE (m + k - 1) (by omega) (by omega)
      set g := diagHi ω.E (m + k - 1)
      have hcE : (g, g + (m + k - 1)) ∈ ω.E := diagHi_mem hmk1
      have hcW : (g, g + (m + k - 1)) ∉ ω.W := by
        intro hW
        have := (hbd _ hW).2
        simp only [content] at this
        omega
      have hcU : (g, g + (m + k - 1)) ∉ ω.upper := by
        intro hU
        have hr := rowMark_upper_row hne hrow hU
        simp only at hr
        have hup := hUE (rowMark_upper_cell hl hne hrow (c := m + k) (by omega) (by omega))
        have := le_diagHi hup (show i0 + ω.v.1 + (m + k) - (i0 + ω.v.1) = m + k by ring)
        omega
      have hcO : (g, g + (m + k - 1)) ∈ ω.middle := by
        unfold MarkedInner.middle
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        exact ⟨hcE, hcW, hcU⟩
      have hmaxO := le_maxContent (content_mem_contents hcO)
      obtain ⟨x, hxO, hxmax, hxU⟩ := hatt.2
      have hrx := rowMark_upper_row hne hrow hxU
      have hbx := hubd _ hxU
      simp only [content] at hbx hrx hmaxO
      have hxc : m + k - 1 ≤ content x := by
        rw [hxmax]; simpa [content] using hmaxO
      have hxU' : x ∈ ω.upper := by
        rw [hcellx x, hrx]
        exact rowMark_upper_cell hl hne hrow (by unfold content at hxc ⊢; omega)
          (by unfold content; omega)
      unfold MarkedInner.middle at hxO
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hxO
      exact hxO.2.2 hxU'
    · -- column flags: the top row reaches back to content `m + k - 1`
      have h1 := (hDE.diagLo_anti (hmemE (m + k) (by omega) (by omega)) hMc (by omega)).1
      have hup := hUE (rowMark_upper_cell hl hne hrow (c := m + k - 1) (by omega) (by omega))
      have h2 := diagLo_le hup
        (show i0 + ω.v.1 + (m + k - 1) - (i0 + ω.v.1) = m + k - 1 by ring)
      rcases Yw_bit hE (k := k) (by omega) (by omega) with h | h
      · exact h
      · omega

/-- **`ph:rectangular-splice`, the geometric assertion**, for a legal horizontal row mark. -/
theorem twoCopyFlags_of_rowMark {ω : MarkedInner} (hrow : IsRowMark ω) : TwoCopyFlags ω := by
  intro hl hc
  exact twoCopyFlags_of_endRows (endRows_of_rowMark hl hc hrow) hl hc

/-- **`ph:rectangular-splice`.**  For a legal horizontal row mark on a connected `A`, the skew
Schur function of the two-copy diagram is the global scalar `𝒢_Q = ∑ ℓ_x h_{Q+x-y} R_y`. -/
theorem cellSchur_twoCopy_of_rowMark {ω : MarkedInner} (hrow : IsRowMark ω) (hl : ω.IsLegal)
    (hc : ω.case = .a) (hA : IsConnectedSkew ω.E) {n : ℕ} {P : Profile n}
    (hP : cellProfile ω.E = ⟨n, P⟩) :
    cellSchur (twoCopy ω) = globalScalar P ((span ω.E : ℤ) - ω.width) :=
  cellSchur_twoCopy_of_endRows (endRows_of_rowMark hl hc hrow) hl hc hA hP

/-- The empty horizontal mark is a row mark, so `ph:rectangular-splice` holds there with no
further hypothesis. -/
theorem cellSchur_twoCopy_of_isEmptyMark {ω : MarkedInner} (hemp : ω.IsEmptyMark)
    (hl : ω.IsLegal) (hA : IsConnectedSkew ω.E) {n : ℕ} {P : Profile n}
    (hP : cellProfile ω.E = ⟨n, P⟩) :
    cellSchur (twoCopy ω) = globalScalar P ((span ω.E : ℤ) - ω.width) :=
  cellSchur_twoCopy_of_rowMark (isRowMark_of_isEmptyMark hemp) hl hemp.2.2 hA hP

end SkewRibbonRecognition.Comparison
