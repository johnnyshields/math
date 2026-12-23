-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Hat/Main.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Hat/Main.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Hat/Main.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Hat.RowCount

/-!
# The full-hat gauge (`lem:hat-dual`)

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:hat-dual`): if the full hatted mark of an ordinary chart is connected and
has the same span as its mark, it is the other legal ordinary overlap on the same inner.

For a legal case-(a) mark `(E, W, v)` with a connected full hat `Ŵ` of the span of `W`:

* the data `(E, Ŵ + e, v - e, (b))` is legal (`dual_isLegal`);
* the full hat has the rows `[ℓ_{a+q} - p, h_a - 1]` on the marked diagonal of relative content
  `a` (`mem_hatMarkWindow`);
* the original data are recovered from the dual data, whose full hat is the original mark
  (`dual_inverse`);
* the full hat has one row fewer than the mark, and the full hat of the dual data one row more,
  so the connected mark is not Schur-equal to its full hat (`hat_not_cellSchur_eq`).

The gauge identity `D ∘_a E = AT(D) ∘_b E` and the exchange of the mark and hatted-mark functions
are statements about the composed diagrams and are not part of this module.

Sorry-free.
-/

namespace SkewRibbonPeriod.Coincident.Hat

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner} {s t : ℤ}

/-- The southwest cell of the mark. -/
theorem sw_W_row (h : ω.IsLegalNonempty) : (sw ω.W).1 = ω.lo 0 := by
  have hn := h.nonemptyMark
  have := eq_sw_of_content hn.2.1 h.sw_cell (by rw [h.minContent_W, content_cell]; ring)
  rw [← this]
  rfl

theorem maxContent_W (h : ω.IsLegalNonempty) :
    maxContent ω.W = minContent ω.E + ω.widthZ - 1 := by
  have hn := h.nonemptyMark
  have := span_eq_of_isConnectedSkew hn.2.1
  have e : (span ω.W : ℤ) = ω.widthZ := rfl
  have := h.minContent_W
  omega

theorem cell_last_mem_W (h : ω.IsLegalNonempty) (hc : ω.case = .a) :
    ω.cell (ω.widthZ - 1) (ω.lo (ω.widthZ - 1)) ∈ ω.W := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  obtain ⟨b1, b2, b3, b4⟩ := offsets_a h hc (a := ω.widthZ - 1) (by omega) le_rfl
  obtain ⟨r0, c1, c2, c3, c4⟩ := h.W_row (a := ω.widthZ - 1) (by omega) le_rfl
  have := h.lo_le_hi (a := ω.widthZ - 1) (by omega) (by omega)
  simp only [dLo, dHi] at b1 b2 b3 b4
  rw [h.mem_W]
  omega

theorem ne_W_row (h : ω.IsLegalNonempty) (hc : ω.case = .a) :
    (ne ω.W).1 = ω.lo (ω.widthZ - 1) := by
  have hn := h.nonemptyMark
  have := eq_ne_of_content hn.2.1 (cell_last_mem_W h hc)
    (by rw [maxContent_W h, content_cell]; ring)
  rw [← this]
  rfl

theorem minContent_hat (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω) :
    minContent (hatMarkWindow ω) = minContent ω.E := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  have hn0 := hat_nonempty_rows h hc hf (a := 0) le_rfl (by omega)
  have hmem : ω.cell 0 (ω.lo (0 + ω.period) - ω.rowShift) ∈ hatMarkWindow ω := by
    rw [mem_hatMarkWindow h hc]; omega
  have hk := content_mem_contents hmem
  rw [content_cell] at hk
  refine minContent_eq_of (by simpa using hk) ?_
  intro k hk'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk'
  obtain ⟨a, r, rfl, b1, b2, -⟩ := hat_cell_range h hc hx
  rw [content_cell]
  omega

theorem maxContent_hat (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω) :
    maxContent (hatMarkWindow ω) = minContent ω.E + ω.widthZ - 1 := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  have hn0 := hat_nonempty_rows h hc hf (a := ω.widthZ - 1) (by omega) le_rfl
  have hmem : ω.cell (ω.widthZ - 1) (ω.lo (ω.widthZ - 1 + ω.period) - ω.rowShift) ∈
      hatMarkWindow ω := by
    rw [mem_hatMarkWindow h hc]; omega
  have hk := content_mem_contents hmem
  rw [content_cell] at hk
  refine maxContent_eq_of (by rwa [← add_sub_assoc] at hk) ?_
  intro k hk'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk'
  obtain ⟨a, r, rfl, b1, b2, -⟩ := hat_cell_range h hc hx
  rw [content_cell]
  omega

/-- The southwest cell of the full hat is one row above that of the mark. -/
theorem sw_hat_row (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω) :
    (sw (hatMarkWindow ω)).1 = ω.lo (0 + ω.period) - ω.rowShift := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  have hn0 := hat_nonempty_rows h hc hf (a := 0) le_rfl (by omega)
  have hmem : ω.cell 0 (ω.lo (0 + ω.period) - ω.rowShift) ∈ hatMarkWindow ω := by
    rw [mem_hatMarkWindow h hc]; omega
  have := eq_sw_of_content hf.1 hmem (by rw [minContent_hat h hc hf, content_cell]; ring)
  rw [← this]
  rfl

/-- The northeast cell of the full hat is that of the mark. -/
theorem ne_hat_row (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω) :
    (ne (hatMarkWindow ω)).1 = ω.lo (ω.widthZ - 1 + ω.period) - ω.rowShift := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  have hn0 := hat_nonempty_rows h hc hf (a := ω.widthZ - 1) (by omega) le_rfl
  have hmem : ω.cell (ω.widthZ - 1) (ω.lo (ω.widthZ - 1 + ω.period) - ω.rowShift) ∈
      hatMarkWindow ω := by
    rw [mem_hatMarkWindow h hc]; omega
  have := eq_ne_of_content hf.1 hmem (by rw [maxContent_hat h hc hf, content_cell]; ring)
  rw [← this]
  rfl

/-- **`lem:hat-dual`, row count.**  The full hat has one row fewer than the mark. -/
theorem numRows_hat (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω) :
    numRows ω.W = numRows (hatMarkWindow ω) + 1 := by
  obtain ⟨s, t, hp⟩ := exists_phases_a h hc hf
  have hw := h.width_pos
  have e1 := numRows_eq h.nonemptyMark.2.1
  have e2 := numRows_eq hf.1
  rw [sw_W_row h, ne_W_row h hc] at e1
  rw [sw_hat_row h hc hf, ne_hat_row h hc hf] at e2
  have l0 := (hp.lo_off 0 le_rfl (by omega)).1 hp.t_pos
  have l1 := (hp.lo_off (ω.widthZ - 1) (by omega) le_rfl).2 hp.t_lt
  omega

/-- **`lem:hat-dual`, last clause.**  A connected full-span hat is not Schur-equal to its own
mark. -/
theorem hat_not_cellSchur_eq (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω) :
    cellSchur (hatMarkWindow ω) ≠ cellSchur ω.W := by
  intro hs
  have := numRows_eq_of_cellSchur_eq hf.1 h.nonemptyMark.2.1 hs
  have := numRows_hat h hc hf
  omega

/-- The same for the dual data, whose full hat is the original mark: the dual mark is not
Schur-equal to its full hat. -/
theorem dual_hat_not_cellSchur_eq (h : ω.IsLegalNonempty) (hc : ω.case = .a)
    (hf : FullSpanHat ω) :
    cellSchur (hatMarkWindow (dual ω)) ≠ cellSchur (dual ω).W := by
  rw [hat_dual_eq h hc hf]
  have : (dual ω).W = translate eCell (hatMarkWindow ω) := rfl
  rw [this, cellSchur_translate]
  exact fun hs => hat_not_cellSchur_eq h hc hf hs.symm

/-- **`lem:hat-dual`.**  Let `(E, W, v)` be a legal case-(a) mark whose full hat `Ŵ` is a
connected skew diagram with the span of `W`.  Then

1. `(E, Ŵ + e, v - e, (b))` is a legal marked inner;
2. the full hat has the rows `[ℓ_{a+q} - p, h_a - 1]` on the marked diagonal of relative content
   `a`;
3. the original data are recovered from the dual data: the full hat of the dual is `W` and
   `(v - e) + e = v`;
4. the full hat has one row fewer than `W`, so it is not Schur-equal to `W`. -/
theorem hat_dual (h : ω.IsLegal) (hW : ω.W.Nonempty) (hc : ω.case = .a) (hf : FullSpanHat ω) :
    (dual ω).IsLegal ∧
    (∀ a r : ℤ, ω.cell a r ∈ hatMarkWindow ω ↔
      0 ≤ a ∧ a ≤ ω.widthZ - 1 ∧ ω.lo (a + ω.period) - ω.rowShift ≤ r ∧ r ≤ ω.hi a - 1) ∧
    ((dual ω).E = ω.E ∧ hatMarkWindow (dual ω) = ω.W ∧ (dual ω).v + eCell = ω.v) ∧
    (numRows ω.W = numRows (hatMarkWindow ω) + 1 ∧
      cellSchur (hatMarkWindow ω) ≠ cellSchur ω.W) := by
  have hl : ω.IsLegalNonempty := ⟨h, hW⟩
  exact ⟨dual_isLegal hl hc hf, fun a r => mem_hatMarkWindow hl hc, dual_inverse hl hc hf,
    numRows_hat hl hc hf, hat_not_cellSchur_eq hl hc hf⟩

end SkewRibbonPeriod.Coincident.Hat
