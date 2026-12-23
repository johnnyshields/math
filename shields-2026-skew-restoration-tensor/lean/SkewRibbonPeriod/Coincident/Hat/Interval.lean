-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Hat/Interval.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Hat/Interval.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Hat/Interval.lean (dependency closure of the cell admission)
import SkewGluing.Local.Final
import SkewGluing.CellSchur

/-!
# The full hat of a case-(a) mark: interval formula and the dual data

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:hat-dual`), the interval formula of the full hat.

For a legal case-(a) mark `(E, W, v)` the full hatted mark has, on the marked diagonal of relative
content `a`, the rows `[lo (a + q) - p, hi a - 1]`.  The dual data `(E, Ŵ + e, v - e, (b))` is
introduced as `dual ω`; its mark has the rows `[lo (a + q) - p + 1, hi a]`, and the full-span
hypothesis makes every one of those row intervals nonempty.

Sorry-free.
-/

namespace SkewRibbonPeriod.Coincident.Hat

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner}

theorem cell_sub_e (ω : MarkedInner) (a r : ℤ) :
    ω.cell a r - eCell = ω.cell a (r - 1) := by
  unfold cell eCell
  ext
  · simp
  · simp only [Prod.snd_sub]; omega

theorem cell_add_neg_v (ω : MarkedInner) (a r : ℤ) :
    ω.cell a r - (-ω.v) = ω.cell (a + ω.period) (r + ω.rowShift) := by
  rw [sub_neg_eq_add, cell_add_v]

/-- Bounds on the offsets of a legal case-(a) mark on a marked diagonal. -/
theorem offsets_a (h : ω.IsLegalNonempty) (hc : ω.case = .a) {a : ℤ} (h0 : 0 ≤ a)
    (h1 : a ≤ ω.widthZ - 1) :
    -1 ≤ ω.dLo a ∧ ω.dLo a ≤ 0 ∧ -1 ≤ ω.dHi a ∧ ω.dHi a ≤ 0 := by
  have s := h.sides_a hc h0 h1
  have t1 := h.thin_lower a h0 h1
  have t2 := h.thin_upper h0 h1
  omega

/-- **Interval formula of the full hat.**  For a legal case-(a) mark the full hat has, on the
marked diagonal of relative content `a`, the rows `[ℓ_{a+q} - p, h_a - 1]`. -/
theorem mem_hatMarkWindow (h : ω.IsLegalNonempty) (hc : ω.case = .a) {a r : ℤ} :
    ω.cell a r ∈ hatMarkWindow ω ↔
      0 ≤ a ∧ a ≤ ω.widthZ - 1 ∧ ω.lo (a + ω.period) - ω.rowShift ≤ r ∧ r ≤ ω.hi a - 1 := by
  unfold hatMarkWindow windowCells
  simp only [Finset.mem_union, Finset.mem_filter, mem_translate, cell_add_e, cell_add_neg_v,
    h.mem_E, h.mem_W]
  have hq := h.width_lt_period
  have hw := h.width_pos
  by_cases ha : 0 ≤ a ∧ a ≤ ω.widthZ - 1
  · obtain ⟨b1, b2, b3, b4⟩ := offsets_a h hc ha.1 ha.2
    obtain ⟨r0, c1, c2, c3, c4⟩ := h.W_row ha.1 ha.2
    simp only [dLo, dHi] at b1 b2 b3 b4
    have := h.lo_le_hi (a := a) ha.1 (by omega)
    omega
  · constructor
    · intro hh; omega
    · intro hh; omega

/-- The full hat is contained in the diagonals of the mark. -/
theorem hat_cell_range (h : ω.IsLegalNonempty) (hc : ω.case = .a) {x : ℤ × ℤ}
    (hx : x ∈ hatMarkWindow ω) :
    ∃ a r, x = ω.cell a r ∧ 0 ≤ a ∧ a ≤ ω.widthZ - 1 ∧
      ω.lo (a + ω.period) - ω.rowShift ≤ r ∧ r ≤ ω.hi a - 1 := by
  obtain ⟨a, r, rfl⟩ := ω.exists_cell x
  exact ⟨a, r, rfl, (mem_hatMarkWindow h hc).mp hx⟩

/-- The dual data of a case-(a) mark: the same inner, the mark `Ŵ + e`, the displacement `v - e`,
and case (b). -/
def dual (ω : MarkedInner) : MarkedInner where
  E := ω.E
  W := translate eCell (hatMarkWindow ω)
  v := ω.v - eCell
  case := .b

@[simp] theorem dual_E (ω : MarkedInner) : (dual ω).E = ω.E := rfl
@[simp] theorem dual_case (ω : MarkedInner) : (dual ω).case = .b := rfl

theorem dual_cell (ω : MarkedInner) (a r : ℤ) : (dual ω).cell a r = ω.cell a r := rfl
theorem dual_lo (ω : MarkedInner) (a : ℤ) : (dual ω).lo a = ω.lo a := rfl
theorem dual_hi (ω : MarkedInner) (a : ℤ) : (dual ω).hi a = ω.hi a := rfl

theorem dual_rowShift (ω : MarkedInner) : (dual ω).rowShift = ω.rowShift - 1 := by
  simp [dual, rowShift, eCell]

theorem dual_period (ω : MarkedInner) : (dual ω).period = ω.period := by
  simp [dual, period, content, eCell]

/-- Hypothesis of `lem:hat-dual`: the full hat is connected and has the span of the mark. -/
def FullSpanHat (ω : MarkedInner) : Prop :=
  IsConnectedSkew (hatMarkWindow ω) ∧ span (hatMarkWindow ω) = span ω.W

theorem dual_width (hf : FullSpanHat ω) : (dual ω).width = ω.width := by
  unfold MarkedInner.width
  have : (dual ω).W = translate eCell (hatMarkWindow ω) := rfl
  rw [this, span_translate]
  exact hf.2

theorem dual_widthZ (hf : FullSpanHat ω) : (dual ω).widthZ = ω.widthZ := by
  unfold widthZ; rw [dual_width hf]

/-- The mark of the dual data, row by row. -/
theorem mem_dual_W (h : ω.IsLegalNonempty) (hc : ω.case = .a) {a r : ℤ} :
    ω.cell a r ∈ (dual ω).W ↔
      0 ≤ a ∧ a ≤ ω.widthZ - 1 ∧ ω.lo (a + ω.period) - ω.rowShift + 1 ≤ r ∧ r ≤ ω.hi a := by
  have : (dual ω).W = translate eCell (hatMarkWindow ω) := rfl
  rw [this, mem_translate, cell_sub_e, mem_hatMarkWindow h hc]
  omega

/-- The upper copy of the dual data, row by row. -/
theorem mem_dual_upper (ω : MarkedInner) (a r : ℤ) :
    ω.cell (a + ω.period) r ∈ (dual ω).upper ↔
      ω.cell a (r - (ω.rowShift - 1)) ∈ (dual ω).W := by
  have hp := period_eq ω
  unfold MarkedInner.upper
  change _ ∈ SkewGluing.translate (ω.v - eCell) _ ↔ _
  rw [mem_translate]
  have e : ω.cell (a + ω.period) r - (ω.v - eCell) = ω.cell a (r - (ω.rowShift - 1)) := by
    unfold cell eCell rowShift
    ext
    · simp
    · simp only [Prod.snd_sub]; omega
  rw [e]

/-- Under the full-span hypothesis every marked diagonal carries a row of the dual mark. -/
theorem hat_nonempty_rows (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω)
    {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ ω.widthZ - 1) :
    ω.lo (a + ω.period) - ω.rowShift ≤ ω.hi a - 1 := by
  have hsub : Finset.Icc (minContent ω.E) (minContent ω.E + ω.widthZ - 1) ⊆
      contents (hatMarkWindow ω) := by
    have hss : contents (hatMarkWindow ω) ⊆
        Finset.Icc (minContent ω.E) (minContent ω.E + ω.widthZ - 1) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨a', r', rfl, b1, b2, -⟩ := hat_cell_range h hc hx
      rw [content_cell, Finset.mem_Icc]
      omega
    have hcard : (contents (hatMarkWindow ω)).card =
        (Finset.Icc (minContent ω.E) (minContent ω.E + ω.widthZ - 1)).card := by
      have e1 : (contents (hatMarkWindow ω)).card = ω.width := hf.2
      rw [e1, Int.card_Icc]
      have : ω.widthZ = (ω.width : ℤ) := rfl
      omega
    exact (Finset.eq_of_subset_of_card_le hss (le_of_eq hcard.symm) ▸ le_refl _)
  have hk : minContent ω.E + a ∈ contents (hatMarkWindow ω) :=
    hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp hk
  obtain ⟨a', r', rfl, b1, b2, b3, b4⟩ := hat_cell_range h hc hx
  have : a' = a := by
    have := content_cell ω a' r'
    omega
  subst this
  omega

end SkewRibbonPeriod.Coincident.Hat
