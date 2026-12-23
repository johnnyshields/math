-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Hat/Gauge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Hat/Gauge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Hat/Gauge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Hat.Main
import SkewGluing.OlsonHarris.Plan.EdgeCase.AntiHat

/-!
# The gauge identity of the full-hat dual

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:hat-dual`): "The two gauges interchange the mark and hatted-mark functions
and antitranspose the outer.  They preserve the whole parent ... The copy origins give the literal
identity `D ∘_a E = AT(D) ∘_b E` ... Consequently the full normalization factors exchange their
`A, B` roles and their row/column exponents, preserving the original whole identity."

For a legal case-(a) mark with connected full-span hat, and `ω'` its dual:

* `D ∘_ω E = AT(D) ∘_{ω'} E` for every nonempty outer `D` (`compose_dual`);
* `s_{W'} = s_{Ŵ}`, `s_{Ŵ'} = s_W`, and the hatted middles, hence their functions, coincide
  (`cellSchur_dual_W`, `cellSchur_hatMarkFin_dual`, `hatMiddleFin_dual`);
* `AT` exchanges the row and the column count of a diagram and fixes the span
  (`numRows_antitranspose`, `numCols_antitranspose`), so the modified composition of a component
  is unchanged (`componentT_dual`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Coincident.Hat

open SkewGluing SkewGluing.MarkedInner SkewGluing.Plan

variable {ω : MarkedInner}

/-- **Gauge identity.**  `D ∘_a E = AT(D) ∘_b E`, with no translation. -/
theorem compose_dual {D : Diagram} (hD : D.Nonempty) (hc : ω.case = .a) :
    ω.compose D = (dual ω).compose (antitranspose D) :=
  compose_antitranspose_gauge hD rfl hc rfl (dual_v_add_e ω).symm

/-- The lower-mark function of the dual is the hatted-mark function of the original. -/
theorem cellSchur_dual_W (h : ω.IsLegalNonempty) :
    cellSchur (dual ω).W = cellSchur (hatMarkFin ω) := by
  rw [Plan.MarkedInner.hatMarkFin_eq_hatMarkWindow h.1.1 h.1.2.2.1]
  have : (dual ω).W = translate eCell (hatMarkWindow ω) := rfl
  rw [this, cellSchur_translate]

/-- The dual is well formed and narrow, so its hat is the finite window hat. -/
theorem cellSchur_hatMarkFin_dual (h : ω.IsLegalNonempty) (hc : ω.case = .a)
    (hf : FullSpanHat ω) : cellSchur (hatMarkFin (dual ω)) = cellSchur ω.W := by
  have hl := dual_isLegal h hc hf
  rw [Plan.MarkedInner.hatMarkFin_eq_hatMarkWindow hl.1 hl.2.2.1, hat_dual_eq h hc hf]

theorem middle_private_dual (h : ω.IsLegalNonempty) (hc : ω.case = .a) {a r : ℤ}
    (hw : ω.widthZ ≤ a) (ha : a < ω.period) :
    ω.cell a r ∈ (dual ω).middle ↔ ω.cell a r ∈ ω.middle := by
  rw [mem_middle_dual_lower h hc ha, h.mem_middle_private hw ha, h.mem_E, mem_dual_W h hc]
  have := h.width_pos
  omega

theorem hat_middle_orig (h : ω.IsLegalNonempty) {a r : ℤ} (hx : ω.cell a r ∈ ω.middle)
    (hx' : ω.cell a (r + 1) ∈ ω.middle) : ω.widthZ + 1 ≤ a ∧ a ≤ ω.period - 2 := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hE := (h.mem_middle.mp hx).1
  have hE' := (h.mem_middle.mp hx').1
  rw [h.mem_E] at hE hE'
  have thin := fun hm => h.middle_thin hx hx' (by rw [content_cell, content_cell]) hm
  by_cases h1 : a ≤ ω.widthZ - 1
  · have := thin (Or.inl (by rw [content_cell]; omega))
    have := congrArg Prod.fst this
    simp [cell] at this
  by_cases h2 : ω.period ≤ a
  · have := thin (Or.inr (by rw [content_cell]; omega))
    have := congrArg Prod.fst this
    simp [cell] at this
  by_cases h3 : a = ω.widthZ
  · have := h.lo_w_eq_hi_w
    subst h3
    omega
  by_cases h4 : a = ω.period - 1
  · have := h.lo_pred_period_eq_hi
    subst h4
    omega
  omega

/-- The hatted middles of the two gauges coincide. -/
theorem hatMiddleFin_dual (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω) :
    hatMiddleFin (dual ω) = hatMiddleFin ω := by
  obtain ⟨s, t, hp⟩ := exists_phases_a h hc hf
  have hq := h.width_lt_period
  ext x
  obtain ⟨a, r, rfl⟩ := ω.exists_cell x
  rw [Plan.MarkedInner.mem_hatMiddleFin, Plan.MarkedInner.mem_hatMiddleFin, cell_add_e]
  constructor
  · rintro ⟨h1, h2⟩
    have hr := dual_hat_middle h hc hp h1 h2
    rw [middle_private_dual h hc (by omega) (by omega)] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hr := hat_middle_orig h h1 h2
    rw [← middle_private_dual h hc (by omega) (by omega)] at h1 h2
    exact ⟨h1, h2⟩

theorem cellSchur_hatMiddleFin_dual (h : ω.IsLegalNonempty) (hc : ω.case = .a)
    (hf : FullSpanHat ω) : cellSchur (hatMiddleFin (dual ω)) = cellSchur (hatMiddleFin ω) := by
  rw [hatMiddleFin_dual h hc hf]

/-! ### Rows and columns under antitransposition -/

theorem numRows_antitranspose (C : Diagram) : numRows (antitranspose C) = numCols C := by
  unfold numCols numRows rowSet transpose antitranspose
  simp only [Finset.image_image, Function.comp_def, Prod.fst_swap]
  have : C.image (fun x => -x.2) = (C.image Prod.snd).image Neg.neg := by
    rw [Finset.image_image]; rfl
  change (C.image fun x => -x.2).card = _
  rw [this, Finset.card_image_of_injective _ neg_injective]

theorem numCols_antitranspose (C : Diagram) : numCols (antitranspose C) = numRows C := by
  unfold numCols numRows rowSet transpose antitranspose
  simp only [Finset.image_image, Function.comp_def, Prod.fst_swap]
  have : C.image (fun x => -x.1) = (C.image Prod.fst).image Neg.neg := by
    rw [Finset.image_image]; rfl
  change (C.image fun x => -x.1).card = _
  rw [this, Finset.card_image_of_injective _ neg_injective]

theorem card_antitranspose' (C : Diagram) : (antitranspose C).card = C.card :=
  card_antitranspose C

/-- The modified composition of a component is the same for the two gauges: the roles of `A` and
`B` and of the row and column exponents are exchanged. -/
theorem componentT_dual (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω)
    {C : Diagram} (hC : C.Nonempty) :
    componentT (dual ω) (antitranspose C) = componentT ω C := by
  unfold componentT
  rw [cellSchur_dual_W h, cellSchur_hatMarkFin_dual h hc hf, cellSchur_hatMiddleFin_dual h hc hf,
    ← compose_dual hC hc, numRows_antitranspose, numCols_antitranspose, card_antitranspose',
    span_antitranspose]
  ring

end SkewRibbonPeriod.Coincident.Hat
