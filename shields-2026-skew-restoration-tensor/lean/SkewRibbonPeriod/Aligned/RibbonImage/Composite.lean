-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/RibbonImage/Composite.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/RibbonImage/Composite.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/RibbonImage/Composite.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.RibbonImage.Cuts
import SkewRibbonPeriod.Aligned.RibbonImage.Spec
import SkewRibbonPeriod.Faithful.Faithful
import SkewRibbonPeriod.Empty.RowCount

/-!
# Row composites of an empty marked ribbon

Supports `lem:ribbon-image` in `shields-2026-skew-ribbon-period.tex`, "Aligned reconstruction
before minimality" (`app:aligned`).

For an empty mark `η` on a ribbon `E` of span `q`, the composite `Row_j ∘_η E` of a row of `j`
cells is the ribbon made of `j` copies of `E`, each joined to the next by an eastern step, so it
has `jq` cells, `j (rows E - 1) + 1` rows, and no cut at a multiple of `q`.  Consequently the
coarse specialization of the fine row map is the twist `h_j ↦ ε^j h_j`, `ε = (-1)^(rows E - 1)`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing SkewMarkedFactor Finset MvPolynomial

/-- A connected skew diagram with as many cells as diagonals is a ribbon. -/
theorem isRibbon_of_card_eq_span {R : Diagram} (hR : IsConnectedSkew R) (h : R.card = span R) :
    GaugeExample.IsRibbon R := by
  refine ⟨hR, ?_⟩
  rintro x hx ⟨h1, h2, h3⟩
  have hinj : Set.InjOn content (R : Set (ℤ × ℤ)) := by
    have : (R.image content).card = R.card := by
      rw [h]; rfl
    exact Finset.injOn_of_card_image_eq this
  have := hinj (show x ∈ (R : Set (ℤ × ℤ)) from hx)
    (show x + (1, 1) ∈ (R : Set (ℤ × ℤ)) from h3) (by simp [content])
  have h4 := congrArg Prod.fst this
  simp at h4

theorem isRibbon_rowCells {j : ℕ} (hj : 1 ≤ j) : GaugeExample.IsRibbon (rowCells 0 (j : ℤ)) := by
  refine ⟨isConnectedSkew_rowCells (by omega), ?_⟩
  rintro ⟨a, b⟩ hx ⟨-, h2, -⟩
  have h3 := (mem_rowCells.mp h2).1
  have h4 := (mem_rowCells.mp hx).1
  simp at h3
  omega

section

variable {η : MarkedInner} (hη : η.IsLegal) (hemp : η.IsEmptyMark)
  (hrib : GaugeExample.IsRibbon η.E)

include hemp in
theorem emptyMark_width : η.width = 0 := by
  have : η.W = ∅ := hemp.1
  simp [MarkedInner.width, this, span, contents]

include hemp hrib in
theorem emptyMark_period : η.period = (η.E.card : ℤ) := by
  have h := MarkedInner.eq_emptyMarkH hemp
  have hE : IsConnectedSkew η.E := hrib.1
  have hne := hE.2.1
  have hper : (emptyMarkH η.E).period = (span η.E : ℤ) := by
    change content (vH η.E) = (span η.E : ℤ)
    unfold vH
    rw [content_add, MarkedInner.content_sub, content_ne hne, content_sw hne,
        span_eq_of_isConnectedSkew hE]
    simp [content]
  conv_lhs => rw [h]
  rw [hper, IsRibbon.card_eq_span hrib]

include hemp in
/-- Membership in the row composite: the cells of the `j` copies of `E`. -/
theorem mem_rowComposite {j : ℕ} (hj : 1 ≤ j) {x : ℤ × ℤ} :
    x ∈ η.compose (rowCells 0 (j : ℤ)) ↔ ∃ t : ℕ, t < j ∧ x - (t : ℤ) • η.v ∈ η.E := by
  have hne : (rowCells 0 (j : ℤ)).Nonempty := ⟨(0, 0), mem_rowCells.mpr ⟨rfl, le_refl _, by omega⟩⟩
  rw [compose_empty_eq hemp hne, Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hd, hx⟩
    obtain ⟨ha, hb1, hb2⟩ := mem_rowCells.mp hd
    obtain ⟨a, b⟩ := d
    simp only at ha
    subst ha
    refine ⟨b.toNat, by omega, ?_⟩
    have : η.origin (rowCells 0 (j : ℤ)) (0, b) = b • η.v := by
      have hc := hemp.2.2
      simp [MarkedInner.origin, hc, content]
    rw [this, mem_translate] at hx
    have hb : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb1
    rw [hb]; exact hx
  · rintro ⟨t, ht, hx⟩
    refine ⟨(0, (t : ℤ)), mem_rowCells.mpr ⟨rfl, by omega, by omega⟩, ?_⟩
    have : η.origin (rowCells 0 (j : ℤ)) (0, (t : ℤ)) = (t : ℤ) • η.v := by
      have hc := hemp.2.2
      simp [MarkedInner.origin, hc, content]
    rw [this, mem_translate]; exact hx

include hη hemp hrib in
theorem rowComposite_minContent {j : ℕ} (hj : 1 ≤ j) :
    minContent (η.compose (rowCells 0 (j : ℤ))) = minContent η.E := by
  have hE : IsConnectedSkew η.E := hrib.1
  have hne : η.E.Nonempty := hE.2.1
  have hq := hη.period_pos
  have hv : content η.v = η.period := rfl
  apply minContent_eq_of
  · have hsw : sw η.E ∈ η.compose (rowCells 0 (j : ℤ)) :=
      (mem_rowComposite hemp hj).mpr ⟨0, by omega, by simpa using sw_mem hne⟩
    have := content_mem_contents hsw
    rwa [content_sw hne] at this
  · intro k hk
    obtain ⟨i, hi⟩ := mem_contents_iff.mp hk
    obtain ⟨t, ht, hx⟩ := (mem_rowComposite hemp hj).mp hi
    have h1 := minContent_le (content_mem_contents hx)
    rw [MarkedInner.content_sub, MarkedInner.content_smul, hv] at h1
    simp only [content] at h1
    have : (0 : ℤ) ≤ (t : ℤ) * η.period := by positivity
    simp only [content] at *
    linarith

include hη hemp hrib in
theorem rowComposite_card {j : ℕ} (hj : 1 ≤ j) :
    (η.compose (rowCells 0 (j : ℤ))).card = j * η.E.card := by
  have hr : IsConnectedSkew (rowCells 0 (j : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hne : (rowCells 0 (j : ℤ)).Nonempty := hr.2.1
  have hq := emptyMark_period hemp hrib
  have hle : (η.compose (rowCells 0 (j : ℤ))).card ≤ j * η.E.card := by
    rw [compose_empty_eq hemp hne]
    refine (Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_const_nat (m := η.E.card)]
    · rw [SkewMarkedFactor.card_rowCells]
    · intro d _
      exact card_translate' _ _
  have hspan := MarkedInner.span_compose hr hη
  rw [span_rowCells, emptyMark_width hemp] at hspan
  have hge : span (η.compose (rowCells 0 (j : ℤ))) ≤ (η.compose (rowCells 0 (j : ℤ))).card :=
    Finset.card_image_le
  have : (span (η.compose (rowCells 0 (j : ℤ))) : ℤ) = j * η.E.card := by
    rw [hspan, hq]; simp
  have h2 : span (η.compose (rowCells 0 (j : ℤ))) = j * η.E.card := by exact_mod_cast this
  omega

include hη hemp hrib in
theorem rowComposite_isRibbon {j : ℕ} (hj : 1 ≤ j) :
    GaugeExample.IsRibbon (η.compose (rowCells 0 (j : ℤ))) := by
  have hr : IsConnectedSkew (rowCells 0 (j : ℤ)) := isConnectedSkew_rowCells (by omega)
  refine isRibbon_of_card_eq_span (hη.isConnectedSkew_compose hr) ?_
  have hspan := MarkedInner.span_compose hr hη
  rw [span_rowCells, emptyMark_width hemp, emptyMark_period hemp hrib] at hspan
  have : (span (η.compose (rowCells 0 (j : ℤ))) : ℤ) = j * η.E.card := by
    rw [hspan]; simp
  rw [rowComposite_card hη hemp hrib hj]
  exact_mod_cast this.symm

include hemp hrib in
theorem rowComposite_numRows {j : ℕ} (hj : 1 ≤ j) :
    (numRows (η.compose (rowCells 0 (j : ℤ))) : ℤ) = j * ((numRows η.E : ℤ) - 1) + 1 := by
  have := numRows_compose_empty_ribbon hrib.1 hemp (isRibbon_rowCells hj)
  rw [this, SkewMarkedFactor.card_rowCells, SkewMarkedFactor.numRows_rowCells hj]
  simp

include hη hemp hrib in
theorem rowComposite_noCut {j m : ℕ} (hj : 1 ≤ j) (hm0 : 0 < m) (hmj : m < j) :
    m * η.E.card ∉ ribbonCuts (η.compose (rowCells 0 (j : ℤ))) := by
  have hE : IsConnectedSkew η.E := hrib.1
  have hne : η.E.Nonempty := hE.2.1
  have hq := emptyMark_period hemp hrib
  have hv : content η.v = η.period := rfl
  have hvH : η.v = vH η.E := hemp.2.1
  rw [mem_ribbonCuts]
  rintro ⟨-, hno⟩
  apply hno
  have hspan := span_eq_of_isConnectedSkew hE
  have hcs : span η.E = η.E.card := (IsRibbon.card_eq_span hrib).symm
  refine ⟨ne η.E + (((m - 1 : ℕ) : ℤ)) • η.v, ?_, ?_, ?_⟩
  · exact (mem_rowComposite hemp hj).mpr ⟨m - 1, by omega, by simpa using ne_mem hne⟩
  · rw [rowComposite_minContent hη hemp hrib hj, content_add, MarkedInner.content_smul, hv,
      content_ne hne, hq]
    have h1 : (maxContent η.E : ℤ) - minContent η.E + 1 = span η.E := hspan.symm
    have h2 : (((m - 1 : ℕ) : ℤ)) = (m : ℤ) - 1 := by omega
    rw [h2]
    have h3 : (span η.E : ℤ) = η.E.card := by exact_mod_cast hcs
    push_cast
    linarith
  · refine (mem_rowComposite hemp hj).mpr ⟨m, hmj, ?_⟩
    have : ne η.E + (((m - 1 : ℕ) : ℤ)) • η.v + (0, 1) - (m : ℤ) • η.v = sw η.E := by
      have h2 : (m : ℤ) = (((m - 1 : ℕ) : ℤ)) + 1 := by omega
      rw [h2, add_smul, one_smul, hvH]
      unfold vH
      ext <;> simp <;> ring
    rw [this]; exact sw_mem hne

end

end SkewRibbonPeriod
