-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/TemplateA.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/TemplateA.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/TemplateA.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Producers.CapBitsA
import SkewRibbonPeriod.Response.Producers.OfRef

/-!
# The cap template of an ordinary-(a) composite with a line outer

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `eq:ordinary-references`, `eq:vacancy-template`).

For a row outer the active indices are `σ = s - (w - c)` and `τ = t`; for a column outer
`σ = t - (w - c)` and `τ = s`.  The template is the template of the `p`-translate window of the
cap's flags, the cap lists being recovered from it by the frame kind.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing

/-- The reference rows: the `p`-translate window of the row flags. -/
def refRowsOf (S : Diagram) (p c : ℤ) : Finset ℤ :=
  window (flagI S) ((span S : ℤ) - p - c) ((span S : ℤ) - p) ((span S : ℤ) - p - c)

/-- The reference columns: the `p`-translate window of the column flags. -/
def refColsOf (S : Diagram) (p c : ℤ) : Finset ℤ :=
  window (flagC S) ((span S : ℤ) - p - c) ((span S : ℤ) - p) ((span S : ℤ) - p - c)

theorem refRowsOf_range {S : Diagram} {p c y : ℤ} (h : y ∈ refRowsOf S p c) : 0 ≤ y ∧ y ≤ c := by
  obtain ⟨-, h2, h3⟩ := mem_window.mp h
  omega

theorem refColsOf_range {S : Diagram} {p c y : ℤ} (h : y ∈ refColsOf S p c) : 0 ≤ y ∧ y ≤ c := by
  obtain ⟨-, h2, h3⟩ := mem_window.mp h
  omega

/-- The lower reference rows: the `p`-translate window of the lower cap's row flags. -/
def lowRowsOf (S : Diagram) (p c : ℤ) : Finset ℤ := window (flagI S) p (p + c) p

/-- The lower reference columns: the `p`-translate window of the lower cap's column flags. -/
def lowColsOf (S : Diagram) (p c : ℤ) : Finset ℤ := window (flagC S) p (p + c) p

theorem lowRowsOf_range {S : Diagram} {p c y : ℤ} (h : y ∈ lowRowsOf S p c) : 0 ≤ y ∧ y ≤ c := by
  obtain ⟨-, h2, h3⟩ := mem_window.mp h
  omega

theorem lowColsOf_range {S : Diagram} {p c y : ℤ} (h : y ∈ lowColsOf S p c) : 0 ≤ y ∧ y ≤ c := by
  obtain ⟨-, h2, h3⟩ := mem_window.mp h
  omega

namespace OrdBits

variable {S : Diagram} {p w t s M ea eb : ℤ} (h : OrdBits S p w t s M ea eb)

include h

/-- The row-outer template: `σ = s - (w - c)`, `τ = t`. -/
theorem template_row {c : ℤ} (hc1 : 1 ≤ c) (hcw : c ≤ w) (hea : ea = 0) (heb : eb = 0)
    (hcI : refRowsOf S p c \ refColsOf S p c = lowRowsOf S p c \ lowColsOf S p c)
    (hcC : refColsOf S p c \ refRowsOf S p c = lowColsOf S p c \ lowRowsOf S p c)
    (hcard : (refRowsOf S p c).card = (refColsOf S p c).card)
    (hσ : w - s ≤ c) (hτ : t ≤ c) :
    ∃ T : CapTemplate, T.Active ∧ T.c = c ∧ T.kind = .ordinaryRow ∧
      T.capRows = Ucap S c ∧ T.capCols = Cplus S c ∧
      T.lowCapRows = Iminus S c ∧ T.lowCapCols = Vcap S c ∧
      T.refRows = refRowsOf S p c ∧ T.refCols = refColsOf S p c ∧
      T.lowRefRows = lowRowsOf S p c ∧ T.lowRefCols = lowColsOf S p c := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  have hM2 := h.M_two
  have hM1 : (M - 1) * p = M * p - p := by ring
  have hs := h.s_range
  have ht := h.t_range
  let T := CapTemplate.ofRef c (refRowsOf S p c) (refColsOf S p c)
    (lowRowsOf S p c) (lowColsOf S p c)
    (fun x hx => refRowsOf_range hx) (fun x hx => refColsOf_range hx)
    (fun x hx => lowRowsOf_range hx) hcard hcI hcC
    (s - (w - c)) t .ordinaryRow
  have e1 : T.refRows = refRowsOf S p c := ofRef_refRows
  have e2 : T.refCols = refColsOf S p c := ofRef_refCols
  have e3 : T.lowRefRows = lowRowsOf S p c := ofRef_lowRefRows
  have e4 : T.lowRefCols = lowColsOf S p c := ofRef_lowRefCols
  have hσnot : s - (w - c) ∉ refRowsOf S p c := by
    intro hm
    have hB := (mem_flagI.mp (mem_window.mp hm).1).2.2
    have h1 := h.intB (M - 1) (by omega) (by omega)
    have e : (span S : ℤ) - p - c + (s - (w - c)) = (M - 1) * p + s := by omega
    rw [e, h1] at hB
    omega
  have hτnot : t ∉ lowColsOf S p c := by
    intro hm
    have hA := (mem_flagC.mp (mem_window.mp hm).1).2.2
    have h1 := h.intA 1 (by omega) (by omega)
    have e : p + t = 1 * p + t := by omega
    rw [e, h1] at hA
    omega
  have hact : T.Active := by
    refine ofRef_active ?_ ?_ ?_ ?_
    · intro _; exact ⟨hσnot, by omega, by omega⟩
    · intro hk; exact absurd rfl hk
    · intro _; exact ⟨hτnot, by omega, by omega⟩
    · intro hk; exact absurd hk (by decide)
  have hcN : c ≤ span S := by omega
  have rU : ∀ y, y ∈ Ucap S c → 0 ≤ y ∧ y ≤ c := fun y hy => by
    rcases Finset.mem_insert.mp hy with rfl | hm
    · omega
    · have := Iplus_range hcN hm; omega
  have rC : ∀ y, y ∈ Cplus S c → 0 ≤ y ∧ y ≤ c := fun y hy => by
    have := Cplus_range hcN hy; omega
  have rI : ∀ y, y ∈ Iminus S c → 0 ≤ y ∧ y ≤ c := fun y hy => by
    have := Iminus_range hy; omega
  have rV : ∀ y, y ∈ Vcap S c → 0 ≤ y ∧ y ≤ c := fun y hy => by
    rcases Finset.mem_insert.mp hy with rfl | hm
    · omega
    · have := Cminus_range hm; omega
  have cR : ∀ y, y ∈ T.refRows → 0 ≤ y ∧ y ≤ c := fun y hy => by
    rw [e1] at hy; exact refRowsOf_range hy
  have cC : ∀ y, y ∈ T.refCols → 0 ≤ y ∧ y ≤ c := fun y hy => by
    rw [e2] at hy; exact refColsOf_range hy
  refine ⟨T, hact, rfl, rfl, ?_, ?_, ?_, ?_, e1, e2, e3, e4⟩
  · have hT : T.capRows = insert (s - (w - c)) T.refRows := rfl
    rw [hT]
    ext y
    by_cases hy : 0 ≤ y ∧ y ≤ c
    · rw [h.upper_row hc1 hcw hy.1 hy.2, Finset.mem_insert, e1]
      constructor
      · rintro (rfl | hm)
        · exact Or.inr ⟨heb, rfl⟩
        · exact Or.inl hm
      · rintro (hm | ⟨-, rfl⟩)
        · exact Or.inr hm
        · exact Or.inl rfl
    · constructor
      · intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact absurd ⟨by omega, by omega⟩ hy
        · exact absurd (cR y hm') hy
      · intro hm; exact absurd (rU y hm) hy
  · have hT : T.capCols = T.refCols := rfl
    rw [hT]
    ext y
    by_cases hy : 0 ≤ y ∧ y ≤ c
    · rw [h.upper_col hc1 hcw hy.1 hy.2, e2]
      constructor
      · intro hm; exact ⟨hm, fun hh => by omega⟩
      · intro hm; exact hm.1
    · constructor
      · intro hm; exact absurd (cC y hm) hy
      · intro hm; exact absurd (rC y hm) hy
  · have hT : T.lowCapRows = T.lowRefRows := rfl
    rw [hT, e3]
    ext y
    by_cases hy : 0 ≤ y ∧ y ≤ c
    · rw [h.lower_row hc1 hcw hy.1 hy.2]
      constructor
      · intro hm; exact ⟨hm, fun hh => by omega⟩
      · intro hm; exact hm.1
    · constructor
      · intro hm; exact absurd (lowRowsOf_range hm) hy
      · intro hm; exact absurd (rI y hm) hy
  · have hT : T.lowCapCols = insert t T.lowRefCols := rfl
    rw [hT, e4]
    ext y
    by_cases hy : 0 ≤ y ∧ y ≤ c
    · rw [h.lower_col hc1 hcw hy.1 hy.2, Finset.mem_insert]
      constructor
      · rintro (rfl | hm)
        · exact Or.inr ⟨hea, rfl⟩
        · exact Or.inl hm
      · rintro (hm | ⟨-, rfl⟩)
        · exact Or.inr hm
        · exact Or.inl rfl
    · constructor
      · intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact absurd ⟨by omega, by omega⟩ hy
        · exact absurd (lowColsOf_range hm') hy
      · intro hm; exact absurd (rV y hm) hy

/-- The column-outer template: `σ = t - (w - c)`, `τ = s`. -/
theorem template_col {c : ℤ} (hc1 : 1 ≤ c) (hcw : c ≤ w) (hea : ea = 1) (heb : eb = 1)
    (hcI : refRowsOf S p c \ refColsOf S p c = lowRowsOf S p c \ lowColsOf S p c)
    (hcC : refColsOf S p c \ refRowsOf S p c = lowColsOf S p c \ lowRowsOf S p c)
    (hcard : (refRowsOf S p c).card = (refColsOf S p c).card)
    (hσ : w - t ≤ c) (hτ : s ≤ c) :
    ∃ T : CapTemplate, T.Active ∧ T.c = c ∧ T.kind = .ordinaryColumn ∧
      T.capRows = Ucap S c ∧ T.capCols = Cplus S c ∧
      T.lowCapRows = Iminus S c ∧ T.lowCapCols = Vcap S c ∧
      T.refRows = refRowsOf S p c ∧ T.refCols = refColsOf S p c ∧
      T.lowRefRows = lowRowsOf S p c ∧ T.lowRefCols = lowColsOf S p c := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  have hM2 := h.M_two
  have hM1 : (M - 1) * p = M * p - p := by ring
  have hs := h.s_range
  have ht := h.t_range
  let T := CapTemplate.ofRef c (refRowsOf S p c) (refColsOf S p c)
    (lowRowsOf S p c) (lowColsOf S p c)
    (fun x hx => refRowsOf_range hx) (fun x hx => refColsOf_range hx)
    (fun x hx => lowRowsOf_range hx) hcard hcI hcC
    (t - (w - c)) s .ordinaryColumn
  have e1 : T.refRows = refRowsOf S p c := ofRef_refRows
  have e2 : T.refCols = refColsOf S p c := ofRef_refCols
  have e3 : T.lowRefRows = lowRowsOf S p c := ofRef_lowRefRows
  have e4 : T.lowRefCols = lowColsOf S p c := ofRef_lowRefCols
  have hσin : t - (w - c) ∈ refColsOf S p c := by
    refine mem_window.mpr ⟨?_, by omega, by omega⟩
    refine mem_flagC.mpr ⟨by omega, by omega, ?_⟩
    have h1 := h.intA (M - 1) (by omega) (by omega)
    have e : (span S : ℤ) - p - c + (t - (w - c)) = (M - 1) * p + t := by omega
    rw [e, h1]; exact hea
  have hτin : s ∈ lowRowsOf S p c := by
    refine mem_window.mpr ⟨?_, by omega, by omega⟩
    refine mem_flagI.mpr ⟨by omega, by omega, ?_⟩
    have h1 := h.intB 1 (by omega) (by omega)
    have e : p + s = 1 * p + s := by omega
    rw [e, h1]; exact heb
  have hact : T.Active := by
    refine ofRef_active ?_ ?_ ?_ ?_
    · intro hk; exact absurd hk (by decide)
    · intro _; exact hσin
    · intro hk; exact absurd rfl hk
    · intro _; exact hτin
  have hcN : c ≤ span S := by omega
  have rU : ∀ y, y ∈ Ucap S c → 0 ≤ y ∧ y ≤ c := fun y hy => by
    rcases Finset.mem_insert.mp hy with rfl | hm
    · omega
    · have := Iplus_range hcN hm; omega
  have rC : ∀ y, y ∈ Cplus S c → 0 ≤ y ∧ y ≤ c := fun y hy => by
    have := Cplus_range hcN hy; omega
  have rI : ∀ y, y ∈ Iminus S c → 0 ≤ y ∧ y ≤ c := fun y hy => by
    have := Iminus_range hy; omega
  have rV : ∀ y, y ∈ Vcap S c → 0 ≤ y ∧ y ≤ c := fun y hy => by
    rcases Finset.mem_insert.mp hy with rfl | hm
    · omega
    · have := Cminus_range hm; omega
  refine ⟨T, hact, rfl, rfl, ?_, ?_, ?_, ?_, e1, e2, e3, e4⟩
  · have hT : T.capRows = T.refRows := rfl
    rw [hT, e1]
    ext y
    by_cases hy : 0 ≤ y ∧ y ≤ c
    · rw [h.upper_row hc1 hcw hy.1 hy.2]
      constructor
      · intro hm; exact Or.inl hm
      · rintro (hm | ⟨hh, -⟩)
        · exact hm
        · omega
    · constructor
      · intro hm; exact absurd (refRowsOf_range hm) hy
      · intro hm; exact absurd (rU y hm) hy
  · have hT : T.capCols = T.refCols.erase (t - (w - c)) := rfl
    rw [hT, e2]
    ext y
    by_cases hy : 0 ≤ y ∧ y ≤ c
    · rw [h.upper_col hc1 hcw hy.1 hy.2, Finset.mem_erase]
      constructor
      · rintro ⟨hne, hm⟩; exact ⟨hm, fun hh => hne hh.2⟩
      · rintro ⟨hm, hn⟩; exact ⟨fun hh => hn ⟨hea, hh⟩, hm⟩
    · constructor
      · intro hm; exact absurd (refColsOf_range (Finset.mem_erase.mp hm).2) hy
      · intro hm; exact absurd (rC y hm) hy
  · have hT : T.lowCapRows = T.lowRefRows.erase s := rfl
    rw [hT, e3]
    ext y
    by_cases hy : 0 ≤ y ∧ y ≤ c
    · rw [h.lower_row hc1 hcw hy.1 hy.2, Finset.mem_erase]
      constructor
      · rintro ⟨hne, hm⟩; exact ⟨hm, fun hh => hne hh.2⟩
      · rintro ⟨hm, hn⟩; exact ⟨fun hh => hn ⟨heb, hh⟩, hm⟩
    · constructor
      · intro hm; exact absurd (lowRowsOf_range (Finset.mem_erase.mp hm).2) hy
      · intro hm; exact absurd (rI y hm) hy
  · have hT : T.lowCapCols = T.lowRefCols := rfl
    rw [hT, e4]
    ext y
    by_cases hy : 0 ≤ y ∧ y ≤ c
    · rw [h.lower_col hc1 hcw hy.1 hy.2]
      constructor
      · intro hm; exact Or.inl hm
      · rintro (hm | ⟨hh, -⟩)
        · exact hm
        · omega
    · constructor
      · intro hm; exact absurd (lowColsOf_range hm) hy
      · intro hm; exact absurd (rV y hm) hy

end OrdBits

end SkewRibbonPeriod.Response
