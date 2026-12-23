-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/TemplateD.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/TemplateD.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/TemplateD.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Producers.CapBitsD
import SkewRibbonPeriod.Response.Producers.TemplateA

/-!
# The cap template of a mixed-(d) composite with a line outer

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `eq:ordinary-references`'s mixed-(d) frame, `eq:vacancy-template`).

For a row outer (`e = 0`) the active indices are `σ = s - (w - c)`, `τ = t`; for a column outer
(`e = 1`) they are `σ = t - (w - c)`, `τ = s`.  The template is the template of the `p`-translate
window, of kind `mixed`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing

namespace MixBits

variable {S : Diagram} {p w t s M e : ℤ} (h : MixBits S p w t s M e)

include h

/-- The mixed-(d) template, for a row (`e = 0`) or a column (`e = 1`) outer. -/
theorem template {c σ τ : ℤ} (hc1 : 1 ≤ c) (hcw : c ≤ w)
    (hσ0 : e = 0 → σ = s - (w - c)) (hσ1 : e = 1 → σ = t - (w - c))
    (hτ0 : e = 0 → τ = t) (hτ1 : e = 1 → τ = s)
    (hcI : refRowsOf S p c \ refColsOf S p c = lowRowsOf S p c \ lowColsOf S p c)
    (hcC : refColsOf S p c \ refRowsOf S p c = lowColsOf S p c \ lowRowsOf S p c)
    (hcard : (refRowsOf S p c).card = (refColsOf S p c).card)
    (hσr : e = 0 → w - s ≤ c) (hτr : e = 0 → t ≤ c) (hσr' : e = 1 → w - t ≤ c)
    (hτr' : e = 1 → s ≤ c) :
    ∃ T : CapTemplate, T.Active ∧ T.c = c ∧ T.kind = .mixed ∧ T.σ = σ ∧ T.τ = τ ∧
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
  have hb := h.e_bit
  let T := CapTemplate.ofRef c (refRowsOf S p c) (refColsOf S p c)
    (lowRowsOf S p c) (lowColsOf S p c)
    (fun x hx => refRowsOf_range hx) (fun x hx => refColsOf_range hx)
    (fun x hx => lowRowsOf_range hx) hcard hcI hcC σ τ .mixed
  have e1 : T.refRows = refRowsOf S p c := ofRef_refRows
  have e2 : T.refCols = refColsOf S p c := ofRef_refCols
  have e3 : T.lowRefRows = lowRowsOf S p c := ofRef_lowRefRows
  have e4 : T.lowRefCols = lowColsOf S p c := ofRef_lowRefCols
  have hσin : σ ∈ refColsOf S p c := by
    rcases hb with hb | hb
    · have hσ := hσ0 hb
      have := hσr hb
      refine mem_window.mpr ⟨?_, by omega, by omega⟩
      refine mem_flagC.mpr ⟨by omega, by omega, ?_⟩
      have h1 := h.intAs (M - 1) (by omega) (by omega)
      have e : (span S : ℤ) - p - c + σ = (M - 1) * p + s := by omega
      rw [e, h1]; omega
    · have hσ := hσ1 hb
      have := hσr' hb
      refine mem_window.mpr ⟨?_, by omega, by omega⟩
      refine mem_flagC.mpr ⟨by omega, by omega, ?_⟩
      have h1 := h.intAt (M - 1) (by omega) (by omega)
      have e : (span S : ℤ) - p - c + σ = (M - 1) * p + t := by omega
      rw [e, h1]; omega
  have hσrange : 0 ≤ σ ∧ σ ≤ c := refColsOf_range hσin
  have hτnot : τ ∉ lowColsOf S p c := by
    intro hm
    have hA := (mem_flagC.mp (mem_window.mp hm).1).2.2
    rcases hb with hb | hb
    · have hτ := hτ0 hb
      have h1 := h.intAt 1 (by omega) (by omega)
      have e' : p + τ = 1 * p + t := by omega
      rw [e', h1] at hA
      omega
    · have hτ := hτ1 hb
      have h1 := h.intAs 1 (by omega) (by omega)
      have e' : p + τ = 1 * p + s := by omega
      rw [e', h1] at hA
      omega
  have hτrange : 0 ≤ τ ∧ τ ≤ c := by
    rcases hb with hb | hb
    · have := hτ0 hb; have := hτr hb; omega
    · have := hτ1 hb; have := hτr' hb; omega
  have hact : T.Active := by
    refine ofRef_active ?_ ?_ ?_ ?_
    · intro hk; exact absurd hk (by decide)
    · intro _; exact hσin
    · intro _; exact ⟨hτnot, hτrange.1, hτrange.2⟩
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
  refine ⟨T, hact, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, e1, e2, e3, e4⟩
  · have hT : T.capRows = T.refRows := rfl
    rw [hT, e1]
    ext y
    by_cases hy : 0 ≤ y ∧ y ≤ c
    · rw [h.upper_row hc1 hcw hy.1 hy.2]
      exact Iff.rfl
    · constructor
      · intro hm; exact absurd (refRowsOf_range hm) hy
      · intro hm; exact absurd (rU y hm) hy
  · have hT : T.capCols = T.refCols.erase σ := rfl
    rw [hT, e2]
    ext y
    by_cases hy : 0 ≤ y ∧ y ≤ c
    · rw [h.upper_col hc1 hcw hy.1 hy.2, Finset.mem_erase]
      rcases hb with hb | hb
      · have hσ := hσ0 hb
        constructor
        · rintro ⟨hne, hm⟩
          exact ⟨hm, fun hh => by omega, fun hh => hne (by omega)⟩
        · rintro ⟨hm, -, hn⟩
          exact ⟨fun hh => hn ⟨hb, by omega⟩, hm⟩
      · have hσ := hσ1 hb
        constructor
        · rintro ⟨hne, hm⟩
          exact ⟨hm, fun hh => hne (by omega), fun hh => by omega⟩
        · rintro ⟨hm, hn, -⟩
          exact ⟨fun hh => hn ⟨hb, by omega⟩, hm⟩
    · constructor
      · intro hm; exact absurd (refColsOf_range (Finset.mem_erase.mp hm).2) hy
      · intro hm; exact absurd (rC y hm) hy
  · have hT : T.lowCapRows = T.lowRefRows := rfl
    rw [hT, e3]
    ext y
    by_cases hy : 0 ≤ y ∧ y ≤ c
    · rw [h.lower_row hc1 hcw hy.1 hy.2]; rfl
    · constructor
      · intro hm; exact absurd (lowRowsOf_range hm) hy
      · intro hm; exact absurd (rI y hm) hy
  · have hT : T.lowCapCols = insert τ T.lowRefCols := rfl
    rw [hT, e4]
    ext y
    by_cases hy : 0 ≤ y ∧ y ≤ c
    · rw [h.lower_col hc1 hcw hy.1 hy.2, Finset.mem_insert]
      rcases hb with hb | hb
      · have hτ := hτ0 hb
        constructor
        · rintro (hy' | hm)
          · exact Or.inr (Or.inl ⟨hb, by omega⟩)
          · exact Or.inl hm
        · rintro (hm | ⟨-, hy'⟩ | ⟨hh, -⟩)
          · exact Or.inr hm
          · exact Or.inl (by omega)
          · omega
      · have hτ := hτ1 hb
        constructor
        · rintro (hy' | hm)
          · exact Or.inr (Or.inr ⟨hb, by omega⟩)
          · exact Or.inl hm
        · rintro (hm | ⟨hh, -⟩ | ⟨-, hy'⟩)
          · exact Or.inr hm
          · omega
          · exact Or.inl (by omega)
    · constructor
      · intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact absurd hτrange hy
        · exact absurd (lowColsOf_range hm') hy
      · intro hm; exact absurd (rV y hm) hy

end MixBits

end SkewRibbonPeriod.Response
