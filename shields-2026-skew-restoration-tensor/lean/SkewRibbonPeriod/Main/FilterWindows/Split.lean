-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/Split.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/Split.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/Split.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.Windows

/-!
# The ordinary-state windows of an actual cap template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, `tab:cap-signs` and the proof of `thm:scalar-synchronization`: "the end-pole
filter excludes added upper return units above `σ` and added lower return units below `τ`").

`ordWindows_of_template` is the state-`00` window filter `OrdWindows F q r σ τ` of `CapFilter`
on a source `F`, from an actual cap template whose cap lists are those of `F` and whose reference
lists are the `p`-translate bands: the `q`-return pairs have the strict core of the template
(`qReturn_strict`), and the coefficient equation of the complementary response for the ends present
(`ResponseEq`, `ResponseEqUpper`, `ResponseEqLower`) gives both window claims
(`endWindows`), provided `σ` is not an added upper column and `τ` not an added lower row of the
`q`-returns (the Boolean values `e_R = e_L = 0`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response

/-- **The state-`00` windows of an actual cap template.** -/
theorem ordWindows_of_template {S : Diagram} (hS : IsConnectedSkew S) {g r L A B : ℕ}
    (hP : HasPHeights S g r) (hspan : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hBA : B < A) (hAL : 2 * A ≤ L) (hB : 1 ≤ B)
    {T : CapTemplate} (hA : T.Active) (hc : T.c = r)
    (h1 : T.capRows = Ucap S r) (h2 : T.capCols = Cplus S r)
    (h3 : T.lowCapRows = Iminus S r) (h4 : T.lowCapCols = Vcap S r)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u)
    (hcap : T.c ∈ T.capRows) (hcols : ∀ y ∈ T.capCols, y < T.c)
    (e1 : T.refRows = refRowsOf S ((A * g : ℕ) : ℤ) r)
    (e2 : T.refCols = refColsOf S ((A * g : ℕ) : ℤ) r)
    (e3 : T.lowRefRows = lowRowsOf S ((A * g : ℕ) : ℤ) r)
    (e4 : T.lowRefCols = lowColsOf S ((A * g : ℕ) : ℤ) r)
    {σ τ : ℤ} (hσ : T.σ = σ) (hτ : T.τ = τ) (hσc : σ ≤ r) (hτ0 : 0 ≤ τ) (hτc : τ ≤ r)
    (hσs : σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r)
    (hτs : τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r)
    (hboth : ∀ (h1' : T.σ < T.c) (h2' : 0 < T.τ)
      (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
      (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
      (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
      (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)),
      ResponseEq T hA (T.top_mem_core hcap hcols h1')
        (reflectT_top_mem_core T hA hL h2' (by rw [hc]; omega))
        (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
        (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)
        hIZ hCZ hIZ' hCZ')
    (hup : ∀ (h1' : T.σ < T.c), T.τ = 0 →
      ∀ (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
        (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)),
      ResponseEqUpper T hA (T.top_mem_core hcap hcols h1')
        (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ)
    (hlo : T.σ = T.c → ∀ (h2' : 0 < T.τ)
      (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
      (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)),
      ResponseEqLower T hA (reflectT_top_mem_core T hA hL h2' (by rw [hc]; omega))
        (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r) hIZ' hCZ') :
    OrdWindows S (B * g) r σ τ := by
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hS hP hspan hr0 hrg hBA hAL hB hc e1 e2 e3 e4
  have hrg' : ∀ x ∈ refRowsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact refRowsOf_range hx
  have hcg' : ∀ x ∈ refColsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact refColsOf_range hx
  have hrl' : ∀ x ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact lowRowsOf_range hx
  have hcl' : ∀ x ∈ lowColsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact lowColsOf_range hx
  have := endWindows T hA hU hL hcap hcols (by rw [hσ, hc]; exact hσc) (by rw [hτ]; exact hτ0)
    (by rw [hτ, hc]; exact hτc) hrg' hcg' hrl' hcl' a1 a2 a3 a4
    (by rw [hσ, h2]; exact hσs) (by rw [hτ, h3]; exact hτs) hboth hup hlo
  rw [hσ, hτ, h2, h3] at this
  exact ⟨this.2, this.1⟩

end SkewRibbonPeriod
