-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/AnchoredTemplate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/AnchoredTemplate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/AnchoredTemplate.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.AnchoredAssembly
import SkewRibbonPeriod.Main.Filter.AnchoredCap
import SkewRibbonPeriod.Main.Filter.ActualInstance

/-!
# The anchor kinds of the actual upper cap

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:local-forcing`: "Every upper anchor case has an explicit correction").

For a `CapTemplate` with top row `c ∈ I₀`, the core rows and columns of the anchored cap are, by
the anchor `σ`:

* a vacancy `σ` (a row of kind `ordinaryRow`, or a vacancy column): the rows `(I₀ ∖ {c}) ∪ {σ}` and
  the columns `C₀` (`capCoreRows_vacancy`, `capCoreCols_vacancy`);
* a core column `σ ∈ C₀` (any kind; in kind `ordinaryRow` the anchor is also a cap row, so a shared
  unit of the cap): the rows `I₀ ∖ {c}` and the columns `C₀ ∖ {σ}` (`capCoreRows_coreColumn`,
  `capCoreCols_coreColumn`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset

namespace CapTemplate

variable {T : CapTemplate}

theorem capCoreRows_vacancy (hc : T.c ∈ T.I₀) (hσI : T.σ ∉ T.I₀) (hσC : T.σ ∉ T.C₀)
    (hσc : T.σ ≠ T.c) (hv : T.kind = .ordinaryRow ∨ T.σ ∈ T.Zref) :
    T.capCoreRows = insert T.σ (T.I₀.erase T.c) := by
  ext x
  simp only [mem_capCoreRows, mem_capRows, mem_unitSet, Finset.mem_insert, Finset.mem_erase]
  have hz := T.zref_vacant x
  by_cases hxσ : x = T.σ
  · subst hxσ
    rcases hv with hk | hz'
    · simp [hk, hσc, hσC]
    · simp [hz', hσc, hσC]
  · constructor
    · rintro ⟨hxc, hr, hnu⟩
      right
      refine ⟨hxc, ?_⟩
      rcases hr with h | h | ⟨-, h⟩
      · exact h
      · exact absurd (Or.inl ⟨h, hxσ⟩) hnu
      · exact absurd h hxσ
    · rintro (h | ⟨hxc, h⟩)
      · exact absurd h hxσ
      · refine ⟨hxc, Or.inl h, ?_⟩
        rintro (⟨hzr, -⟩ | ⟨h', -⟩)
        · exact (hz hzr).2.2.1 h
        · exact hxσ h'

theorem capCoreCols_vacancy (hA : T.ActiveUp) (hσC : T.σ ∉ T.C₀)
    (hv : T.kind = .ordinaryRow ∨ T.σ ∈ T.Zref) : T.capCoreCols = T.C₀ := by
  ext x
  simp only [mem_capCoreCols, mem_capCols, mem_unitSet]
  have hz := T.zref_vacant x
  constructor
  · rintro ⟨⟨hc | hc, hk⟩, hnu⟩
    · exact hc
    · by_cases hxσ : x = T.σ
      · subst hxσ
        rcases hk with hk | hk
        · exact absurd (Finset.mem_union_right _ hc) (hA.sigma_row hk).1
        · exact absurd rfl hk
      · exact absurd (Or.inl ⟨hc, hxσ⟩) hnu
  · intro h
    refine ⟨⟨Or.inl h, ?_⟩, ?_⟩
    · by_cases hk : T.kind = .ordinaryRow
      · exact Or.inl hk
      · right; intro e; subst e; exact hσC h
    · rintro (⟨hzr, -⟩ | ⟨h', -, hC⟩)
      · exact (hz hzr).2.2.2 h
      · exact hσC (h' ▸ hC)

theorem capCoreRows_coreColumn (hσC : T.σ ∈ T.C₀) (hσI : T.σ ∉ T.I₀) :
    T.capCoreRows = T.I₀.erase T.c := by
  ext x
  simp only [mem_capCoreRows, mem_capRows, mem_unitSet, Finset.mem_erase]
  have hz := T.zref_vacant x
  have hσZ : T.σ ∉ T.Zref := fun h => (T.zref_vacant _ h).2.2.2 hσC
  constructor
  · rintro ⟨hxc, hr, hnu⟩
    refine ⟨hxc, ?_⟩
    rcases hr with h | h | ⟨hk', rfl⟩
    · exact h
    · by_cases hxσ : x = T.σ
      · exact absurd (hxσ ▸ h) hσZ
      · exact absurd (Or.inl ⟨h, hxσ⟩) hnu
    · exact absurd (Or.inr ⟨rfl, hk', hσC⟩) hnu
  · rintro ⟨hxc, h⟩
    refine ⟨hxc, Or.inl h, ?_⟩
    rintro (⟨hzr, -⟩ | ⟨rfl, -, -⟩)
    · exact (hz hzr).2.2.1 h
    · exact hσI h

theorem capCoreCols_coreColumn (hσC : T.σ ∈ T.C₀) :
    T.capCoreCols = T.C₀.erase T.σ := by
  ext x
  simp only [mem_capCoreCols, mem_capCols, mem_unitSet, Finset.mem_erase]
  have hz := T.zref_vacant x
  constructor
  · rintro ⟨⟨hc | hc, hk'⟩, hnu⟩
    · rcases hk' with hk' | hk'
      · exact ⟨fun e => hnu (Or.inr ⟨e, hk', hσC⟩), hc⟩
      · exact ⟨hk', hc⟩
    · rcases hk' with hk' | hk'
      · by_cases hxσ : x = T.σ
        · exact absurd (Or.inr ⟨hxσ, hk', hσC⟩) hnu
        · exact absurd (Or.inl ⟨hc, hxσ⟩) hnu
      · exact absurd (Or.inl ⟨hc, hk'⟩) hnu
  · rintro ⟨hxσ, h⟩
    refine ⟨⟨Or.inl h, Or.inr hxσ⟩, ?_⟩
    rintro (⟨hzr, -⟩ | ⟨h', -, -⟩)
    · exact (hz hzr).2.2.2 h
    · exact hxσ h'

end CapTemplate

open CapTemplate in
/-- **The anchor kinds of the actual upper cap.**  Against the highest component of the core
`D`, the rows and columns at or above `b` of the cap setup are those of one of the three anchor
kinds of `TopData.anchored_forcing`. -/
theorem anchor_of_template (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) (Z : Finset ℤ)
    (hIZ : Disjoint T.I₀ Z) (hCZ : Disjoint T.C₀ Z) {m : ℕ} {s : ℤ}
    (D : TopData (coreSetup T Z hIZ hCZ) (Fin m) (lowerField s)) (hg : TopGeom D)
    (hcD : (D.c : ℤ) = T.c) (hbσ : D.b ≤ T.σ) (hσc : T.σ < T.c) :
    ((capSetup T hA hc).I₀.filter (fun i => D.b ≤ i) =
        insert T.σ (((coreSetup T Z hIZ hCZ).I₀.filter (fun i => D.b ≤ i)).erase (D.c : ℤ)) ∧
      T.σ ∉ ((coreSetup T Z hIZ hCZ).I₀.filter (fun i => D.b ≤ i)).erase (D.c : ℤ) ∧
      (capSetup T hA hc).C₀.filter (fun j => D.b ≤ j) =
        (coreSetup T Z hIZ hCZ).C₀.filter (fun j => D.b ≤ j)) ∨
    ((capSetup T hA hc).I₀.filter (fun i => D.b ≤ i) =
        ((coreSetup T Z hIZ hCZ).I₀.filter (fun i => D.b ≤ i)).erase (D.c : ℤ) ∧
      ∃ k₀ : Fin m, (capSetup T hA hc).C₀.filter (fun j => D.b ≤ j) =
        ((coreSetup T Z hIZ hCZ).C₀.filter (fun j => D.b ≤ j)).erase
          ((coreSetup T Z hIZ hCZ).e (D.κ k₀) : ℤ)) ∨
    ((capSetup T hA hc).I₀.filter (fun i => D.b ≤ i) =
        ((coreSetup T Z hIZ hCZ).I₀.filter (fun i => D.b ≤ i)).erase (D.c : ℤ) ∧
      (capSetup T hA hc).C₀.filter (fun j => D.b ≤ j) =
        ((coreSetup T Z hIZ hCZ).C₀.filter (fun j => D.b ≤ j)).erase
          ((coreSetup T Z hIZ hCZ).e D.ibot : ℤ)) := by
  rw [hcD]
  change (T.capCoreRows.filter (fun i => D.b ≤ i)) = _ ∧ _ ∨ _
  have hσI : T.σ ∉ T.I₀ := by
    by_cases hk : T.kind = .ordinaryRow
    · exact fun h => (hA.sigma_row hk).1 (Finset.mem_union_left _ h)
    · rcases Finset.mem_union.mp (hA.sigma_col hk) with h' | h'
      · exact fun h => Finset.disjoint_left.mp T.core_disjoint h h'
      · exact (T.zref_vacant _ h').2.2.1
  by_cases hσC : T.σ ∈ T.C₀
  · right
    have hrows : T.capCoreRows.filter (fun i => D.b ≤ i) =
        (T.I₀.filter (fun i => D.b ≤ i)).erase T.c := by
      rw [capCoreRows_coreColumn hσC hσI, Finset.filter_erase]
    have hcolsσ : T.capCoreCols.filter (fun j => D.b ≤ j) =
        (T.C₀.filter (fun j => D.b ≤ j)).erase T.σ := by
      rw [capCoreCols_coreColumn hσC, Finset.filter_erase]
    have hmem : (T.σ : ℤ) ∈ T.C₀.filter (fun j => D.b ≤ j) :=
      Finset.mem_filter.mpr ⟨hσC, hbσ⟩
    have hmem' := hmem
    change (T.σ : ℤ) ∈ (coreSetup T Z hIZ hCZ).C₀.filter (fun j => D.b ≤ j) at hmem'
    rw [D.cols_hi hg] at hmem'
    rcases Finset.mem_insert.mp hmem' with h | h
    · right
      refine ⟨hrows, ?_⟩
      change T.capCoreCols.filter (fun j => D.b ≤ j) = _
      rw [hcolsσ, h]; rfl
    · left
      obtain ⟨k, -, hk0⟩ := Finset.mem_image.mp h
      refine ⟨hrows, k, ?_⟩
      change T.capCoreCols.filter (fun j => D.b ≤ j) = _
      rw [hcolsσ, ← hk0]; rfl
  · left
    have hv : T.kind = .ordinaryRow ∨ T.σ ∈ T.Zref := by
      by_cases hk : T.kind = .ordinaryRow
      · exact Or.inl hk
      · rcases Finset.mem_union.mp (hA.sigma_col hk) with h' | h'
        · exact absurd h' hσC
        · exact Or.inr h'
    have hrows := capCoreRows_vacancy hc hσI hσC (by omega) hv
    have hcols := capCoreCols_vacancy hA hσC hv
    refine ⟨?_, ?_, ?_⟩
    · rw [hrows, Finset.filter_insert, if_pos hbσ, Finset.filter_erase]; rfl
    · intro h
      exact hσI (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
    · change T.capCoreCols.filter (fun j => D.b ≤ j) = T.C₀.filter (fun j => D.b ≤ j)
      rw [hcols]

end SkewRibbonPeriod.Response
