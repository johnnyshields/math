-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/Windows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/Windows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/Windows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.QReturn
import SkewRibbonPeriod.Main.FilterWindows.EndResponse

/-!
# The return windows from the end-pole filter

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `thm:end-filter`: `A_R ∩ (σ, c] = ∅`, `A_L ∩ [0, τ) = ∅`) read on the
`q`-return lists of `eq:vacancy-template`.

For an actual cap template with both ends present, `end_filter_of_response` says every return
unit outside the cap columns lies at or below `b_R ≤ σ` (upper), and every lower return unit
outside the lower cap rows at or above `τ`.  Given the strict core of each `q`-return pair
(`qReturn_strict`), this reads on the lists:

* `upperCols_window`: an added upper return column lies below `σ`, when `σ` is not an added
  column itself (`σ ∈ C_R → σ ∈ C₊`);
* `lowerRows_window`: an added lower return row lies above `τ`, when `τ ∈ I_L → τ ∈ I₋`.

`endWindows_of_response` is the two statements together on a template with both ends present.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset CapTemplate

/-- The lists of a return pair are the strict core joined to the common units. -/
theorem upperCols_window {R Ccore Z cap : Finset ℤ} {σ b : ℤ} (hR : R = Ccore ∪ Z)
    (hcore : ∀ v ∈ Ccore, v ≠ σ → v ∈ cap) (hσ : σ ∈ R → σ ∈ cap)
    (hf : ∀ z ∈ Z, z ∈ cap ∨ z ≤ b) (hb : b ≤ σ) : ∀ v ∈ R, v ∉ cap → v < σ := by
  intro v hv hvc
  have hne : v ≠ σ := by rintro rfl; exact hvc (hσ hv)
  rw [hR] at hv
  rcases Finset.mem_union.mp hv with h | h
  · exact absurd (hcore v h hne) hvc
  · rcases hf v h with h' | h'
    · exact absurd h' hvc
    · exact lt_of_le_of_ne (le_trans h' hb) hne

/-- The lower mirror of `upperCols_window`. -/
theorem lowerRows_window {R Icore Z cap : Finset ℤ} {τ : ℤ} (hR : R = Icore ∪ Z)
    (hcore : ∀ v ∈ Icore, v ≠ τ → v ∈ cap) (hτ : τ ∈ R → τ ∈ cap)
    (hf : ∀ z ∈ Z, z ∈ cap ∨ τ ≤ z) : ∀ v ∈ R, v ∉ cap → τ < v := by
  intro v hv hvc
  have hne : v ≠ τ := by rintro rfl; exact hvc (hτ hv)
  rw [hR] at hv
  rcases Finset.mem_union.mp hv with h | h
  · exact absurd (hcore v h hne) hvc
  · rcases hf v h with h' | h'
    · exact absurd h' hvc
    · exact lt_of_le_of_ne h' (Ne.symm hne)

/-- With `τ > 0` the bottom column `0` is a core column. -/
theorem zero_mem_C₀ (T : CapTemplate) (hA : T.Active)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u) (hτ : 0 < T.τ) (hτc : T.τ ≤ T.c) :
    (0 : ℤ) ∈ T.C₀ := by
  have hτ0 : 1 ≤ T.hD 0 := T.hD_pos_lower hA hL le_rfl hτ (by omega)
  by_contra hn
  have h2 : T.C₀.filter (fun i => (0 : ℤ) < i) = T.C₀ :=
    Finset.filter_true_of_mem fun i hi => by
      have := (T.core_range i (Finset.mem_union_right _ hi)).1
      have : i ≠ 0 := fun e => hn (e ▸ hi)
      omega
  have h1 := Finset.card_filter_le T.I₀ (fun i => (0 : ℤ) < i)
  unfold CapTemplate.hD at hτ0
  rw [h2] at hτ0
  have := T.core_card
  omega

/-- The lower core rows other than `τ` are lower cap rows. -/
theorem I₀_subset_lowCapRows (T : CapTemplate) {v : ℤ} (hv : v ∈ T.I₀) (hne : v ≠ T.τ) :
    v ∈ T.lowCapRows := by
  unfold CapTemplate.lowCapRows CapTemplate.lowRefRows
  cases hk : T.kind <;> simp [Finset.mem_union, hv, hne]

/-- **The windows from the end-pole filter.**  For an actual cap template with both ends present
whose `q`-return pairs have the strict core `(I₀, C₀)`, the coefficient equation of the
complementary response gives: an added upper return column lies below `σ`, and an added lower
return row lies above `τ`, provided `σ` is not itself an added column and `τ` not an added row. -/
theorem endWindows_of_response (T : CapTemplate) (hA : T.Active)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u) (hcap : T.c ∈ T.capRows)
    (hcols : ∀ y ∈ T.capCols, y < T.c) (hσc : T.σ < T.c) (hτ : 0 < T.τ) (hτc : T.τ ≤ T.c)
    {Rr Cr Rl Cl : Finset ℤ}
    (hrr : ∀ x ∈ Rr, 0 ≤ x ∧ x ≤ T.c) (hcr : ∀ x ∈ Cr, 0 ≤ x ∧ x ≤ T.c)
    (hrl : ∀ x ∈ Rl, 0 ≤ x ∧ x ≤ T.c) (hcl : ∀ x ∈ Cl, 0 ≤ x ∧ x ≤ T.c)
    (s1 : Rr \ Cr = T.I₀) (s2 : Cr \ Rr = T.C₀) (s3 : Rl \ Cl = T.I₀) (s4 : Cl \ Rl = T.C₀)
    (hσs : T.σ ∈ Cr → T.σ ∈ T.capCols) (hτs : T.τ ∈ Rl → T.τ ∈ T.lowCapRows)
    (hresp : ∀ (hIZ : Disjoint T.I₀ (Rr ∩ Cr)) (hCZ : Disjoint T.C₀ (Rr ∩ Cr))
      (hIZ' : Disjoint T.I₀ (Rl ∩ Cl)) (hCZ' : Disjoint T.C₀ (Rl ∩ Cl)),
      ResponseEq T hA (T.top_mem_core hcap hcols hσc) (reflectT_top_mem_core T hA hL hτ hτc)
        (Rr ∩ Cr) (Rl ∩ Cl) hIZ hCZ hIZ' hCZ') :
    (∀ v ∈ Cr, v ∉ T.capCols → v < T.σ) ∧ (∀ v ∈ Rl, v ∉ T.lowCapRows → T.τ < v) := by
  classical
  obtain ⟨hIZ, hCZ⟩ := inter_disjoint_strict (X := Rr) (Y := Cr) ⟨s1, s2⟩
  obtain ⟨hIZ', hCZ'⟩ := inter_disjoint_strict (X := Rl) (Y := Cl) ⟨s3, s4⟩
  have hcI : T.c ∈ T.I₀ := T.top_mem_core hcap hcols hσc
  have h0C : (0 : ℤ) ∈ T.C₀ := zero_mem_C₀ T hA hL hτ hτc
  have hZc : ∀ z ∈ Rr ∩ Cr, z < T.c := fun z hz => by
    have := (hrr z (Finset.mem_inter.mp hz).1).2
    refine lt_of_le_of_ne this fun e => ?_
    exact Finset.disjoint_left.mp hIZ hcI (e ▸ hz)
  have hZpos : ∀ z ∈ Rl ∩ Cl, 0 < z := fun z hz => by
    have := (hrl z (Finset.mem_inter.mp hz).1).1
    refine lt_of_le_of_ne this fun e => ?_
    exact Finset.disjoint_left.mp hCZ' h0C (e ▸ hz)
  obtain ⟨bR, bL, hbR, hbL, f1, f2⟩ := end_filter_of_response T hA hU hL hcap hcols hσc hτ hτc
    (Rr ∩ Cr) (Rl ∩ Cl) hIZ hCZ hZc hIZ' hCZ' hZpos
    (hresp hIZ hCZ hIZ' hCZ')
  have hcR := (return_eq_core_union (X := Rr) (Y := Cr) ⟨s1, s2⟩).2
  have hcL := (return_eq_core_union (X := Rl) (Y := Cl) ⟨s3, s4⟩).1
  constructor
  · refine upperCols_window hcR (fun v hv hne => ?_) hσs (fun z hz => ?_) hbR
    · exact mem_capCols.mpr ⟨Or.inl hv, Or.inr hne⟩
    · have := f1 ⟨z, hz⟩
      change z ∈ T.capCoreCols ∪ T.unitSet ∨ z ≤ bR at this
      rw [← capCols_eq] at this
      exact this
  · refine lowerRows_window hcL (fun v hv hne => I₀_subset_lowCapRows T hv hne) hτs
      (fun z hz => ?_)
    have := f2 ⟨ProjSetup.refl T.c z, Finset.mem_map_of_mem _ hz⟩
    change T.c - z ∈ T.reflectT.capCoreCols ∪ T.reflectT.unitSet ∨ T.c - z ≤ bL at this
    rw [← capCols_eq, reflectT_capCols, ProjSetup.mem_map_refl] at this
    rcases this with h | h
    · left; simpa [ProjSetup.refl_apply] using h
    · right
      have : T.c - z ≤ T.c - T.τ := le_trans h hbL
      omega


/-- The upper window claim from the filter on the units. -/
theorem upperClaim (T : CapTemplate) {Rr Cr : Finset ℤ} (s1 : Rr \ Cr = T.I₀)
    (s2 : Cr \ Rr = T.C₀) (hσs : T.σ ∈ Cr → T.σ ∈ T.capCols)
    (hf : ∃ bR : ℤ, bR ≤ T.σ ∧ ∀ z ∈ Rr ∩ Cr, z ∈ T.capCols ∨ z ≤ bR) :
    ∀ v ∈ Cr, v ∉ T.capCols → v < T.σ := by
  obtain ⟨bR, hb, hf⟩ := hf
  have hcR := (return_eq_core_union (X := Rr) (Y := Cr) ⟨s1, s2⟩).2
  exact upperCols_window hcR (fun v hv hne => mem_capCols.mpr ⟨Or.inl hv, Or.inr hne⟩) hσs hf hb

/-- The lower window claim from the filter on the units. -/
theorem lowerClaim (T : CapTemplate) {Rl Cl : Finset ℤ} (s3 : Rl \ Cl = T.I₀)
    (s4 : Cl \ Rl = T.C₀) (hτs : T.τ ∈ Rl → T.τ ∈ T.lowCapRows)
    (hf : ∃ bL : ℤ, bL ≤ T.c - T.τ ∧ ∀ z ∈ Rl ∩ Cl, z ∈ T.lowCapRows ∨ T.c - z ≤ bL) :
    ∀ v ∈ Rl, v ∉ T.lowCapRows → T.τ < v := by
  obtain ⟨bL, hb, hf⟩ := hf
  have hcL := (return_eq_core_union (X := Rl) (Y := Cl) ⟨s3, s4⟩).1
  refine lowerRows_window hcL (fun v hv hne => I₀_subset_lowCapRows T hv hne) hτs
    (fun z hz => ?_)
  rcases hf z hz with h | h
  · exact Or.inl h
  · right; omega

/-- **The windows of an actual cap template, at every end configuration.**  The two window
claims hold when `σ` is not an added upper column and `τ` not an added lower row, given the
coefficient equation of the complementary response for the ends present: both when `σ < c` and
`0 < τ`, the upper end alone when `τ = 0`, the lower end alone when `σ = c`, and no equation when
both ends are absent. -/
theorem endWindows (T : CapTemplate) (hA : T.Active)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u) (hcap : T.c ∈ T.capRows)
    (hcols : ∀ y ∈ T.capCols, y < T.c) (hσc : T.σ ≤ T.c) (hτ0 : 0 ≤ T.τ) (hτc : T.τ ≤ T.c)
    {Rr Cr Rl Cl : Finset ℤ}
    (hrr : ∀ x ∈ Rr, 0 ≤ x ∧ x ≤ T.c) (hcr : ∀ x ∈ Cr, 0 ≤ x ∧ x ≤ T.c)
    (hrl : ∀ x ∈ Rl, 0 ≤ x ∧ x ≤ T.c) (hcl : ∀ x ∈ Cl, 0 ≤ x ∧ x ≤ T.c)
    (s1 : Rr \ Cr = T.I₀) (s2 : Cr \ Rr = T.C₀) (s3 : Rl \ Cl = T.I₀) (s4 : Cl \ Rl = T.C₀)
    (hσs : T.σ ∈ Cr → T.σ ∈ T.capCols) (hτs : T.τ ∈ Rl → T.τ ∈ T.lowCapRows)
    (hboth : ∀ (h1 : T.σ < T.c) (h2 : 0 < T.τ)
      (hIZ : Disjoint T.I₀ (Rr ∩ Cr)) (hCZ : Disjoint T.C₀ (Rr ∩ Cr))
      (hIZ' : Disjoint T.I₀ (Rl ∩ Cl)) (hCZ' : Disjoint T.C₀ (Rl ∩ Cl)),
      ResponseEq T hA (T.top_mem_core hcap hcols h1) (reflectT_top_mem_core T hA hL h2 hτc)
        (Rr ∩ Cr) (Rl ∩ Cl) hIZ hCZ hIZ' hCZ')
    (hup : ∀ (h1 : T.σ < T.c), T.τ = 0 →
      ∀ (hIZ : Disjoint T.I₀ (Rr ∩ Cr)) (hCZ : Disjoint T.C₀ (Rr ∩ Cr)),
      ResponseEqUpper T hA (T.top_mem_core hcap hcols h1) (Rr ∩ Cr) hIZ hCZ)
    (hlo : T.σ = T.c → ∀ (h2 : 0 < T.τ)
      (hIZ' : Disjoint T.I₀ (Rl ∩ Cl)) (hCZ' : Disjoint T.C₀ (Rl ∩ Cl)),
      ResponseEqLower T hA (reflectT_top_mem_core T hA hL h2 hτc) (Rl ∩ Cl) hIZ' hCZ') :
    (∀ v ∈ Cr, v ∉ T.capCols → v < T.σ) ∧ (∀ v ∈ Rl, v ∉ T.lowCapRows → T.τ < v) := by
  classical
  obtain ⟨hIZ, hCZ⟩ := inter_disjoint_strict (X := Rr) (Y := Cr) ⟨s1, s2⟩
  obtain ⟨hIZ', hCZ'⟩ := inter_disjoint_strict (X := Rl) (Y := Cl) ⟨s3, s4⟩
  -- the degenerate filters
  have degU : T.σ = T.c → ∃ bR : ℤ, bR ≤ T.σ ∧ ∀ z ∈ Rr ∩ Cr, z ∈ T.capCols ∨ z ≤ bR :=
    fun h => ⟨T.c, h ▸ le_rfl, fun z hz => Or.inr (hrr z (Finset.mem_inter.mp hz).1).2⟩
  have degL : T.τ = 0 → ∃ bL : ℤ, bL ≤ T.c - T.τ ∧
      ∀ z ∈ Rl ∩ Cl, z ∈ T.lowCapRows ∨ T.c - z ≤ bL :=
    fun h => ⟨T.c, by omega, fun z hz => Or.inr (by
      have := (hrl z (Finset.mem_inter.mp hz).1).1; omega)⟩
  -- the filters on the units from the equations
  have fU : ∀ (h1 : T.σ < T.c), (∃ bR : ℤ, bR ≤ T.σ ∧ ∀ z : (coreSetup T (Rr ∩ Cr) hIZ hCZ).Z,
      (z : ℤ) ∈ (capSetup T hA.up (T.top_mem_core hcap hcols h1)).C₀ ∪
        (capSetup T hA.up (T.top_mem_core hcap hcols h1)).Z ∨ (z : ℤ) ≤ bR) →
      ∃ bR : ℤ, bR ≤ T.σ ∧ ∀ z ∈ Rr ∩ Cr, z ∈ T.capCols ∨ z ≤ bR := by
    intro h1 ⟨bR, hb, f⟩
    refine ⟨bR, hb, fun z hz => ?_⟩
    have := f ⟨z, hz⟩
    change z ∈ T.capCoreCols ∪ T.unitSet ∨ z ≤ bR at this
    rw [← capCols_eq] at this
    exact this
  have fL : ∀ (h2 : 0 < T.τ), (∃ bL : ℤ, bL ≤ T.c - T.τ ∧
      ∀ z : (coreSetup T.reflectT ((Rl ∩ Cl).map (ProjSetup.refl T.c))
              (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).Z,
        (z : ℤ) ∈ (capSetup T.reflectT (T.reflectT_activeUp hA)
            (reflectT_top_mem_core T hA hL h2 hτc)).C₀ ∪
          (capSetup T.reflectT (T.reflectT_activeUp hA)
            (reflectT_top_mem_core T hA hL h2 hτc)).Z ∨ (z : ℤ) ≤ bL) →
      ∃ bL : ℤ, bL ≤ T.c - T.τ ∧ ∀ z ∈ Rl ∩ Cl, z ∈ T.lowCapRows ∨ T.c - z ≤ bL := by
    intro h2 ⟨bL, hb, f⟩
    refine ⟨bL, hb, fun z hz => ?_⟩
    have := f ⟨ProjSetup.refl T.c z, Finset.mem_map_of_mem _ hz⟩
    change T.c - z ∈ T.reflectT.capCoreCols ∪ T.reflectT.unitSet ∨ T.c - z ≤ bL at this
    rw [← capCols_eq, reflectT_capCols, ProjSetup.mem_map_refl] at this
    rcases this with h | h
    · left; simpa [ProjSetup.refl_apply] using h
    · exact Or.inr h
  have hcI : ∀ h1 : T.σ < T.c, T.c ∈ T.I₀ := fun h1 => T.top_mem_core hcap hcols h1
  have hZc : ∀ z ∈ Rr ∩ Cr, T.σ < T.c → z < T.c := fun z hz h1 => by
    refine lt_of_le_of_ne (hrr z (Finset.mem_inter.mp hz).1).2 fun e => ?_
    exact Finset.disjoint_left.mp hIZ (hcI h1) (e ▸ hz)
  have hZpos : ∀ z ∈ Rl ∩ Cl, 0 < T.τ → 0 < z := fun z hz h2 => by
    refine lt_of_le_of_ne (hrl z (Finset.mem_inter.mp hz).1).1 fun e => ?_
    exact Finset.disjoint_left.mp hCZ' (zero_mem_C₀ T hA hL h2 hτc) (e ▸ hz)
  rcases lt_or_eq_of_le hσc with h1 | h1 <;> rcases lt_or_eq_of_le hτ0 with h2 | h2
  · -- both ends present
    obtain ⟨bR, bL, hbR, hbL, f1, f2⟩ := end_filter_of_response T hA hU hL hcap hcols h1 h2 hτc
      (Rr ∩ Cr) (Rl ∩ Cl) hIZ hCZ (fun z hz => hZc z hz h1) hIZ' hCZ' (fun z hz => hZpos z hz h2)
      (hboth h1 h2 hIZ hCZ hIZ' hCZ')
    exact ⟨upperClaim T s1 s2 hσs (fU h1 ⟨bR, hbR, f1⟩),
      lowerClaim T s3 s4 hτs (fL h2 ⟨bL, hbL, f2⟩)⟩
  · -- the lower end is absent
    have hτ' : T.τ = 0 := h2.symm
    obtain ⟨bR, hbR, f1⟩ := end_filter_of_response_upper T hA hU hcap hcols h1 (Rr ∩ Cr) hIZ hCZ
      (fun z hz => hZc z hz h1) (hup h1 hτ' hIZ hCZ)
    exact ⟨upperClaim T s1 s2 hσs (fU h1 ⟨bR, hbR, f1⟩), lowerClaim T s3 s4 hτs (degL hτ')⟩
  · -- the upper end is absent
    obtain ⟨bL, hbL, f2⟩ := end_filter_of_response_lower T hA hL h2 hτc (Rl ∩ Cl) hIZ' hCZ'
      (fun z hz => hZpos z hz h2) (hlo h1 h2 hIZ' hCZ')
    exact ⟨upperClaim T s1 s2 hσs (degU h1), lowerClaim T s3 s4 hτs (fL h2 ⟨bL, hbL, f2⟩)⟩
  · exact ⟨upperClaim T s1 s2 hσs (degU h1), lowerClaim T s3 s4 hτs (degL h2.symm)⟩

end SkewRibbonPeriod.Response
