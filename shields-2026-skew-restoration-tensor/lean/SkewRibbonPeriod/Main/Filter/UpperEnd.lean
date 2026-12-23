-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/UpperEnd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/UpperEnd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/UpperEnd.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.AnchoredTemplate
import SkewRibbonPeriod.Main.Filter.EndAll

/-!
# The upper end data of the actual cap, in the hypotheses of `end_filter_all`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `lem:local-forcing`, `eq:cap-pole-regular`,
`eq:end-pole-expansion`).

For a `CapTemplate` whose upper cap is connected with `σ < c`, the highest component `D` of the core
(`upper_topData`) and the forcing `G_u = [u ∉ cap columns] G_u` of the anchored cap vector
(`anchored_capVector_limit`, `upper_first_response_gen`) satisfy, on the discrepancy set
`A = {u unit, u ∉ cap columns, u > b}`, the hypotheses of `end_filter_all`:

* `G_u f_u = 0` off `A` (a unit below `b` has `f_u = 0`; a cap column has no forcing);
* `G_u = g_u - F_D U_u` on `A`, with `g_u`, `U_u` in the lower field.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset

/-- The forcing of the cap setup `P` on a return unit: zero on the cap columns, `G_u` elsewhere. -/
noncomputable def capCut (P : ProjSetup) (c : ℤ) (u : ℤ) : LamK :=
  if u ∈ P.C₀ ∪ P.Z then 0 else P.capG c u

namespace TopData

variable {S : ProjSetup} {m : ℕ} {s : ℤ} (D : TopData S (Fin m) (lowerField s))

/-- A unit below `b` has no fresh value on the highest component. -/
theorem compF_eq_zero_of_lt (hg : TopGeom D) {z : S.Z} (hz : (z : ℤ) < D.b) :
    S.compF D.ρ D.κ (ibot := D.ibot) z = 0 := by
  unfold ProjSetup.compF LocalForcing.freshF
  have hb := hg.e_ibot
  have h0 : S.compM D.κ (z : ℤ) = 0 := by
    funext k
    unfold ProjSetup.compM
    have := hg.κ_gt k
    exact ProjSetup.hK_of_nonpos (by omega)
  rw [h0, zero_dotProduct, sub_zero]
  exact ProjSetup.hK_of_nonpos (by omega)

end TopData

/-- The upper end data of the actual cap: over the highest component `D` of the core, the forcing
`capCut` of the anchored cap vector satisfies, on `A = {u ∉ cap columns, u > b}`, the hypotheses of
`end_filter_all`. -/
def UpperEndData (T : CapTemplate) (hA : T.ActiveUp)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hcap : T.c ∈ T.capRows)
    (hcols : ∀ y ∈ T.capCols, y < T.c) (hσc : T.σ < T.c) (Z : Finset ℤ)
    (hIZ : Disjoint T.I₀ Z) (hCZ : Disjoint T.C₀ Z) (hZc : ∀ z ∈ Z, z < T.c) : Prop :=
    ∃ (m : ℕ) (s : ℤ) (D : TopData (coreSetup T Z hIZ hCZ) (Fin m) (lowerField s)),
      TopGeom D ∧ 0 < s ∧ (D.c : ℤ) = T.c ∧ D.b ≤ T.σ ∧
      (D.c : ℤ) - (coreSetup T Z hIZ hCZ).e D.ibot = s ∧
      ∃ U : (coreSetup T Z hIZ hCZ).Z → LamK,
        let hc : T.c ∈ T.I₀ := T.top_mem_core hcap hcols hσc
        let P := capSetup T hA hc
        let S := coreSetup T Z hIZ hCZ
        let A : Finset S.Z := Finset.univ.filter
          (fun z : S.Z => (z : ℤ) ∉ P.C₀ ∪ P.Z ∧ D.b < (z : ℤ))
        (∀ z ∉ A, capCut P T.c z * S.compF D.ρ D.κ (ibot := D.ibot) z = 0) ∧
        (∀ z ∈ A, capCut P T.c z = D.gForce z -
          LocalForcing.localFD (S.compK D.ρ D.κ) (S.compA0 D.κ D.c) (S.compB D.ρ D.ibot)
            (S.A D.c D.ibot) * U z) ∧
        (∀ z ∈ A, D.gForce z ∈ lowerField s) ∧ (∀ z ∈ A, U z ∈ lowerField s)

/-- **The upper end data of the actual cap.** -/
theorem upper_end_data (T : CapTemplate) (hA : T.ActiveUp)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hcap : T.c ∈ T.capRows)
    (hcols : ∀ y ∈ T.capCols, y < T.c) (hσc : T.σ < T.c) (Z : Finset ℤ)
    (hIZ : Disjoint T.I₀ Z) (hCZ : Disjoint T.C₀ Z) (hZc : ∀ z ∈ Z, z < T.c) :
    UpperEndData T hA hU hcap hcols hσc Z hIZ hCZ hZc := by
  unfold UpperEndData
  obtain ⟨b, ibot, m, c, D, hcT, hb0, hbσ, h1, h2, h3, h4, hg⟩ :=
    upper_topData T hA hU hcap hcols hσc Z hIZ hCZ hZc
  have hc : T.c ∈ T.I₀ := T.top_mem_core hcap hcols hσc
  have hcD : (D.c : ℤ) = T.c := by rw [h1]; exact hcT
  have hR : (D.c : ℤ) - (coreSetup T Z hIZ hCZ).e D.ibot =
      (c : ℤ) - (coreSetup T Z hIZ hCZ).e ibot := by rw [h1, h2]
  have hdet := capSetup_det_ne_zero T hA hc hU
  have hanch := anchor_of_template T hA hc Z hIZ hCZ D hg hcD (by rw [h3]; exact hbσ) hσc
  refine ⟨m, _, D, hg, h4, hcD, by rw [h3]; exact hbσ, hR, ?_⟩
  -- the lower-field data
  classical
  let S := coreSetup T Z hIZ hCZ
  let P := capSetup T hA hc
  have hex : ∀ z : S.Z, D.b < (z : ℤ) → ∃ U ∈ lowerField ((c : ℤ) - S.e ibot),
      P.capG T.c z = D.gForce z - (D.top - D.ω) * U := fun z hz => by
    obtain ⟨U, hUm, hUe⟩ := D.anchored_forcing hg h4 hR P hdet T.σ (by rw [hcD]; exact hσc)
      hanch hz
    exact ⟨U, hUm, by rw [← hcD]; exact hUe⟩
  refine ⟨fun z => if h : D.b < (z : ℤ) then Classical.choose (hex z h) else 0, ?_⟩
  have hUc : ∀ z : S.Z, ∀ h : D.b < (z : ℤ), (Classical.choose (hex z h)) ∈
      lowerField ((c : ℤ) - S.e ibot) ∧
      P.capG T.c z = D.gForce z - (D.top - D.ω) * Classical.choose (hex z h) :=
    fun z h => Classical.choose_spec (hex z h)
  intro hc' P' S' A'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hin : (z : ℤ) ∈ P'.C₀ ∪ P'.Z
    · simp [capCut, hin]
    · have hnb : ¬ D.b < (z : ℤ) := fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, h⟩)
      have hne : (z : ℤ) ≠ D.b := fun h => by
        have hb : (S.e D.ibot : ℤ) = D.b := hg.e_ibot
        exact Finset.disjoint_left.mp S.hCZ (h ▸ hb ▸ (S.e D.ibot).2) z.2
      rw [D.compF_eq_zero_of_lt hg (by omega), mul_zero]
  · intro z hz
    have hz' := Finset.mem_filter.mp hz
    have hbz := hz'.2.2
    simp only [capCut, if_neg hz'.2.1, dif_pos hbz]
    exact (hUc z hbz).2
  · intro z hz
    exact D.gForce_mem hg hR (Finset.mem_filter.mp hz).2.2
  · intro z hz
    have hbz := (Finset.mem_filter.mp hz).2.2
    simp only [dif_pos hbz]
    exact (hUc z hbz).1

end SkewRibbonPeriod.Response
