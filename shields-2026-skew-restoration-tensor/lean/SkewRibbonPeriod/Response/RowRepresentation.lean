-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/RowRepresentation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/RowRepresentation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/RowRepresentation.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.CapInstance

/-!
# The exact row representation of the return projection

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, the case `e_R = 1`: "exact full row representation
gives `x_R - l = -∑ ℓ_u φ_u^{B_R}`").

If the residual `v` of a cap vector `ℓ` supported on rows `U ⊇ I₀ ∪ Z` is projected onto the rows
`I₀ ∪ Z` of a return setup, the projection `y` equals `ℓ` on those rows plus
`∑_{u ∈ U ∖ rows} ℓ_u ρ_u`, where `ρ_u` is the projection of the row `h_{u-j}` itself.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open HahnSeries

namespace ProjSetup

variable (S : ProjSetup)

theorem row_representation (hdet : S.A.det ≠ 0) (U : Finset ℤ) (hU : S.I₀ ∪ S.Z ⊆ U)
    (ℓ v : ℤ → HahnSeries ℤ LamK)
    (hv : ∀ j ∈ S.C₀ ∪ S.Z, v j = ∑ i ∈ U, ℓ i * hnu (i - j))
    {y : ℤ → HahnSeries ℤ LamK} (hy : S.IsProj v y) :
    ∃ ρ : ℤ → ℤ → HahnSeries ℤ LamK,
      (∀ u, S.IsProj (fun j => hnu (u - j)) (ρ u)) ∧
      ∀ i ∈ S.I₀ ∪ S.Z, y i = ℓ i + ∑ u ∈ U \ (S.I₀ ∪ S.Z), ℓ u * ρ u i := by
  classical
  have hex : ∀ u, ∃ r : ℤ → HahnSeries ℤ LamK, S.IsProj (fun j => hnu (u - j)) r := fun u => by
    obtain ⟨r, T, hr, -⟩ := S.proj_exists hdet (fun j => hnu (u - j))
    exact ⟨r, hr⟩
  choose ρ hρ using hex
  refine ⟨ρ, hρ, ?_⟩
  set rows := S.I₀ ∪ S.Z with hrows
  let y' : ℤ → HahnSeries ℤ LamK := fun i =>
    if i ∈ rows then ℓ i + ∑ u ∈ U \ rows, ℓ u * ρ u i else 0
  have hy' : S.IsProj v y' := by
    refine ⟨fun i hi => if_neg hi, fun j hj => ?_⟩
    have e : ∑ i ∈ rows, y' i * hnu (i - j)
        = ∑ i ∈ rows, ℓ i * hnu (i - j)
          + ∑ u ∈ U \ rows, ℓ u * ∑ i ∈ rows, ρ u i * hnu (i - j) := by
      have h1 : ∀ i ∈ rows, y' i * hnu (i - j)
          = ℓ i * hnu (i - j) + ∑ u ∈ U \ rows, ℓ u * (ρ u i * hnu (i - j)) := by
        intro i hi
        simp only [y', if_pos hi, add_mul, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    rw [e, hv j hj]
    have hp : ∀ u ∈ U \ rows, ∑ i ∈ rows, ρ u i * hnu (i - j) = hnu (u - j) :=
      fun u _ => (hρ u).2 j hj
    have h2 : ∑ u ∈ U \ rows, ℓ u * ∑ i ∈ rows, ρ u i * hnu (i - j)
        = ∑ u ∈ U \ rows, ℓ u * hnu (u - j) :=
      Finset.sum_congr rfl fun u hu => by rw [hp u hu]
    rw [h2]
    rw [← Finset.sum_sdiff hU]
    ring
  obtain ⟨y0, T, hp0, hu0, -⟩ := S.proj_exists hdet v
  have h1 : y = y0 := hu0 y hy
  have h2 : y' = y0 := hu0 y' hy'
  intro i hi
  have : y i = y' i := by rw [h1, h2]
  rw [this]
  simp [y', hi]

/-- The limit of the projection of a constant right-hand side on a core row. -/
noncomputable def limA (a : ℤ → LamK) (i : ℤ) : LamK :=
  if h : i ∈ S.I₀ then ∑ k : S.I₀, a (S.e k) * S.A⁻¹ k ⟨i, h⟩ else 0

/-- The projection of a constant right-hand side `cK ∘ a` is `O(ν⁻¹)` on the units and tends to
`∑_k a(e k) (A⁻¹)_{k i}` on the core row `i`. -/
theorem proj_const_limit (hdet : S.A.det ≠ 0) (a : ℤ → LamK) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj (fun j => cK (a j)) y ∧
      (∀ y', S.IsProj (fun j => cK (a j)) y' → y' = y) ∧
      ∀ i ∈ S.I₀ ∪ S.Z, Small 1 (y i - cK (S.limA a i)) := by
  obtain ⟨y, T, hp, hu, hT1, hT2, hz, hi⟩ := S.proj_exists hdet (fun j => cK (a j))
  have hTm : SmallMat 1 T := hT1
  have hA : SmallMat 0 ((S.A⁻¹).map cK) := smallMat_map_cK _
  have hX : SmallMat 0 (S.X.map cK) := smallMat_map_cK _
  have hY : SmallMat 0 (S.Y.map cK) := smallMat_map_cK _
  have m1 : SmallMat 1 ((S.A⁻¹).map cK * S.X.map cK * T) := by
    simpa using (hA.mul hX).mul hTm
  have hW : SmallMat 1 ((S.A⁻¹).map cK * S.X.map cK * T * S.Y.map cK * (S.A⁻¹).map cK) := by
    simpa using (((hA.mul hX).mul hTm).mul hY).mul hA
  have m3 : SmallMat 1 (T * S.Y.map cK * (S.A⁻¹).map cK) := by
    simpa using (hTm.mul hY).mul hA
  refine ⟨y, hp, hu, fun i hmem => ?_⟩
  by_cases hI : i ∈ S.I₀
  · have hl : S.limA a i = ∑ k : S.I₀, a (S.e k) * S.A⁻¹ k ⟨i, hI⟩ := by
      unfold limA; rw [dif_pos hI]
    have key : y i - cK (S.limA a i)
        = ∑ k : S.I₀, cK (a (S.e k)) *
            ((S.A⁻¹).map cK * S.X.map cK * T * S.Y.map cK * (S.A⁻¹).map cK) k ⟨i, hI⟩
          - ∑ z : S.Z, cK (a z) * (T * S.Y.map cK * (S.A⁻¹).map cK) z ⟨i, hI⟩ := by
      have e1 : cK (S.limA a i) = ∑ k : S.I₀, cK (a (S.e k)) * (S.A⁻¹).map cK k ⟨i, hI⟩ := by
        rw [hl]; simp only [map_sum, map_mul, Matrix.map_apply]
      have e2 : y i = _ := hi ⟨i, hI⟩
      rw [e2, e1]
      simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    rw [key]
    refine Small.sub (Small.sum _ fun k _ => ?_) (Small.sum _ fun z _ => ?_)
    · simpa using (small_const (a (S.e k))).mul (hW k ⟨i, hI⟩)
    · simpa using (small_const (a z)).mul (m3 z ⟨i, hI⟩)
  · have hZ : i ∈ S.Z := by
      rcases Finset.mem_union.mp hmem with h | h
      · exact absurd h hI
      · exact h
    have hl : S.limA a i = 0 := by unfold limA; rw [dif_neg hI]
    rw [hl, map_zero, sub_zero, hz ⟨i, hZ⟩]
    refine Small.sub (Small.sum _ fun z' _ => ?_) (Small.sum _ fun k _ => ?_)
    · simpa using (small_const (a z')).mul (hT1 z' ⟨i, hZ⟩)
    · simpa using (small_const (a (S.e k))).mul (m1 k ⟨i, hZ⟩)

end ProjSetup

end SkewRibbonPeriod.Response
