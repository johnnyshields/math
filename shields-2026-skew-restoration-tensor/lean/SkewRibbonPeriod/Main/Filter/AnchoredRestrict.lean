-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/AnchoredRestrict.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/AnchoredRestrict.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/AnchoredRestrict.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.AnchoredForcing
import SkewRibbonPeriod.Response.WeightedLimit
import SkewRibbonPeriod.Response.CapInstance
import SkewRibbonPeriod.Poles.EndFilter.TopSupport

/-!
# The anchored forcing restricted to the highest component

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:local-forcing`, `eq:cap-pole-regular`, and "`A₀⁻¹ e_c` is supported on
that component"; "Rows below `b` are negative against its columns").

For a cap setup `P` with top row `c` and the limit vector `ℓ_∞ = capLim`, the forcing
`G_z = h_{c-z} + ∑_i ℓ_i h_{i-z}` at a column `z ≥ b` only sees the rows at or above `b`, and the
limiting equations at a core column `j ≥ b` only see the same rows.  When those rows and columns are
the rows `ρ` and columns `κ` of a component together with an anchor, the equations are the
hypotheses of `vacancy_forcing`, `coreColumn_forcing` and `bottom_forcing`.

* `capG_restrict`, `capG_core_col`: the restriction to the rows at or above `b`.
* `anchored_vacancy`, `anchored_coreColumn`, `anchored_bottom`: `G_z = g_z - F_D U_z` on the three
  anchor kinds, with `U_z` as in `eq:cap-pole-regular`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Matrix Finset

namespace ProjSetup

variable (P : ProjSetup)

theorem capLim_eq_zero_of_not_mem {c i : ℤ} (h : i ∉ P.I₀) : P.capLim c i = 0 := by
  unfold capLim; rw [dif_neg h]

/-- The forcing at a column `z ≥ b` only sees the rows at or above `b`. -/
theorem capG_restrict (c b : ℤ) {z : ℤ} (hz : b ≤ z) :
    P.capG c z = hK (c - z) +
      ∑ i ∈ P.I₀.filter (fun i => b ≤ i), P.capLim c i * hK (i - z) := by
  unfold capG
  congr 1
  rw [Finset.sum_union P.hIZ]
  have h1 : ∑ i ∈ P.Z, P.capLim c i * hK (i - z) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [capLim_eq_zero_of_not_mem P (fun h => Finset.disjoint_left.mp P.hIZ h hi), zero_mul]
  rw [h1, add_zero, ← Finset.sum_filter_add_sum_filter_not P.I₀ (fun i => b ≤ i)]
  have h2 : ∑ i ∈ P.I₀.filter (fun i => ¬ b ≤ i), P.capLim c i * hK (i - z) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have := (Finset.mem_filter.mp hi).2
      rw [hK_of_nonpos (by omega), mul_zero]
  rw [h2, add_zero]

/-- The limiting equation at a core column `j ≥ b`. -/
theorem capG_core_col (hdet : P.A.det ≠ 0) (c b : ℤ) {j : ℤ} (hj : j ∈ P.C₀) (hjb : b ≤ j) :
    hK (c - j) + ∑ i ∈ P.I₀.filter (fun i => b ≤ i), P.capLim c i * hK (i - j) = 0 := by
  rw [← capG_restrict P c b hjb]
  refine P.capG_eq_zero hdet (Finset.mem_union_left _ hj) ?_
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact Finset.disjoint_left.mp P.hIC h hj
  · exact Finset.disjoint_left.mp P.hCZ hj h

/-- The restricted row sum, for rows `σ` and `ρ`. -/
theorem sum_rows_vacancy (c b σ : ℤ) {m : ℕ} (ρ : Fin m → ℤ) (hρ : Function.Injective ρ)
    (hrows : P.I₀.filter (fun i => b ≤ i) = insert σ (univ.image ρ))
    (hσρ : σ ∉ univ.image ρ) (y : ℤ) :
    ∑ i ∈ P.I₀.filter (fun i => b ≤ i), P.capLim c i * hK (i - y) =
      P.capLim c σ * hK (σ - y) +
        (fun j => P.capLim c (ρ j)) ⬝ᵥ (fun j => hK (ρ j - y)) := by
  rw [hrows, Finset.sum_insert hσρ, Finset.sum_image (fun x _ y _ h => hρ h)]
  rfl

/-- The restricted row sum, for rows `ρ` alone. -/
theorem sum_rows_plain (c b : ℤ) {m : ℕ} (ρ : Fin m → ℤ) (hρ : Function.Injective ρ)
    (hrows : P.I₀.filter (fun i => b ≤ i) = univ.image ρ) (y : ℤ) :
    ∑ i ∈ P.I₀.filter (fun i => b ≤ i), P.capLim c i * hK (i - y) =
      (fun j => P.capLim c (ρ j)) ⬝ᵥ (fun j => hK (ρ j - y)) := by
  rw [hrows, Finset.sum_image (fun x _ y _ h => hρ h)]
  rfl

/-- **Vacancy anchor.**  The rows at or above `b` are the component rows `ρ` and the anchor row
`σ`, and the columns are the component columns `κ` and the bottom column `ib`:
`G_z = g_z - F_D k(σ, z) / f_σ`, with `f_σ ≠ 0` automatic. -/
theorem anchored_vacancy (hdet : P.A.det ≠ 0) (c b σ ib : ℤ) {m : ℕ} (ρ κ : Fin m → ℤ)
    (hρ : Function.Injective ρ)
    (hrows : P.I₀.filter (fun i => b ≤ i) = insert σ (univ.image ρ))
    (hσρ : σ ∉ univ.image ρ)
    (hcols : P.C₀.filter (fun j => b ≤ j) = insert ib (univ.image κ))
    (hKu : IsUnit (Matrix.of fun j k : Fin m => hK (ρ j - κ k)).det)
    (hFD : LocalForcing.localFD (Matrix.of fun j k : Fin m => hK (ρ j - κ k))
      (fun k => hK (c - κ k)) (fun j => hK (ρ j - ib)) (hK (c - ib)) ≠ 0)
    {z : ℤ} (hz : b ≤ z) :
    P.capG c z =
      LocalForcing.localG (Matrix.of fun j k : Fin m => hK (ρ j - κ k)) (fun k => hK (c - κ k))
          (hK (c - z)) (fun j => hK (ρ j - z)) -
        LocalForcing.localFD (Matrix.of fun j k : Fin m => hK (ρ j - κ k))
          (fun k => hK (c - κ k)) (fun j => hK (ρ j - ib)) (hK (c - ib)) *
          (LocalForcing.crossK (Matrix.of fun j k : Fin m => hK (ρ j - κ k))
            (fun k => hK (σ - κ k)) (hK (σ - z)) (fun j => hK (ρ j - z)) /
            LocalForcing.freshF (Matrix.of fun j k : Fin m => hK (ρ j - κ k))
              (fun j => hK (ρ j - ib)) (fun k => hK (σ - κ k)) (hK (σ - ib))) := by
  have hcol : ∀ y, y ∈ P.C₀ → b ≤ y →
      hK (c - y) + (P.capLim c σ * hK (σ - y) +
        (fun j => P.capLim c (ρ j)) ⬝ᵥ (fun j => hK (ρ j - y))) = 0 := fun y hy hb => by
    rw [← sum_rows_vacancy P c b σ ρ hρ hrows hσρ y]
    exact P.capG_core_col hdet c b hy hb
  have hκmem : ∀ k, κ k ∈ P.C₀ ∧ b ≤ κ k := fun k => by
    have : κ k ∈ P.C₀.filter (fun j => b ≤ j) := by
      rw [hcols]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact Finset.mem_filter.mp this
  have hibmem : ib ∈ P.C₀ ∧ b ≤ ib := by
    have : ib ∈ P.C₀.filter (fun j => b ≤ j) := by rw [hcols]; exact Finset.mem_insert_self _ _
    exact Finset.mem_filter.mp this
  obtain ⟨-, hf⟩ := LocalForcing.vacancy_forcing hKu hFD
    (ℓI := fun j => P.capLim c (ρ j)) (ℓσ := P.capLim c σ) (hs := hK (c - ib))
    (hσ := hK (σ - ib)) (a0 := fun k => hK (c - κ k)) (b := fun j => hK (ρ j - ib))
    (mσ := fun k => hK (σ - κ k))
    (fun k => by
      have := hcol (κ k) (hκmem k).1 (hκmem k).2
      unfold LocalForcing.rowVal
      simp only [Matrix.of_apply]
      linear_combination this)
    (by
      have := hcol ib hibmem.1 hibmem.2
      unfold LocalForcing.rowVal
      linear_combination this)
  rw [← hf (hK (c - z)) (hK (σ - z)) (fun j => hK (ρ j - z)), capG_restrict P c b hz,
    sum_rows_vacancy P c b σ ρ hρ hrows hσρ z]
  unfold LocalForcing.rowVal
  ring

/-- **Proper-core-column anchor.**  The rows at or above `b` are the component rows `ρ`; the
columns are the component columns `κ` and the bottom column `ib`, except the anchor `κ k₀`:
`G_z = g_z - F_D U_z` with `U_z = e_σᵗ K⁻¹ M(I, z) / e_σᵗ K⁻¹ b`. -/
theorem anchored_coreColumn (hdet : P.A.det ≠ 0) (c b ib : ℤ) {m : ℕ} (ρ κ : Fin m → ℤ)
    (hρ : Function.Injective ρ) (hκ : Function.Injective κ) (k₀ : Fin m)
    (hrows : P.I₀.filter (fun i => b ≤ i) = univ.image ρ)
    (hcols : P.C₀.filter (fun j => b ≤ j) = (insert ib (univ.image κ)).erase (κ k₀))
    (hibκ : ib ∉ univ.image κ)
    (hKu : IsUnit (Matrix.of fun j k : Fin m => hK (ρ j - κ k)).det)
    (hFD : LocalForcing.localFD (Matrix.of fun j k : Fin m => hK (ρ j - κ k))
      (fun k => hK (c - κ k)) (fun j => hK (ρ j - ib)) (hK (c - ib)) ≠ 0)
    {z : ℤ} (hz : b ≤ z) :
    P.capG c z =
      LocalForcing.localG (Matrix.of fun j k : Fin m => hK (ρ j - κ k)) (fun k => hK (c - κ k))
          (hK (c - z)) (fun j => hK (ρ j - z)) -
        LocalForcing.localFD (Matrix.of fun j k : Fin m => hK (ρ j - κ k))
          (fun k => hK (c - κ k)) (fun j => hK (ρ j - ib)) (hK (c - ib)) *
          LocalForcing.coreU (Matrix.of fun j k : Fin m => hK (ρ j - κ k))
            (fun j => hK (ρ j - ib)) k₀ (fun j => hK (ρ j - z)) := by
  have hcol : ∀ y, y ∈ P.C₀ → b ≤ y →
      hK (c - y) + (fun j => P.capLim c (ρ j)) ⬝ᵥ (fun j => hK (ρ j - y)) = 0 := fun y hy hb => by
    rw [← sum_rows_plain P c b ρ hρ hrows y]
    exact P.capG_core_col hdet c b hy hb
  have hκmem : ∀ k, k ≠ k₀ → κ k ∈ P.C₀ ∧ b ≤ κ k := fun k hk => by
    have : κ k ∈ P.C₀.filter (fun j => b ≤ j) := by
      rw [hcols]
      exact Finset.mem_erase.mpr ⟨fun h => hk (hκ h),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    exact Finset.mem_filter.mp this
  have hibmem : ib ∈ P.C₀ ∧ b ≤ ib := by
    have : ib ∈ P.C₀.filter (fun j => b ≤ j) := by
      rw [hcols]
      exact Finset.mem_erase.mpr ⟨fun h => hibκ (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        Finset.mem_insert_self _ _⟩
    exact Finset.mem_filter.mp this
  obtain ⟨-, hf⟩ := LocalForcing.coreColumn_forcing hKu hFD k₀
    (ℓI := fun j => P.capLim c (ρ j)) (hs := hK (c - ib)) (a0 := fun k => hK (c - κ k))
    (b := fun j => hK (ρ j - ib))
    (fun k hk => by
      have := hcol (κ k) (hκmem k hk).1 (hκmem k hk).2
      simp only [Matrix.of_apply]
      linear_combination this)
    (by
      have := hcol ib hibmem.1 hibmem.2
      linear_combination this)
  rw [capG_restrict P c b hz, sum_rows_plain P c b ρ hρ hrows z, hf (hK (c - z))
    (fun j => hK (ρ j - z))]

/-- **Bottom-column anchor.**  The rows at or above `b` are the component rows `ρ` and the columns
are the component columns `κ` alone: `G_z = g_z`. -/
theorem anchored_bottom (hdet : P.A.det ≠ 0) (c b ib : ℤ) {m : ℕ} (ρ κ : Fin m → ℤ)
    (hρ : Function.Injective ρ)
    (hrows : P.I₀.filter (fun i => b ≤ i) = univ.image ρ)
    (hcols : P.C₀.filter (fun j => b ≤ j) = univ.image κ)
    (hKu : IsUnit (Matrix.of fun j k : Fin m => hK (ρ j - κ k)).det)
    {z : ℤ} (hz : b ≤ z) :
    P.capG c z =
      LocalForcing.localG (Matrix.of fun j k : Fin m => hK (ρ j - κ k)) (fun k => hK (c - κ k))
          (hK (c - z)) (fun j => hK (ρ j - z)) := by
  have hcol : ∀ k, hK (c - κ k) + (fun j => P.capLim c (ρ j)) ⬝ᵥ (fun j => hK (ρ j - κ k)) = 0 :=
    fun k => by
      have hm : κ k ∈ P.C₀.filter (fun j => b ≤ j) := by
        rw [hcols]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
      rw [← sum_rows_plain P c b ρ hρ hrows (κ k)]
      exact P.capG_core_col hdet c b h1 h2
  rw [capG_restrict P c b hz, sum_rows_plain P c b ρ hρ hrows z,
    LocalForcing.bottom_forcing hKu (ℓI := fun j => P.capLim c (ρ j))
      (a0 := fun k => hK (c - κ k)) (fun k => by simpa using hcol k)]

end ProjSetup

end SkewRibbonPeriod.Response
