/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/LineFiber.lean (cited tensor)
import SkewRestorationTensor.ColumnRestoration
import SkewRestorationTensor.CornerComparison
import SkewRestorationTensor.FiberClassAssembly

/-!
# Prescribed fibers for line inners

A connected row or column is determined up to translation by its skew Schur function. Once a
proper chart with such an inner is restored on the specified mate, the actual inner equality
identifies their literal inners and hence the prescribed marked fiber (`cor:fiber`).
-/

namespace SkewRestorationTensor

open SkewGluing

private theorem row_translate_form {D : Diagram} (hD : IsConnectedSkew D)
    (hrow : ∃ i : ℤ, ∀ x ∈ D, x.1 = i) :
    ∃ v, D = translate v (rowCells 0 D.card) := by
  obtain ⟨i, hi⟩ := hrow
  obtain ⟨a, b, hab, _, _, h⟩ := exists_eq_translate_rowCells hD.1 hD.2.1 hi
  have hc : D.card = (b - a + 1).toNat := by
    rw [h, SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _), rowCells,
      Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he), Int.card_Ico, sub_zero]
  refine ⟨(i, a), ?_⟩
  rw [hc, Int.toNat_of_nonneg (by omega : 0 ≤ b - a + 1)]
  exact h

/-- A connected skew diagram Schur-equivalent to a row is its translate. -/
theorem translate_of_row_schur_eq {D E : Diagram} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (hrow : ∃ i : ℤ, ∀ x ∈ D, x.1 = i)
    (hS : cellSchur D = cellSchur E) : ∃ v, E = translate v D := by
  have hrs : (rowSet D).card = 1 := by
    obtain ⟨i, hi⟩ := hrow
    obtain ⟨x, hx⟩ := hD.2.1
    have hset : rowSet D = {i} := by
      ext j
      simp only [rowSet, Finset.mem_image, Finset.mem_singleton]
      exact ⟨fun ⟨y, hy, he⟩ => he ▸ hi y hy, fun hj => ⟨x, hx, (hi x hx).trans hj.symm⟩⟩
    rw [hset, Finset.card_singleton]
  have hs : (rowSet E).card = 1 := (numRows_eq_of_cellSchur_eq hD hE hS).symm.trans hrs
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hs
  have hrowE : ∃ i : ℤ, ∀ x ∈ E, x.1 = i := by
    refine ⟨j, fun x hx => ?_⟩
    have hi : x.1 ∈ rowSet E := Finset.mem_image_of_mem _ hx
    rwa [hj, Finset.mem_singleton] at hi
  obtain ⟨u, hu⟩ := row_translate_form hD hrow
  obtain ⟨v, hv⟩ := row_translate_form hE hrowE
  have hcard := Plan.card_eq_of_cellSchur_eq hD hE hS
  exact ⟨v - u, by rw [hv, hu, ← hcard, translate_translate, sub_add_cancel]⟩

/-- A connected skew diagram Schur-equivalent to a column is its translate. -/
theorem translate_of_column_schur_eq {D E : Diagram} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (hcol : ∃ j : ℤ, ∀ x ∈ D, x.2 = j)
    (hS : cellSchur D = cellSchur E) : ∃ v, E = translate v D := by
  have hrow : ∃ i : ℤ, ∀ x ∈ transpose D, x.1 = i := by
    obtain ⟨j, hj⟩ := hcol
    refine ⟨j, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hj y hy
  have hS' : cellSchur (transpose D) = cellSchur (transpose E) := by
    rw [cellSchur_transpose, cellSchur_transpose, hS]
  obtain ⟨v, hv⟩ := translate_of_row_schur_eq (isConnectedSkew_transpose hD)
    (isConnectedSkew_transpose hE) hrow hS'
  have hr := congrArg transpose hv
  rw [transpose_transpose, transpose_translate_eq, transpose_transpose] at hr
  exact ⟨v.swap, hr⟩

/-- For a line inner, restoration and literal inner comparison give the whole prescribed fiber
without any divisor-free assumption. -/
theorem line_inner_class_eq {χ : Chart} (hχ : χ.IsProperLegal)
    (hline : (∃ i : ℤ, ∀ x ∈ χ.ω.E, x.1 = i) ∨ ∃ j : ℤ, ∀ x ∈ χ.ω.E, x.2 = j) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  classical
  have hpos := hχ.2.2.2.period_pos
  have hp : χ.period = (χ.period.toNat : ℤ) := (Int.toNat_of_nonneg hpos.le).symm
  have hpChart : χ.IsChartOf χ.parent := ⟨0, translate_zero.symm⟩
  apply fiber_class_eq_of_chart_comparison hχ
  · intro H hH
    have hr := if h : ∃ i : ℤ, ∀ x ∈ χ.ω.E, x.1 = i then
      restore_of_row_inner hχ hp hpChart h hH.1 hH.2
      else restore_of_column_inner hχ hp hpChart (hline.resolve_left h) hH.1 hH.2
    obtain ⟨_, ψ, hψ, hψH, hψp, _⟩ := hr
    exact ⟨ψ, hψ, hψH, hψp.trans hp.symm⟩
  · intro H ψ hH hψ ⟨v, hv⟩ hψp
    have hs := hH.2
    rw [hv, cellSchur_translate] at hs
    have hE := chart_inner_schur_eq hχ hψ hψp.symm hs.symm
    have hc := hχ.2.2.2.1.1
    have hψc := hψ.2.2.2.1.1
    obtain ⟨w, hw⟩ := hline.elim
      (fun h => translate_of_row_schur_eq hc hψc h hE)
      (fun h => translate_of_column_schur_eq hc hψc h hE)
    exact ⟨w, Or.inl hw⟩

end SkewRestorationTensor
