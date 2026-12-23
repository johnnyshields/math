-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/EdgeResidue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/EdgeResidue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/EdgeResidue.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.StairCoframe
import SkewRibbonPeriod.Coincident.Entry.LongEdge
import Mathlib.Algebra.BigOperators.Field

/-!
# The long edge at the residue

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The long edge for an ordinary clock `λ` contracts to
`-[J_u(B_i, B_{i+B}) + (λ - u) K_u(B_i, B_{i+B})]` ... Taking the whole coefficient `φ^{-r} y_u^r`
consequently gives ...".

Two band blocks `M_E = (h(J_E - K_E))`, `M_F = (h(J_F - K_F))` of determinant `ε`, with regular
entries and nonzero port residues `ρ_E`, `ρ_F`, have regular normalized coframes
(`leftCof_reg`, `rightCof_reg`).  The residue of the contact current of `edge_clock` on them is the
contraction of the shifted block against the residue coframes `V_F`, `U_E` of
`SimpleRankOne.of_det` (`edge_clock_residue`), and likewise for the Hall line
(`edge_hall_residue`).  This identifies the pair terms of `stairBorder_clock_coframes` with the
currents `J`, `K` of `ShiftedGraph` read at `ε = 0`.

Sorry-free.
-/

namespace SkewRibbonPeriod.PoleOrder

open Matrix Finset Contacts

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {ε : K}
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {h : ℤ → K} {JE KE JF KF : n → ℤ} {j0 k0 : n}

/-- The residue of a quotient by a `φ`-unit. -/
theorem resAt_div (hε : Transcendental F ε) {x y : K} (hx : IsRegAt (F := F) ε x)
    (hy : IsRegAt (F := F) ε y) (h0 : resAt (F := F) ε y ≠ 0) :
    IsRegAt (F := F) ε (x / y) ∧ resAt (F := F) ε (x / y) = resAt ε x / resAt ε y := by
  obtain ⟨-, hyi, hres⟩ := hy.inv hε h0
  rw [div_eq_mul_inv]
  exact ⟨hx.mul hyi, by rw [resAt_mul hε hx hyi, hres, div_eq_mul_inv]⟩

variable (hε : Transcendental F ε)
include hε

/-- The scaled inverse of a block of determinant `ε` is regular. -/
theorem scaled_inv_reg {M : Matrix n n K} (hdet : M.det = ε)
    (hM : ∀ i j, IsRegAt (F := F) ε (M i j)) (i j : n) : IsRegAt (F := F) ε (ε * M⁻¹ i j) := by
  by_cases hρ : resAt (F := F) ε (ε * M⁻¹ i j) = 0
  · have hadj : ε * M⁻¹ i j = M.adjugate i j := by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hdet, Ring.inverse_eq_inv',
        ← mul_assoc, mul_inv_cancel₀ hε.ne_zero, one_mul]
    rw [hadj, Matrix.adjugate_apply]
    exact isRegAt_det fun a b => by
      simp only [Matrix.updateRow_apply]
      split_ifs
      · simp only [Pi.single_apply]; split_ifs
        · exact isRegAt_one
        · exact isRegAt_zero
      · exact hM a b
  · exact (SimpleRankOne.of_det (j0 := j) (k0 := i) hε hdet hM hρ).reg i j

/-- **The long edge of an ordinary clock at the residue.**  With `λ ∈ F` and the shifted block
`w(x - y) = (x - y - λ) h(x - y)` regular, the residue of `J(E, F) + (λ - u) K(E, F)` on the
normalized coframes is `-∑ V_F(j) Res w(J_F(j) - K_E(k)) U_E(k)`. -/
theorem edge_clock_residue (hJF : Function.Injective JF) (hKE : Function.Injective KE)
    (hdE : (blockMat h JE KE).det = ε) (hdF : (blockMat h JF KF).det = ε)
    (hhE : ∀ i j, IsRegAt (F := F) ε (blockMat h JE KE i j))
    (hhF : ∀ i j, IsRegAt (F := F) ε (blockMat h JF KF i j))
    (hρE : resAt (F := F) ε (ε * (blockMat h JE KE)⁻¹ k0 j0) ≠ 0)
    (hρF : resAt (F := F) ε (ε * (blockMat h JF KF)⁻¹ k0 j0) ≠ 0) (lam : F) (u : ℤ)
    (hw : ∀ j k, IsRegAt (F := F) ε
      ((((JF j - KE k : ℤ) : K) - algebraMap F K lam) * h (JF j - KE k))) :
    IsRegAt (F := F) ε
        (balanced h (univ.image JF) (univ.image KE) u 0 (leftCof h JF KF j0 k0)
            (rightCof h JE KE j0 k0) +
          (algebraMap F K lam - u) * pairing h (univ.image JF) (univ.image KE)
            (leftCof h JF KF j0 k0) (rightCof h JE KE j0 k0)) ∧
      resAt (F := F) ε
        (balanced h (univ.image JF) (univ.image KE) u 0 (leftCof h JF KF j0 k0)
            (rightCof h JE KE j0 k0) +
          (algebraMap F K lam - u) * pairing h (univ.image JF) (univ.image KE)
            (leftCof h JF KF j0 k0) (rightCof h JE KE j0 k0)) =
        -∑ j, ∑ k, resAt ε (ε * (blockMat h JF KF)⁻¹ k0 j) /
            resAt ε (ε * (blockMat h JF KF)⁻¹ k0 j0) *
          resAt ε ((((JF j - KE k : ℤ) : K) - algebraMap F K lam) * h (JF j - KE k)) *
          (resAt ε (ε * (blockMat h JE KE)⁻¹ k j0) / resAt ε (ε * (blockMat h JE KE)⁻¹ k0 j0)) := by
  set MF := blockMat h JF KF
  set ME := blockMat h JE KE
  have hqE0 : ME⁻¹ k0 j0 ≠ 0 := fun h0 => hρE (by rw [h0, mul_zero, resAt_zero hε])
  have hqF0 : MF⁻¹ k0 j0 ≠ 0 := fun h0 => hρF (by rw [h0, mul_zero, resAt_zero hε])
  have hedge := edge_clock (h := h) (JE := JE) (KE := KE) (JF := JF) (KF := KF) (j0E := j0)
    (k0E := k0) (j0F := j0) (k0F := k0) (u := u) hJF hKE hqE0 hqF0 (algebraMap F K lam)
  -- the current as a quotient of regular elements
  set X := ∑ j, ∑ k, (ε * MF⁻¹ k0 j) *
      ((((JF j - KE k : ℤ) : K) - algebraMap F K lam) * h (JF j - KE k)) * (ε * ME⁻¹ k j0)
  set Y := (ε * MF⁻¹ k0 j0) * (ε * ME⁻¹ k0 j0)
  have hcur : balanced h (univ.image JF) (univ.image KE) u 0 (leftCof h JF KF j0 k0)
        (rightCof h JE KE j0 k0) +
      (algebraMap F K lam - u) * pairing h (univ.image JF) (univ.image KE)
        (leftCof h JF KF j0 k0) (rightCof h JE KE j0 k0) = -(X / Y) := by
    have hX : X = ε ^ 2 * ∑ j, ∑ k, MF⁻¹ k0 j *
        ((((JF j - KE k : ℤ) : K) - algebraMap F K lam) * h (JF j - KE k)) * ME⁻¹ k j0 := by
      simp only [X, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hY : Y = ε ^ 2 * (portQ h JF KF j0 k0 * portQ h JE KE j0 k0) := by
      simp only [Y, portQ]; ring
    have hε0 := hε.ne_zero
    have h1 : (blockMat h JF KF)⁻¹ k0 j0 ≠ 0 := hqF0
    have h2 : (blockMat h JE KE)⁻¹ k0 j0 ≠ 0 := hqE0
    rw [hX, hY, hedge]
    unfold portQ
    field_simp
  have hregF := scaled_inv_reg hε hdF hhF
  have hregE := scaled_inv_reg hε hdE hhE
  have hXr : IsRegAt (F := F) ε X :=
    isRegAt_sum _ fun j _ => isRegAt_sum _ fun k _ => ((hregF k0 j).mul (hw j k)).mul (hregE k j0)
  have hYr : IsRegAt (F := F) ε Y := (hregF k0 j0).mul (hregE k0 j0)
  have hY0 : resAt (F := F) ε Y ≠ 0 := by
    rw [resAt_mul hε (hregF k0 j0) (hregE k0 j0)]; exact mul_ne_zero hρF hρE
  obtain ⟨hq, hqres⟩ := resAt_div hε hXr hYr hY0
  rw [hcur]
  refine ⟨hq.neg, ?_⟩
  rw [resAt_neg hε hq, hqres, resAt_mul hε (hregF k0 j0) (hregE k0 j0),
    resAt_sum hε _ fun j _ => isRegAt_sum _ fun k _ => ((hregF k0 j).mul (hw j k)).mul (hregE k j0)]
  rw [neg_inj, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [resAt_sum hε _ fun k _ => ((hregF k0 j).mul (hw j k)).mul (hregE k j0), Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [resAt_mul hε ((hregF k0 j).mul (hw j k)) (hregE k j0), resAt_mul hε (hregF k0 j) (hw j k)]
  field_simp

/-- **The Hall line of a long edge at the residue.**  With `h` regular on the edge, the residue of
`K(E, F)` on the normalized coframes is `∑ V_F(j) Res h(J_F(j) - K_E(k)) U_E(k)`. -/
theorem edge_hall_residue (hJF : Function.Injective JF) (hKE : Function.Injective KE)
    (hdE : (blockMat h JE KE).det = ε) (hdF : (blockMat h JF KF).det = ε)
    (hhE : ∀ i j, IsRegAt (F := F) ε (blockMat h JE KE i j))
    (hhF : ∀ i j, IsRegAt (F := F) ε (blockMat h JF KF i j))
    (hρE : resAt (F := F) ε (ε * (blockMat h JE KE)⁻¹ k0 j0) ≠ 0)
    (hρF : resAt (F := F) ε (ε * (blockMat h JF KF)⁻¹ k0 j0) ≠ 0)
    (hw : ∀ j k, IsRegAt (F := F) ε (h (JF j - KE k))) :
    IsRegAt (F := F) ε (pairing h (univ.image JF) (univ.image KE)
        (leftCof h JF KF j0 k0) (rightCof h JE KE j0 k0)) ∧
      resAt (F := F) ε (pairing h (univ.image JF) (univ.image KE)
          (leftCof h JF KF j0 k0) (rightCof h JE KE j0 k0)) =
        ∑ j, ∑ k, resAt ε (ε * (blockMat h JF KF)⁻¹ k0 j) /
            resAt ε (ε * (blockMat h JF KF)⁻¹ k0 j0) *
          resAt ε (h (JF j - KE k)) *
          (resAt ε (ε * (blockMat h JE KE)⁻¹ k j0) / resAt ε (ε * (blockMat h JE KE)⁻¹ k0 j0)) := by
  set MF := blockMat h JF KF
  set ME := blockMat h JE KE
  have hqE0 : ME⁻¹ k0 j0 ≠ 0 := fun h0 => hρE (by rw [h0, mul_zero, resAt_zero hε])
  have hqF0 : MF⁻¹ k0 j0 ≠ 0 := fun h0 => hρF (by rw [h0, mul_zero, resAt_zero hε])
  have hedge := edge_hall (h := h) (JE := JE) (KE := KE) (JF := JF) (KF := KF) (j0E := j0)
    (k0E := k0) (j0F := j0) (k0F := k0) hJF hKE hqE0 hqF0
  set X := ∑ j, ∑ k, (ε * MF⁻¹ k0 j) * h (JF j - KE k) * (ε * ME⁻¹ k j0)
  set Y := (ε * MF⁻¹ k0 j0) * (ε * ME⁻¹ k0 j0)
  have hcur : pairing h (univ.image JF) (univ.image KE)
      (leftCof h JF KF j0 k0) (rightCof h JE KE j0 k0) = X / Y := by
    have hX : X = ε ^ 2 * ∑ j, ∑ k, MF⁻¹ k0 j * h (JF j - KE k) * ME⁻¹ k j0 := by
      simp only [X, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hY : Y = ε ^ 2 * (portQ h JF KF j0 k0 * portQ h JE KE j0 k0) := by
      simp only [Y, portQ]; ring
    have hε0 := hε.ne_zero
    have h1 : (blockMat h JF KF)⁻¹ k0 j0 ≠ 0 := hqF0
    have h2 : (blockMat h JE KE)⁻¹ k0 j0 ≠ 0 := hqE0
    rw [hX, hY, hedge]
    unfold portQ
    field_simp
  have hregF := scaled_inv_reg hε hdF hhF
  have hregE := scaled_inv_reg hε hdE hhE
  have ht : ∀ j k, IsRegAt (F := F) ε ((ε * MF⁻¹ k0 j) * h (JF j - KE k) * (ε * ME⁻¹ k j0)) :=
    fun j k => ((hregF k0 j).mul (hw j k)).mul (hregE k j0)
  have hXr : IsRegAt (F := F) ε X := isRegAt_sum _ fun j _ => isRegAt_sum _ fun k _ => ht j k
  have hYr : IsRegAt (F := F) ε Y := (hregF k0 j0).mul (hregE k0 j0)
  have hY0 : resAt (F := F) ε Y ≠ 0 := by
    rw [resAt_mul hε (hregF k0 j0) (hregE k0 j0)]; exact mul_ne_zero hρF hρE
  obtain ⟨hq, hqres⟩ := resAt_div hε hXr hYr hY0
  rw [hcur]
  refine ⟨hq, ?_⟩
  rw [hqres, resAt_mul hε (hregF k0 j0) (hregE k0 j0),
    resAt_sum hε _ fun j _ => isRegAt_sum _ fun k _ => ht j k, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [resAt_sum hε _ fun k _ => ht j k, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [resAt_mul hε ((hregF k0 j).mul (hw j k)) (hregE k j0), resAt_mul hε (hregF k0 j) (hw j k)]
  field_simp

end SkewRibbonPeriod.PoleOrder
