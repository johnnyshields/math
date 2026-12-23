-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/EmptyParentSkewQuotient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/EmptyParentSkewQuotient.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/EmptyParentSkewQuotient.lean (dependency closure of the cell admission)
import SkewPeriodComparison.EmptyParentCross
import SkewPeriodComparison.TriangularResidue
import SkewRibbonPeriod.Aligned.RibbonImage.RibbonImage
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin

/-!
# The skew quotient for an empty ribbon inner

A nonzero coarse projection of a Jacobi–Trudi determinant splits into determinants
on matching beta residues. Each block is the function of an actual skew diagram.
This gives the empty-ribbon branch of `prop:empty-parent-entry` without requiring
literal landing or the complete end bands of the nonribbon branch.
-/

noncomputable section

namespace SkewPeriodComparison.EmptyParentSkewQuotient

open Finset MvPolynomial SkewRibbonPeriod
open CornerGluing (Lambda Diagram Profile betaDet betaCells)

local notation "hentry" => CornerGluing.hh

private theorem corner_hh_complete (z : ℤ) : hentry z = SkewJacobiNegative.complete z := by
  rw [← SkewRibbonPeriod.hh_eq_complete]
  unfold CornerGluing.hh SkewGluing.hh CornerGluing.hPos SkewGluing.hPos
  rfl

private theorem coarse_hh (q : ℕ+) (z : ℤ) :
    coarseSpec (q : ℕ) (hentry z) =
      if ((q : ℕ) : ℤ) ∣ z then hentry (z / ((q : ℕ) : ℤ)) else 0 := by
  have hq : 0 < ((q : ℕ) : ℤ) := by exact_mod_cast q.pos
  by_cases h : z < 0
  · by_cases hd : ((q : ℕ) : ℤ) ∣ z
    · simp [CornerGluing.hh, h, hd, Int.ediv_neg_of_neg_of_pos h hq]
    · simp [CornerGluing.hh, h, hd]
  · rw [← Int.toNat_of_nonneg (le_of_not_gt h), corner_hh_complete, coarseSpec_complete q.pos,
      Int.natCast_ediv]
    simp only [corner_hh_complete, Int.natCast_dvd_natCast]

/-- The residue class of beta content among the `q` runners. -/
def betaResidue (q : ℕ+) (z : ℤ) : Fin (q : ℕ) :=
  ⟨(z % ((q : ℕ) : ℤ)).toNat, by
    have hq : 0 < ((q : ℕ) : ℤ) := by exact_mod_cast q.pos
    have := Int.emod_lt_of_pos z hq
    omega⟩

private theorem betaResidue_eq (q : ℕ+) {x y : ℤ} :
    betaResidue q x = betaResidue q y ↔ x % ((q : ℕ) : ℤ) = y % ((q : ℕ) : ℤ) := by
  have hq : ((q : ℕ) : ℤ) ≠ 0 := by exact_mod_cast q.pos.ne'
  constructor
  · intro h
    have he := congrArg Fin.val h
    change (x % ((q : ℕ) : ℤ)).toNat = (y % ((q : ℕ) : ℤ)).toNat at he
    have hx := Int.emod_nonneg x hq
    have hy := Int.emod_nonneg y hq
    omega
  · intro h
    apply Fin.ext
    exact congrArg Int.toNat h

private theorem betaResidue_dvd (q : ℕ+) {x y : ℤ} :
    betaResidue q x = betaResidue q y ↔ ((q : ℕ) : ℤ) ∣ x - y := by
  rw [betaResidue_eq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]

private theorem coarse_entry (q : ℕ+) (x y : ℤ) :
    coarseSpec (q : ℕ) (hentry (x - y)) =
      if betaResidue q x = betaResidue q y then
        hentry (x / ((q : ℕ) : ℤ) - y / ((q : ℕ) : ℤ)) else 0 := by
  classical
  rw [coarse_hh]
  by_cases hr : betaResidue q x = betaResidue q y
  · have he := (betaResidue_eq q).mp hr
    have hx := Int.ediv_mul_add_emod x ((q : ℕ) : ℤ)
    have hy := Int.ediv_mul_add_emod y ((q : ℕ) : ℤ)
    have hq : ((q : ℕ) : ℤ) ≠ 0 := by exact_mod_cast q.pos.ne'
    have hs : x - y =
        (x / ((q : ℕ) : ℤ) - y / ((q : ℕ) : ℤ)) * ((q : ℕ) : ℤ) := by
      rw [sub_mul]
      omega
    simp only [hr, (betaResidue_dvd q).mp hr, ite_true]
    rw [hs, Int.mul_ediv_cancel _ hq]
  · have hd : ¬ ((q : ℕ) : ℤ) ∣ x - y := fun h => hr ((betaResidue_dvd q).mpr h)
    rw [ite_eq_right hd, ite_eq_right hr]

private theorem strict_div_of_same_residue (q : ℕ+) {x y : ℤ} (hxy : x < y)
    (hr : betaResidue q x = betaResidue q y) : x / ((q : ℕ) : ℤ) < y / ((q : ℕ) : ℤ) := by
  apply lt_of_not_ge
  intro h
  have hq : 0 ≤ ((q : ℕ) : ℤ) := by positivity
  have hm := mul_le_mul_of_nonneg_right h hq
  have hx := Int.ediv_mul_add_emod x ((q : ℕ) : ℤ)
  have hy := Int.ediv_mul_add_emod y ((q : ℕ) : ℤ)
  have he := (betaResidue_eq q).mp hr
  omega

private theorem nonzero_det_matching {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι Lambda) (hM : M.det ≠ 0) :
    ∃ σ : Equiv.Perm ι, ∀ j, M (σ j) j ≠ 0 := by
  classical
  by_contra! h
  apply hM
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨j, hj⟩ := h σ
  have hzero : (∏ i, M (σ i) i) = 0 :=
    Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ j) hj
  rw [hzero, smul_zero]

private theorem beta_dominance {k : ℕ} {x y : Fin k → ℤ}
    (hx : StrictAnti x) (hy : StrictAnti y) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ j, y j ≤ x (σ j)) : ∀ i, y i ≤ x i := by
  intro i
  by_contra! hi
  have hm : Set.MapsTo σ (Iic i : Finset (Fin k)) (Iio i : Finset (Fin k)) := by
    intro j hj
    have hj' : j ≤ i := mem_Iic.mp hj
    apply mem_Iio.mpr
    by_contra! h
    exact (not_lt_of_ge (hσ j))
      ((hx.antitone h).trans_lt (hi.trans_le (hy.antitone hj')))
  have hcard := Finset.card_le_card_of_injOn σ hm σ.injective.injOn
  rw [Fin.card_Iic, Fin.card_Iio] at hcard
  omega

private theorem beta_realization {k : ℕ} (x y : Fin k → ℤ)
    (hx : StrictAnti x) (hy : StrictAnti y) (hy0 : ∀ i, 0 ≤ y i)
    (h : (CornerGluing.jtMatrix x y).det ≠ 0) :
    ∃ D : Diagram, ∃ hD : CornerGluing.IsSkew D,
      (CornerGluing.jtMatrix x y).det = CornerGluing.cellSchur D hD := by
  cases k with
  | zero =>
    have hE : CornerGluing.IsSkew (∅ : Diagram) := by simp [CornerGluing.IsSkew]
    exact ⟨∅, hE, Matrix.det_isEmpty.trans (CornerGluing.cellSchur_empty hE).symm⟩
  | succ k =>
    obtain ⟨σ, hσ⟩ := nonzero_det_matching (CornerGluing.jtMatrix x y) h
    have hnon (j : Fin (k + 1)) : y j ≤ x (σ j) := by
      by_contra! hj
      apply hσ j
      exact CornerGluing.hh_of_neg (sub_neg.mpr hj)
    obtain hdom := beta_dominance hx hy σ hnon
    exact ⟨_, _, CornerGluing.betaDet_eq_cellSchur hx hy hy0 hdom⟩

private theorem det_associated_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι ι Lambda) (r c : κ ≃ ι) :
    Associated (M.submatrix r c).det M.det := by
  classical
  let σ := c.trans r.symm
  have hh : M.submatrix r c = (M.submatrix r r).submatrix id σ := by
    ext i j
    simp [σ]
  rw [hh, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  exact associated_unit_mul_left _ _ ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom Lambda))

private theorem assoc_ne_zero {x y : Lambda} (h : Associated x y) (hy : y ≠ 0) : x ≠ 0 := by
  intro hx
  apply hy
  rw [hx] at h
  exact (associated_zero_iff_eq_zero y).mp h.symm

private theorem associated_prod {ι : Type*} (s : Finset ι) {f g : ι → Lambda}
    (h : ∀ i ∈ s, Associated (f i) (g i)) : Associated (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul_mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- A nonzero skew quotient is, up to a unit, the product of actual skew functions
on the runners. No block balance, permutation sign, or block dominance is assumed. -/
theorem skew_quotient_product (q : ℕ+) {k : ℕ} (x y : Fin k → ℤ)
    (hx : StrictAnti x) (hy : StrictAnti y) (hy0 : ∀ i, 0 ≤ y i)
    (h : coarseSpec (q : ℕ) (betaDet x y) ≠ 0) :
    ∃ B : Fin (q : ℕ) → Diagram, ∃ hB : ∀ i, CornerGluing.IsSkew (B i),
      Associated (coarseSpec (q : ℕ) (betaDet x y)) (∏ i, CornerGluing.cellSchur (B i) (hB i)) := by
  classical
  let l := betaResidue q ∘ x
  let r := betaResidue q ∘ y
  let M : Matrix (Fin k) (Fin k) Lambda :=
    Matrix.of fun i j => coarseSpec (q : ℕ) (hentry (x i - y j))
  have hdet : coarseSpec (q : ℕ) (betaDet x y) = M.det := by
    rw [betaDet, AlgHom.map_det]
    rfl
  have hM : M.det ≠ 0 := hdet ▸ h
  have hm (i j : Fin k) : M i j =
      if l i = r j then hentry (x i / ((q : ℕ) : ℤ) - y j / ((q : ℕ) : ℤ)) else 0 :=
    coarse_entry q (x i) (y j)
  obtain ⟨σ, hσ⟩ := nonzero_det_matching M hM
  have hmatch (j : Fin k) : l (σ j) = r j := by
    by_contra hn
    exact hσ j (by rw [hm, ite_eq_right hn])
  let N := M.submatrix id σ.symm
  have hNl : Associated N.det M.det := det_associated_reindex M (Equiv.refl _) σ.symm
  have htri : N.BlockTriangular l := by
    intro i j hij
    change M i (σ.symm j) = 0
    have he : r (σ.symm j) = l j := by rw [← hmatch, Equiv.apply_symm_apply]
    rw [hm, he, ite_eq_right hij.ne']
  have hprod := htri.det_fintype
  have hblocks (i : Fin (q : ℕ)) : (N.toSquareBlock l i).det ≠ 0 := by
    have hn := assoc_ne_zero hNl hM
    rw [hprod] at hn
    exact (Finset.prod_ne_zero_iff.mp hn) i (Finset.mem_univ _)
  have hreal (i : Fin (q : ℕ)) : ∃ B : Diagram, ∃ hB : CornerGluing.IsSkew B,
      Associated (N.toSquareBlock l i).det (CornerGluing.cellSchur B hB) := by
    let L := {j : Fin k // l j = i}
    let R := {j : Fin k // r j = i}
    let f : L ≃ R :=
      { toFun := fun j => ⟨σ.symm j.val, by rw [← hmatch, Equiv.apply_symm_apply]; exact j.property⟩
        invFun := fun j => ⟨σ j.val, (hmatch j.val).trans j.property⟩
        left_inv := fun j => Subtype.ext (σ.apply_symm_apply _)
        right_inv := fun j => Subtype.ext (σ.symm_apply_apply _) }
    let a := Fintype.orderIsoFinOfCardEq L rfl
    let b := Fintype.orderIsoFinOfCardEq R (Fintype.card_congr f.symm)
    let x' (j : Fin (Fintype.card L)) := x (a j).val / ((q : ℕ) : ℤ)
    let y' (j : Fin (Fintype.card L)) := y (b j).val / ((q : ℕ) : ℤ)
    have he : (N.toSquareBlock l i).submatrix a (b.toEquiv.trans f.symm) =
        CornerGluing.jtMatrix x' y' := by
      apply Matrix.ext
      intro j j'
      change M (a j).val (σ.symm (σ (b j').val)) = hentry (x' j - y' j')
      rw [Equiv.symm_apply_apply, hm, (a j).property, (b j').property, ite_eq_left rfl]
    have ha : Associated (CornerGluing.jtMatrix x' y').det (N.toSquareBlock l i).det := by
      rw [← he]
      exact det_associated_reindex _ a.toEquiv (b.toEquiv.trans f.symm)
    have hx' : StrictAnti x' := by
      intro j j' hj
      apply strict_div_of_same_residue
      · exact hx (a.strictMono hj)
      · exact (a j').property.trans (a j).property.symm
    have hy' : StrictAnti y' := by
      intro j j' hj
      apply strict_div_of_same_residue
      · exact hy (b.strictMono hj)
      · exact (b j').property.trans (b j).property.symm
    obtain ⟨B, hB, hEq⟩ := beta_realization x' y' hx' hy'
      (fun j => Int.ediv_nonneg (hy0 (b j).val) (by positivity)) (assoc_ne_zero ha (hblocks i))
    exact ⟨B, hB, hEq ▸ ha.symm⟩
  choose B hB hB' using hreal
  refine ⟨B, hB, ?_⟩
  rw [hdet]
  refine hNl.symm.trans ?_
  rw [hprod]
  exact associated_prod Finset.univ (fun i _ => hB' i)

private theorem inr_image_factor {Z : Type*} {A B : MvPolynomial (Z ⊕ ℕ+) ℚ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A * B ∈ (rename (Sum.inr : ℕ+ → Z ⊕ ℕ+)).range) :
    A ∈ (rename (Sum.inr : ℕ+ → Z ⊕ ℕ+)).range := by
  classical
  let ι : ℕ+ → Z ⊕ ℕ+ := Sum.inr
  let R : MvPolynomial ℕ+ ℚ →ₐ[ℚ] MvPolynomial (Z ⊕ ℕ+) ℚ := rename ι
  let ev : MvPolynomial (Z ⊕ ℕ+) ℚ →ₐ[ℚ] MvPolynomial ℕ+ ℚ :=
    aeval (Sum.elim (fun _ => 0) X)
  have hs : A * B ∈ supported ℚ (Set.range ι) := by
    obtain ⟨P, hP⟩ := hAB
    change rename ι P = A * B at hP
    rw [← hP]
    exact mem_supported.mpr fun j hj => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename ι P (Finset.mem_coe.mp hj))
      exact ⟨i, rfl⟩
  have hAs : A ∈ supported ℚ (Set.range ι) := by
    apply mem_supported.mpr
    intro j hj
    by_contra hn
    have he : degreeOf j (A * B) = 0 := by
      by_contra hh
      exact hn ((mem_supported.mp hs) (Finset.mem_coe.mpr
        (mem_vars_iff_degreeOf_ne_zero.mpr hh)))
    rw [degreeOf_mul_eq hA hB] at he
    exact (mem_vars_iff_degreeOf_ne_zero.mp (Finset.mem_coe.mp hj)) (by omega)
  have hle : supported ℚ (Set.range ι) ≤ AlgHom.equalizer (R.comp ev) (AlgHom.id ℚ _) := by
    rw [supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    change R (ev (X (Sum.inr j))) = X (Sum.inr j)
    simp [R, ev, ι]
  exact ⟨ev A, hle hAs⟩

private theorem triangular_image_factor {Φ : Lambda →ₐ[ℚ] Lambda}
    (pv : ℕ+ → ℕ+) (hpv : Function.Injective pv)
    (a : ℕ+ → ℚ) (d : ℕ+ → Lambda) (ha : ∀ j, a j ≠ 0)
    (hd : ∀ j, d j ∈ supported ℚ {i | i < pv j})
    (hΦ : ∀ j, Φ (X j) = C (a j) * X (pv j) + d j)
    {A B : Lambda} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A * B ∈ Φ.range) :
    A ∈ Φ.range := by
  let e := TriangularResidue.coordinateEquiv wellFounded_lt pv hpv a d ha hd
  have he : e.toAlgHom.comp (rename Sum.inr) = Φ := by
    apply algHom_ext
    intro j
    rw [AlgHom.comp_apply, rename_X]
    exact (TriangularResidue.coordinateEquiv_X_pivot wellFounded_lt pv hpv a d ha hd j).trans
      (hΦ j).symm
  have hcomp (P : Lambda) : e (rename Sum.inr P) = Φ P := DFunLike.congr_fun he P
  obtain ⟨P, hP⟩ := hAB
  change Φ P = A * B at hP
  have hQ : e.symm A * e.symm B ∈ (rename Sum.inr).range := by
    refine ⟨P, e.injective ?_⟩
    change e (rename Sum.inr P) = e (e.symm A * e.symm B)
    rw [hcomp, map_mul, e.apply_symm_apply, e.apply_symm_apply]
    exact hP
  obtain ⟨Q, hQ⟩ := inr_image_factor
    ((map_ne_zero_iff e.symm e.symm.injective).mpr hA)
    ((map_ne_zero_iff e.symm e.symm.injective).mpr hB) hQ
  change rename Sum.inr Q = e.symm A at hQ
  refine ⟨Q, ?_⟩
  change Φ Q = A
  rw [← hcomp, hQ, e.apply_symm_apply]

section Actual

open SkewGluing (MarkedInner IsConnectedSkew)
open SkewMarkedFactor

private abbrev κ (D : Diagram) : Lambda := SkewGluing.cellSchur (CornerGluing.diagramInterior D)

private theorem ribbon_corner_empty {U : Diagram} (hU : SkewGluing.GaugeExample.IsRibbon U) :
    CornerGluing.diagramInterior U = ∅ := by
  have hcard := CornerGluing.card_eq_span_add_interior hU.1.1
  have h := SkewRibbonPeriod.IsRibbon.card_eq_span hU
  change U.card = CornerGluing.span U at h
  exact Finset.card_eq_zero.mp (by omega)

private theorem ribbon_corner_one {U : Diagram} (hU : SkewGluing.GaugeExample.IsRibbon U) :
    CornerGluing.cellSchur (CornerGluing.diagramInterior U)
      (CornerGluing.IsSkew.interior hU.1.1) = 1 := by
  have he : CornerGluing.IsSkew (∅ : Diagram) := by simp [CornerGluing.IsSkew]
  exact (CornerGluing.cellSchur_congr (ribbon_corner_empty hU) _ he).trans
    (CornerGluing.cellSchur_empty he)

private theorem empty_ribbon_compose {η : MarkedInner} (hη : IsEmptyMarkedRibbon η)
    {D : Diagram} (hD : IsConnectedSkew D) :
    compositionMap η (SkewGluing.cellSchur D) = SkewGluing.cellSchur (η.compose D) := by
  have hW : ¬ (toCornerMark η).W.Nonempty := by
    change ¬ η.W.Nonempty
    rw [hη.2.1.1]
    exact Finset.not_nonempty_empty
  have ho : η.IsOrdinary := by
    simp [MarkedInner.IsOrdinary, SkewGluing.AttachCase.IsMixed, hη.2.1.2.2]
  have hCorner := ribbon_corner_one hη.2.2
  have hA : normalizerRow η = 1 := by
    rw [normalizerRow_eq hη.1]
    simp only [CornerGluing.MarkedInner.normalA, dite_eq_right hW]
  have hB : normalizerColumn η = 1 := by
    rw [normalizerColumn_eq hη.1]
    simp only [CornerGluing.MarkedInner.normalB, dite_eq_right hW]
  have hC : normalizerDiagonal η = 1 := by
    rw [normalizerDiagonal_eq hη.1]
    simp only [CornerGluing.MarkedInner.normalC, dite_eq_right hW]
    change CornerGluing.cellSchur (CornerGluing.diagramInterior η.E) _ = 1
    exact hCorner
  rw [compositionMap_cellSchur hη.1 hD, fullNormalizer, signExponent_ordinary ho,
    normalizationFactor, hA, hB, hC]
  simp

private theorem twist_weight (u : ℚ) {P : Lambda} {n : ℕ}
    (hP : P.IsWeightedHomogeneous SkewGluing.degWeight n) :
    scaleTwist u P = C (u ^ n) * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hP (mem_support_iff.mp hd)
  rw [scaleTwist, aeval_monomial]
  simp only [MvPolynomial.algebraMap_eq, Finsupp.prod, mul_pow, ← map_pow, ← pow_mul,
    Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  have he : ∑ j ∈ d.support, (j : ℕ) * d j = n := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _
  rw [he, monomial_eq, mul_left_comm]
  rfl

private theorem skew_quotient_cellSchur (q : ℕ+) {G : Diagram} (hG : IsConnectedSkew G)
    (h : coarseSpec (q : ℕ) (SkewGluing.cellSchur G) ≠ 0) :
    ∃ B : Fin (q : ℕ) → Diagram, ∃ _hB : ∀ i, SkewGluing.IsSkew (B i),
      Associated (coarseSpec (q : ℕ) (SkewGluing.cellSchur G))
        (∏ i, SkewGluing.cellSchur (B i)) := by
  obtain ⟨n, P, z, hP⟩ := CornerGluing.IsConnectedSkew.exists_profile_cells hG
  have he : SkewGluing.cellSchur G = P.schur := by
    rw [skewCellSchur_eq_corner hG.1, CornerGluing.cellSchur_eq_profile hG P z hP]
  rw [he, CornerGluing.schur_eq_det_jtMatrix] at h ⊢
  obtain ⟨B, hB, hprod⟩ := skew_quotient_product q P.xi P.zeta P.xi_strictAnti
    P.zeta_strictAnti P.zeta_nonneg h
  refine ⟨B, hB, hprod.trans ?_⟩
  rw [show (∏ i, CornerGluing.cellSchur (B i) (hB i)) = (∏ i, SkewGluing.cellSchur (B i)) from
    Finset.prod_congr rfl fun i _ => (skewCellSchur_eq_corner (hB i)).symm]

/-- If a connected function belongs to the empty-ribbon image, its preimage
is the function of one actual connected quotient component. -/
theorem actual_mate_of_empty_ribbon_image {η : MarkedInner} (hη : IsEmptyMarkedRibbon η)
    {G : Diagram} (hG : IsConnectedSkew G)
    (hIm : SkewGluing.cellSchur G ∈ (compositionMap η).range) :
    ∃ B : Diagram, IsConnectedSkew B ∧
      SkewGluing.cellSchur (η.compose B) = SkewGluing.cellSchur G := by
  classical
  obtain ⟨P, hP⟩ := hIm
  change compositionMap η P = SkewGluing.cellSchur G at hP
  let Φ := compositionMap η
  let q : ℕ+ := ⟨η.E.card, Finset.card_pos.mpr hη.2.2.1.2.1⟩
  let ε := ribbonPhase η
  have hε : ε ≠ 0 := by simp [ε, ribbonPhase]
  let proj := coarseSpec (q : ℕ)
  have hproj : proj.comp Φ = scaleTwist ε := by
    apply algHom_ext
    intro j
    exact coarseSpec_fineRow hη j
  have hcoarse : proj (SkewGluing.cellSchur G) = scaleTwist ε P := by
    rw [← hP, ← AlgHom.comp_apply, hproj]
  have hnon : proj (SkewGluing.cellSchur G) ≠ 0 := by
    rw [hcoarse]
    intro hz
    have he := scaleTwist_injective hε (hz.trans (map_zero _).symm)
    exact (SkewGluing.Plan.MarkFacts.cellSchur_ne_zero hG.1)
      (by rw [← hP, he, map_zero])
  obtain ⟨B, hB, hBQ⟩ := skew_quotient_cellSchur q hG hnon
  let Ξ := Φ.comp (scaleTwist ε⁻¹)
  have hleft : Ξ (proj (SkewGluing.cellSchur G)) = SkewGluing.cellSchur G := by
    rw [hcoarse]
    change Φ (((scaleTwist ε⁻¹).comp (scaleTwist ε)) P) = _
    rw [scaleTwist_inv hε, AlgHom.id_apply]
    exact hP
  have hA := hBQ.map Ξ.toRingHom
  change Associated (Ξ (proj (SkewGluing.cellSchur G))) (Ξ (∏ i, SkewGluing.cellSchur (B i))) at hA
  rw [hleft, map_prod] at hA
  have hp := (SkewRibbonPeriod.irreducible_cellSchur_connected hG).prime
  have hProd (i : Fin (q : ℕ)) :
      Ξ (SkewGluing.cellSchur (B i)) =
        ∏ C ∈ (CornerGluing.edgeComponents (B i)).attach, Ξ (SkewGluing.cellSchur C.val) := by
    rw [skewCellSchur_eq_corner (hB i)]
    unfold CornerGluing.cellSchur
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro C _
    rw [skewCellSchur_eq_corner (CornerGluing.isSkew_component (hB i) C.property),
      CornerGluing.cellSchur_eq_connected
        (CornerGluing.isConnectedSkew_component (hB i) C.property)]
  obtain ⟨i, -, hi⟩ := (hp.dvd_finsetProd_iff _).mp hA.dvd
  rw [hProd] at hi
  obtain ⟨C, -, hC⟩ := (hp.dvd_finsetProd_iff _).mp hi
  have hConn : IsConnectedSkew C.val := CornerGluing.isConnectedSkew_component (hB i) C.property
  have hweight := SkewGluing.isWeightedHomogeneous_cellSchur hConn.1
  change SkewGluing.cellSchur G ∣ Φ (scaleTwist ε⁻¹ (SkewGluing.cellSchur C.val)) at hC
  rw [twist_weight ε⁻¹ hweight, map_mul] at hC
  have hu : IsUnit (Φ (MvPolynomial.C (ε⁻¹ ^ C.val.card))) :=
    ((IsUnit.mk0 _ (pow_ne_zero _ (inv_ne_zero hε))).map MvPolynomial.C).map Φ
  have hD := (hp.dvd_or_dvd hC).resolve_left (fun hd => hp.not_isUnit (isUnit_of_dvd_unit hd hu))
  have hBC : IsConnectedSkew (η.compose C.val) := hη.1.isConnectedSkew_compose hConn
  rw [empty_ribbon_compose hη hConn] at hD
  have ha := hp.irreducible.associated_of_dvd
    (SkewRibbonPeriod.irreducible_cellSchur_connected hBC) hD
  exact ⟨C.val, hConn, by
    rw [skewCellSchur_eq_corner hBC.1, skewCellSchur_eq_corner hG.1]
    apply CornerGluing.cellSchur_eq_of_associated hBC.1 hG.1
    rw [← skewCellSchur_eq_corner hBC.1, ← skewCellSchur_eq_corner hG.1]
    exact ha.symm⟩

private theorem horizontal_empty_ribbon {n : ℕ} (U : Profile n)
    (hU : SkewGluing.GaugeExample.IsRibbon U.cells) :
    IsEmptyMarkedRibbon (SkewGluing.emptyMarkH U.cells) :=
  ⟨SkewGluing.emptyMarkH_isLegal hU.1, ⟨rfl, rfl, rfl⟩, hU⟩

private theorem corner_value_one {n : ℕ} (U : Profile n)
    (hU : SkewGluing.GaugeExample.IsRibbon U.cells) :
    CornerGluing.cellSchur (CornerGluing.diagramInterior U.cells) U.isSkew_cells.interior = 1 := by
  exact ribbon_corner_one hU

private theorem empty_ribbon_image_factor {n : ℕ} (U : Profile n)
    (hU : SkewGluing.GaugeExample.IsRibbon U.cells) {A B : Lambda}
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : A * B ∈ (compositionMap (SkewGluing.emptyMarkH U.cells)).range) :
    A ∈ (compositionMap (SkewGluing.emptyMarkH U.cells)).range := by
  let p : ℕ+ → ℕ+ := fun j => U.topVar * j
  have hp : Function.Injective p := by
    intro i j hij
    apply PNat.coe_injective
    have he := congrArg PNat.val hij
    simp only [p, PNat.mul_coe] at he
    exact mul_left_cancel₀ U.topVar.pos.ne' he
  have ha (j : ℕ+) : ∃ sign : ℕ, ∃ d ∈ supported ℚ {i : ℕ+ | i < p j},
      compositionMap (SkewGluing.emptyMarkH U.cells) (X j) =
        C ((-1 : ℚ) ^ sign) * X (p j) + d := by
    obtain ⟨sign, d, hd, he⟩ := SquareCapRoot.actual_empty_row_affine U j
    rw [corner_value_one U hU, one_pow, mul_one] at he
    refine ⟨sign, d, hd, ?_⟩
    rw [EmptyParentCross.map_empty_eq_rows, aeval_X, he, map_pow, map_neg, map_one]
  choose sign d hd hΦ using ha
  exact triangular_image_factor p hp (fun j => (-1 : ℚ) ^ sign j) d
    (fun j => pow_ne_zero _ (by norm_num)) hd hΦ hA hB hAB

private theorem candidate_corner_in_image {n : ℕ} (U : Profile n)
    (hU : SkewGluing.GaugeExample.IsRibbon U.cells) {Y : Diagram} (hY : IsConnectedSkew Y)
    (hY₂ : 2 ≤ Y.card) :
    κ ((SkewGluing.emptyMarkH U.cells).compose Y) ∈
      (compositionMap (SkewGluing.emptyMarkH U.cells)).range := by
  classical
  let η := SkewGluing.emptyMarkH U.cells
  have hη := horizontal_empty_ribbon U hU
  let H := toCornerMark_isLegal hη.1
  have hs : (toCornerMark η).transportScalar H Y = 1 := by
    have hw : ¬ (toCornerMark η).W.Nonempty := Finset.not_nonempty_empty
    simp only [CornerGluing.MarkedInner.transportScalar, CornerGluing.MarkedInner.normalTheta,
      CornerGluing.MarkedInner.normalA, CornerGluing.MarkedInner.normalB,
      CornerGluing.MarkedInner.normalC, dite_eq_right hw, one_pow, one_mul, mul_one]
    change (CornerGluing.cellSchur (CornerGluing.diagramInterior U.cells)
      U.isSkew_cells.interior) ^ _ = 1
    rw [corner_value_one U hU, one_pow]
  have hYC : CornerGluing.IsConnectedSkew Y := hY
  have htr := SkewPeriodComparison.corner_transport H hYC hY₂
  rw [hs, one_mul, childProduct_eq H hY.1] at htr
  let hg := CornerGluing.IsSkew.interior (hη.1.isConnectedSkew_compose hY).1
  have he := CornerGluing.cellSchur_congr
    (congrArg CornerGluing.diagramInterior (toCornerMark_compose η Y))
    (CornerGluing.IsSkew.interior (H.connected_compose hYC).1) hg
  have hEq := (skewCellSchur_eq_corner hg).trans (he.symm.trans htr)
  change κ (η.compose Y) = _ at hEq
  rw [hEq]
  refine Subalgebra.prod_mem _ ?_
  intro Z hz
  have hZ := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hY.1) hz
  refine ⟨SkewGluing.cellSchur Z, ?_⟩
  change compositionMap η (SkewGluing.cellSchur Z) = SkewGluing.cellSchur (η.compose Z)
  exact empty_ribbon_compose hη hZ

private theorem corner_ne_zero {D : Diagram} (hD : IsConnectedSkew D) : κ D ≠ 0 :=
  SkewGluing.Plan.MarkFacts.cellSchur_ne_zero (CornerGluing.IsSkew.interior hD.1)

private theorem probe_dvd_and_corner_dvd {P G : Diagram} (hG : IsConnectedSkew G)
    (hG₂ : 2 ≤ CornerGluing.span G) {k : ℕ} {c₀ : ℚ} (hc₀ : c₀ ≠ 0)
    (hCurrent : κ G * wDeriv k (SkewGluing.cellSchur P) =
      C c₀ * SkewGluing.cellSchur G * κ P) :
    SkewGluing.cellSchur G ∣ wDeriv k (SkewGluing.cellSchur P) ∧ κ G ∣ κ P := by
  let S := SkewGluing.cellSchur G
  have hp := SkewRibbonPeriod.irreducible_cellSchur_connected hG
  have hlower : ¬ S ∣ κ G := by
    intro h
    rw [show S = _ from skewCellSchur_eq_corner hG.1,
      show κ G = _ from skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hG.1)] at h
    have he := SkewCornerDescent.Matrix.polynomialSpan_le_of_dvd
      (CornerGluing.cellSchur_ne_zero _ _) h
    rw [CornerGluing.polynomialSpan_cellSchur hG] at he
    have hb := CornerGluing.polynomialSpan_cellSchur_le (CornerGluing.diagramInterior G)
      (CornerGluing.IsSkew.interior hG.1)
    have hle := CornerGluing.interior_span_le hG hG₂
    omega
  have hh : S ∣ κ G * wDeriv k (SkewGluing.cellSchur P) := by
    rw [hCurrent]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hκ : κ G ∣ C c₀ * (S * κ P) := by
    rw [← mul_assoc, ← hCurrent]
    exact dvd_mul_right _ _
  have hCu : IsUnit (C c₀ : Lambda) := (IsUnit.mk0 _ hc₀).map C
  exact ⟨(hp.prime.dvd_or_dvd hh).resolve_left hlower,
    (hp.isRelPrime_iff_not_dvd.mpr hlower).symm.dvd_of_dvd_mul_left (hCu.dvd_mul_left.mp hκ)⟩

private theorem area_le_of_high_dvd {P G : Diagram} (hP : IsConnectedSkew P)
    (hG : IsConnectedSkew G) {k : ℕ} (hk : 0 < k)
    (hd : SkewGluing.cellSchur G ∣ wDeriv k (SkewGluing.cellSchur P))
    (h0 : wDeriv k (SkewGluing.cellSchur P) ≠ 0) : G.card ≤ P.card - k := by
  obtain ⟨Q, hQ⟩ := hd
  have hQ0 : Q ≠ 0 := fun h => h0 (by rw [hQ, h, mul_zero])
  have hG0 := (SkewRibbonPeriod.irreducible_cellSchur_connected hG).ne_zero
  have hD := (mixedOp_homogeneous (1 : ℚ) (0 : ℚ) hk
    (SkewGluing.isWeightedHomogeneous_cellSchur hP.1)).1
  have hW : (wDeriv k (SkewGluing.cellSchur P)).IsWeightedHomogeneous SkewGluing.degWeight
      (P.card - k) := by
    simpa only [mixedOp_apply, map_one, map_zero, one_mul, zero_mul, add_zero] using hD
  rw [hQ] at hW
  obtain ⟨d, hd⟩ := exists_isWeightedHomogeneous_of_mul hQ0 hG0 (by rw [mul_comm]; exact hW)
  have he := ((SkewGluing.isWeightedHomogeneous_cellSchur hG.1).mul hd).inj_right
    (mul_ne_zero hG0 hQ0) hW
  omega

noncomputable local instance : Algebra ℚ (FractionRing Lambda) := OreLocalization.instAlgebra

private theorem empty_normalized_one (β : ℕ+ → Lambda) (P : Lambda) :
    SquareCapRoot.normalizedRowEval β 1 P =
      algebraMap Lambda (FractionRing Lambda) (aeval β P) := by
  let ι : Lambda →ₐ[ℚ] FractionRing Lambda :=
    (algebraMap Lambda (FractionRing Lambda)).toRatAlgHom
  change _ = ι (aeval β P)
  have he : SquareCapRoot.normalizedRowEval β 1 = ι.comp (aeval β) := by
    apply algHom_ext
    intro j
    simp [SquareCapRoot.normalizedRowEval, ι]
  exact DFunLike.congr_fun he P

set_option maxHeartbeats 500000 in
-- The single chart coordinate comparison is used at several different rings.
/-- The empty-ribbon branch of `prop:empty-parent-entry`, from the actual coarse
current and normalized source-row witness. Produces a rooted mate, not a
literal decomposition of the source probe. -/
theorem empty_ribbon_skew_quotient_entry {n : ℕ} (U : Profile n)
    (hU : SkewGluing.GaugeExample.IsRibbon U.cells) {P G Y : Diagram}
    (hP : IsConnectedSkew P) (hG : IsConnectedSkew G) (hY : IsConnectedSkew Y)
    (hY₂ : 2 ≤ Y.card) {k J : ℕ} (hk : 0 < k) (hJ : 2 ≤ J)
    (hSpan : CornerGluing.span G = J * CornerGluing.span U.cells)
    (hParent : SkewGluing.cellSchur P =
      SkewGluing.cellSchur ((SkewGluing.emptyMarkH U.cells).compose Y))
    {c₀ : ℚ} (hc₀ : c₀ ≠ 0)
    (hCurrent : κ G * wDeriv k (SkewGluing.cellSchur P) =
      C c₀ * SkewGluing.cellSchur G * κ P)
    (F T : Lambda) (hT : T ≠ 0)
    (hCross :
      let β := (CornerGluing.emptyMarkH U.cells).rowSchur
        (CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells)
      let K := CornerGluing.cellSchur (CornerGluing.diagramInterior U.cells) U.isSkew_cells.interior
      SquareCapRoot.normalizedRowEval β K T *
          algebraMap Lambda (FractionRing Lambda) (SkewGluing.cellSchur G) =
        algebraMap Lambda (FractionRing Lambda) (κ G) * SquareCapRoot.normalizedRowEval β K F) :
    ∃ B : Diagram, IsConnectedSkew B ∧ CornerGluing.span B = J ∧ 2 ≤ B.card ∧
      SkewGluing.cellSchur ((SkewGluing.emptyMarkH U.cells).compose B) =
        SkewGluing.cellSchur G ∧
      ((SkewGluing.emptyMarkH U.cells).compose B).card = G.card ∧
      G.card ≤ P.card - k ∧ G.card < P.card := by
  let η := SkewGluing.emptyMarkH U.cells
  let Φ := compositionMap η
  have hη := horizontal_empty_ribbon U hU
  have hq : 0 < CornerGluing.span U.cells := Finset.card_pos.mpr (hU.1.2.1.image _)
  have hg₂ : 2 ≤ CornerGluing.span G := by
    rw [hSpan]
    exact hJ.trans (Nat.le_mul_of_pos_right _ hq)
  obtain ⟨hDer, hDiv⟩ := probe_dvd_and_corner_dvd hG hg₂ hc₀ hCurrent
  have hCorner := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq hP
    (hη.1.isConnectedSkew_compose hY) hParent
  rw [← skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hP.1),
    ← skewCellSchur_eq_corner (CornerGluing.IsSkew.interior (hη.1.isConnectedSkew_compose hY).1)]
    at hCorner
  change κ P = κ (η.compose Y) at hCorner
  have hPim : κ P ∈ Φ.range := by
    rw [hCorner]
    exact candidate_corner_in_image U hU hY hY₂
  obtain ⟨Q, hQ⟩ := hDiv
  have hQ0 : Q ≠ 0 := fun hz => corner_ne_zero hP (by rw [hQ, hz, mul_zero])
  have hIm := empty_ribbon_image_factor U hU (corner_ne_zero hG) hQ0 (hQ ▸ hPim)
  obtain ⟨R, hR⟩ := hIm
  change Φ R = κ G at hR
  have hPoly : Φ T * SkewGluing.cellSchur G = Φ (R * F) := by
    apply IsFractionRing.injective Lambda (FractionRing Lambda)
    rw [map_mul _ (Φ T), map_mul Φ, map_mul _ (Φ R)]
    have he := hCross
    dsimp only at he
    rw [corner_value_one U hU, empty_normalized_one, empty_normalized_one,
      ← EmptyParentCross.map_empty_eq_rows U, ← hR] at he
    exact he
  obtain ⟨ev, hev⟩ := SquareCapRoot.actual_empty_row_specialization U
  rw [← EmptyParentCross.map_empty_eq_rows U] at hev
  have hGim : SkewGluing.cellSchur G ∈ Φ.range := ⟨ev (SkewGluing.cellSchur G),
    SquareCapRoot.polynomial_preimage_of_cleared_fraction Φ ev hev _ _ _ hT hPoly⟩
  obtain ⟨B, hB, hm⟩ := actual_mate_of_empty_ribbon_image hη hG hGim
  have hchild := hη.1.isConnectedSkew_compose hB
  have he := SkewGluing.span_eq_of_cellSchur_eq hchild hG hm
  change CornerGluing.span (η.compose B) = CornerGluing.span G at he
  have hb := SkewGluing.MarkedInner.span_compose hB hη.1
  have hηE : η.IsLegalEmpty := ⟨hη.1, rfl⟩
  change (CornerGluing.span (η.compose B) : ℤ) =
    (CornerGluing.span B : ℤ) * η.period + η.widthZ at hb
  rw [hηE.width_zero, ← hηE.span_eq, add_zero] at hb
  have hBs : CornerGluing.span B = J := by
    have ht : CornerGluing.span B * CornerGluing.span U.cells = CornerGluing.span G := by
      rw [← he]
      exact_mod_cast hb.symm
    rw [hSpan] at ht
    exact mul_right_cancel₀ hq.ne' ht
  have h0 : wDeriv k (SkewGluing.cellSchur P) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hCurrent
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc₀)
      (SkewRibbonPeriod.irreducible_cellSchur_connected hG).ne_zero)
      (corner_ne_zero hP) hCurrent.symm
  have hArea := area_le_of_high_dvd hP hG hk hDer h0
  have hB₂ : 2 ≤ B.card := by
    rw [← hBs] at hJ
    exact hJ.trans Finset.card_image_le
  have hCard : (η.compose B).card = G.card :=
    (SkewGluing.isWeightedHomogeneous_cellSchur hchild.1).inj_right
      (SkewRibbonPeriod.irreducible_cellSchur_connected hchild).ne_zero
      (hm.symm ▸ SkewGluing.isWeightedHomogeneous_cellSchur hG.1)
  have hPc : 0 < P.card := Finset.card_pos.mpr hP.2.1
  exact ⟨B, hB, hBs, hB₂, hm, hCard, hArea, by omega⟩

end Actual

end SkewPeriodComparison.EmptyParentSkewQuotient
