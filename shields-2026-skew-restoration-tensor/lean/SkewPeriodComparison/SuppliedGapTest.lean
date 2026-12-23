-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/SuppliedGapTest.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/SuppliedGapTest.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/SuppliedGapTest.lean (dependency closure of the cell admission)
import SkewPeriodComparison.AlphaSectionGrid
import SkewPeriodComparison.MixedEndpointAncestry
import SkewPeriodComparison.MixedLongIdentity
import SkewPeriodComparison.ProbeHighRayRealization

/-!
# The supplied row-gap test

The long derivative and the ordinary degree force uniform components in a positive-gap
candidate to occupy single rows. No gauge change is made to either chart.
-/

noncomputable section

namespace SkewPeriodComparison.SuppliedGapTest

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open OutsideDeterminant ProbeHighRayRealization OutsideHighRay

private abbrev corner (C : Diagram) : Lambda := cellSchur (CornerGluing.diagramInterior C)
private abbrev rows (C : Diagram) : ℕ := (C.image Prod.fst).card

private theorem hPos_degree (n : ℕ) : (SkewGluing.hPos n).totalDegree ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [SkewGluing.hPos]
  · let j : ℕ+ := ⟨n, h⟩
    change (SkewGluing.hPos (j : ℕ)).totalDegree ≤ 1
    rw [SkewGluing.hPos_pnat j]
    exact (totalDegree_X (R := ℚ) j).le

private theorem hh_degree (x : ℤ) : (CornerGluing.hh x).totalDegree ≤ 1 := by
  by_cases h : x < 0
  · simp [CornerGluing.hh_of_neg h]
  · rw [CornerGluing.hh, ite_eq_right h]
    exact hPos_degree _

private theorem mixedOp_hh_degree (p ρ : ℚ) {k : ℕ} (hk : 0 < k) (x : ℤ) :
    (mixedOp p ρ k (CornerGluing.hh x)).totalDegree ≤ 1 := by
  by_cases h : x < 0
  · simp [CornerGluing.hh_of_neg h]
  rw [CornerGluing.hh, ite_eq_right h]
  change (mixedOp p ρ k (hPos x.toNat)).totalDegree ≤ 1
  rw [mixedOp_hPos p ρ hk]
  split
  · exact (totalDegree_mul _ _).trans (by
      simpa only [totalDegree_C, zero_add] using hPos_degree (x.toNat - k))
  · simp

private theorem apply_prod_degree {ι : Type*} (δ : Derivation ℚ Lambda Lambda)
    (S : Finset ι) (f : ι → Lambda) (hf : ∀ i ∈ S, (f i).totalDegree ≤ 1)
    (hδ : ∀ i ∈ S, (δ (f i)).totalDegree ≤ 1) :
    (δ (∏ i ∈ S, f i)).totalDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have ht : (∏ j ∈ S, f j).totalDegree ≤ S.card :=
      (totalDegree_finsetProd _ _).trans (by
        simpa using sum_le_sum (g := fun _ => 1) (s := S)
          (fun j hj => hf j (mem_insert_of_mem hj)))
    have hdt := ih (fun j hj => hf j (mem_insert_of_mem hj)) (fun j hj => hδ j (mem_insert_of_mem hj))
    rw [prod_insert hi, Derivation.leibniz, card_insert_of_notMem hi]
    simp only [smul_eq_mul]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by have := hf i (mem_insert_self i S); omega)
    · exact (totalDegree_mul _ _).trans (by have := hδ i (mem_insert_self i S); omega)

private theorem mixedOp_profile_degree {n : ℕ} (P : CornerGluing.Profile n) (p ρ : ℚ)
    {k : ℕ} (hk : 0 < k) : (mixedOp p ρ k P.schur).totalDegree ≤ n + 1 := by
  classical
  change (mixedOp p ρ k (CornerGluing.betaDet P.xi P.zeta)).totalDegree ≤ n + 1
  rw [CornerGluing.betaDet_eq_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro σ _
  rw [map_zsmul]
  refine (totalDegree_smul_le _ _).trans ?_
  simpa only [card_univ, Fintype.card_fin] using
    apply_prod_degree (mixedOp p ρ k) (univ : Finset (Fin (n + 1)))
      (fun i => CornerGluing.hh (P.xi (σ i) - P.zeta i))
      (fun i _ => hh_degree _) (fun i _ => mixedOp_hh_degree p ρ hk _)

private theorem profile_degree {n : ℕ} (P : CornerGluing.Profile n) : P.schur.totalDegree = n + 1 := by
  classical
  change (CornerGluing.betaDet P.xi P.zeta).totalDegree = n + 1
  apply le_antisymm
  · rw [CornerGluing.betaDet_eq_sum]
    apply totalDegree_finsetSum_le
    intro σ _
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
    simpa using (sum_le_sum (s := (univ : Finset (Fin (n + 1))))
      (g := fun _ => 1) (fun i _ => hh_degree (P.xi (σ i) - P.zeta i)))
  · have hc := (CornerGluing.betaDet_extremal P.xi_strictAnti P.zeta_strictAnti
      (fun i => (zeta_lt_xi (P := P) i).le)).1
    have hm : CornerGluing.betaMon P.xi P.zeta ∈ (CornerGluing.betaDet P.xi P.zeta).support :=
      mem_support_iff.mpr (hc.trans_ne one_ne_zero)
    have hd := le_totalDegree hm
    let W : (ℕ+ →₀ ℕ) →+ ℕ := Finsupp.weight (fun _ : ℕ+ => (1 : ℕ))
    have hs : ∀ d : ℕ+ →₀ ℕ, W d = d.sum fun _ e => e := by
      intro d
      simp [W, Finsupp.weight_apply]
    rw [← hs, CornerGluing.betaMon, map_sum] at hd
    have he (i : Fin (n + 1)) : W (CornerGluing.hExp (P.xi i - P.zeta i).toNat) = 1 := by
      rw [P.xi_sub_zeta, Int.toNat_natCast, CornerGluing.hExp, dite_eq_left (P.r_pos i)]
      simp [W, Finsupp.weight_single]
    simpa only [he, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one] using hd

private theorem cellSchur_eq_profile {C : Diagram} {n : ℕ}
    (P : CornerGluing.Profile n) (v : ℤ × ℤ) (hC : C = translate v P.cells) :
    cellSchur C = P.schur := by
  rw [hC, cellSchur_translate, skewCellSchur_eq_corner P.isSkew_cells, CornerGluing.cellSchur_cells]

private theorem cellSchur_degree {C : Diagram} (hC : IsConnectedSkew C) :
    (cellSchur C).totalDegree = rows C := by
  obtain ⟨n, P, v, hp⟩ := CornerGluing.IsConnectedSkew.exists_profile_cells hC
  rw [cellSchur_eq_profile P v hp, profile_degree]
  change n + 1 = (C.image Prod.fst).card
  rw [show C = CornerGluing.translate v P.cells from hp,
    CornerGluing.rowCount_translate, P.rowCount_cells]

private theorem degree_pow {F : Lambda} (hF : F ≠ 0) (n : ℕ) :
    (F ^ n).totalDegree = n * F.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero n hF) hF, ih, Nat.succ_mul]

private theorem interior_rows_of_positive_gaps {n : ℕ} (P : CornerGluing.Profile n)
    (hg : ∀ i, 0 < P.g i) : rows (CornerGluing.diagramInterior P.cells) = n := by
  let key : Fin n → ℤ := fun i => (i : ℕ)
  have he : (CornerGluing.diagramInterior P.cells).image Prod.fst = univ.image key := by
    ext a
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨r, b⟩, hr, rfl⟩
      obtain ⟨i, e, -, -⟩ := (P.mem_interior_cells r b).mp hr
      exact ⟨i, e⟩
    · rintro ⟨i, rfl⟩
      refine ⟨(key i, P.zeta i.castSucc + (i : ℤ)), ?_, rfl⟩
      have hi := P.xi_succ_sub_zeta_castSucc i
      exact (P.mem_interior_cells _ _).mpr ⟨i, rfl, le_rfl, by have := hg i; omega⟩
  unfold rows
  rw [he, card_image_of_injective _ (fun _ _ h => Fin.ext (Int.natCast_inj.mp h)), card_univ,
    Fintype.card_fin]

private theorem one_row_of_long_identity {C V : Diagram} {n : ℕ}
    (hC : IsConnectedSkew C) (P : CornerGluing.Profile n) (v : ℤ × ℤ)
    (hCP : C = translate v P.cells) (hV : IsConnectedSkew V) (hg : ∀ i, 0 < P.g i)
    {k : ℕ} (hk : 0 < k) {p ρ c : ℚ} (hc : c ≠ 0)
    (hLong : mixedOp p ρ k (cellSchur C) = MvPolynomial.C c * cellSchur V ^
      ((CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).card + 1))
    (hcomp : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      cellSchur A = cellSchur V) : rows V = 1 := by
  classical
  let t := (CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).card
  have hrows : rows (CornerGluing.diagramInterior C) = n := by
    change ((CornerGluing.diagramInterior C).image Prod.fst).card = n
    rw [show C = CornerGluing.translate v P.cells from hCP,
      CornerGluing.interior_translate, CornerGluing.rowCount_translate]
    exact interior_rows_of_positive_gaps P hg
  have hr : t * rows V = n := by
    have he := CornerGluing.sum_component_rows (CornerGluing.IsSkew.interior hC.1)
    change (∑ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), rows A) =
      rows (CornerGluing.diagramInterior C) at he
    rw [hrows] at he
    rw [← he]
    rw [sum_congr rfl (fun A hA => (cellSchur_degree (CornerGluing.isConnectedSkew_component
      (CornerGluing.IsSkew.interior hC.1) hA)).symm.trans
        ((congrArg MvPolynomial.totalDegree (hcomp A hA)).trans (cellSchur_degree hV))),
      sum_const, Nat.nsmul_eq_mul]
  have hV0 := (irreducible_cellSchur_connected hV).ne_zero
  have hdeg : (mixedOp p ρ k (cellSchur C)).totalDegree = (t + 1) * rows V := by
    rw [hLong, totalDegree_mul_of_isDomain (C_ne_zero.mpr hc) (pow_ne_zero _ hV0), totalDegree_C,
      zero_add, degree_pow hV0, cellSchur_degree hV]
  have hle := mixedOp_profile_degree P p ρ hk
  rw [← cellSchur_eq_profile P v hCP, hdeg, Nat.add_mul, one_mul, hr] at hle
  have hpos : 0 < rows V := card_pos.mpr (hV.2.1.image _)
  omega

private theorem normalized_component_rows {C : Diagram} {n : ℕ}
    (P : CornerGluing.Profile n) (v : ℤ × ℤ) (hC : C = translate v P.cells)
    (hrow : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), rows A = 1) :
    ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells), rows A = 1 := by
  intro A hA
  have hmem : CornerGluing.translate v A ∈
      CornerGluing.edgeComponents (CornerGluing.diagramInterior C) := by
    rw [show C = CornerGluing.translate v P.cells from hC,
      CornerGluing.interior_translate, CornerGluing.edgeComponents_translate]
    exact mem_image_of_mem _ hA
  have h := hrow _ hmem
  change ((CornerGluing.translate v A).image Prod.fst).card = 1 at h
  rwa [CornerGluing.rowCount_translate] at h

private theorem component_at_cell {D : Diagram} {x : ℤ × ℤ} (hx : x ∈ D) :
    ∃ A ∈ CornerGluing.edgeComponents D, x ∈ A := by
  have h : x ∈ (CornerGluing.edgeComponents D).biUnion id := by
    rw [CornerGluing.biUnion_edgeComponents]
    exact hx
  exact Finset.mem_biUnion.mp h

/-- Two nonadjacent beta rows are strictly separated when every interior component
occupies one row. Equality of beta endpoints would already join two interior rows. -/
private theorem strict_lower_of_single_rows {n : ℕ} (P : CornerGluing.Profile n)
    (hrow : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells),
      rows A = 1) {i j : Fin (n + 1)} (hij : (i : ℕ) + 2 ≤ j) :
    P.xi j < P.zeta i := by
  by_contra! h
  let i₀ : Fin n := ⟨i, by have := j.isLt; omega⟩
  let i₁ : Fin n := ⟨(i : ℕ) + 1, by have := j.isLt; omega⟩
  have h₀ : i₀.castSucc = i := Fin.ext rfl
  have h₁ : i₁.succ ≤ j := Fin.le_iff_val_le_val.mpr hij
  have hx₁ := h.trans (P.xi_strictAnti.antitone h₁)
  have hx₀ := P.xi_strictAnti (show i₀.succ < i₁.succ from Fin.lt_def.mpr (by
    simp [i₀, i₁]))
  have hz := P.zeta_strictAnti (show i₀.castSucc < i₁.castSucc from Fin.lt_def.mpr (by
    simp [i₀, i₁]))
  have hcast : ((i₁ : ℕ) : ℤ) = (i : ℤ) + 1 := by
    change (((i : ℕ) + 1 : ℕ) : ℤ) = _
    push_cast
    rfl
  let b : ℤ := P.zeta i + (i : ℕ)
  have ha : ((i₀ : ℤ), b) ∈ CornerGluing.diagramInterior P.cells := by
    apply (P.mem_interior_cells _ _).mpr
    refine ⟨i₀, rfl, ?_, ?_⟩
    · rw [h₀]
    · change P.zeta i + (i : ℤ) < P.xi i₀.succ + (i : ℤ)
      omega
  have hb : ((i₁ : ℤ), b) ∈ CornerGluing.diagramInterior P.cells := by
    apply (P.mem_interior_cells _ _).mpr
    refine ⟨i₁, rfl, ?_, ?_⟩
    · rw [h₀] at hz
      change P.zeta i₁.castSucc + (i₁ : ℤ) ≤ P.zeta i + (i : ℤ)
      rw [hcast]
      omega
    · change P.zeta i + (i : ℤ) < P.xi i₁.succ + (i₁ : ℤ)
      rw [hcast]
      omega
  obtain ⟨A, hA, hxa⟩ := component_at_cell ha
  obtain ⟨B, hB, hxb⟩ := component_at_cell hb
  have hAB := CornerGluing.component_eq_of_col P.isSkew_cells.interior hA hB hxa hxb rfl
  subst B
  obtain ⟨r, hr⟩ := card_eq_one.mp (hrow A hA)
  have hxa' := mem_image_of_mem Prod.fst hxa
  have hxb' := mem_image_of_mem Prod.fst hxb
  rw [hr, mem_singleton] at hxa' hxb'
  change ((i : ℕ) : ℤ) = r at hxa'
  change ((i : ℕ) : ℤ) + 1 = r at hxb'
  omega

private def skewProfile {n : ℕ} (P : CornerGluing.Profile n) : SkewGluing.Profile n :=
  ⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩

private theorem source_sections_long_enough {D : Diagram} {t : ℕ}
    (B : ProbeOutsideBoard D (t + 1)) (hd : CornerGluing.HasDiscreteInterior D)
    (hlen : ∀ i, 3 ≤ (B.length i : ℕ)) : SeamHigh.SectionsAtLeastThree (skewProfile B.profile) := by
  let P := B.profile
  have hrow : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells),
      rows A = 1 := normalized_component_rows P B.translation B.diagram_eq (fun A hA => by
        obtain ⟨x, rfl⟩ := card_eq_one.mp (hd A hA)
        simp [rows])
  have hlt := fun {i j} => @strict_lower_of_single_rows _ P hrow i j
  have source (i : Fin (B.rows + 1)) (hg : ∀ j : Fin B.rows, j.castSucc = i → 0 < P.g j) :
      P.zeta i ∈ zetaSet P \ xiSet P := by
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
    rintro hz
    obtain ⟨j, _, he⟩ := mem_image.mp hz
    rcases (show (j : ℕ) ≤ i ∨ (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) + 2 ≤ j by omega)
      with hj | hj | hj
    · have hx := xi_le_of_le (P := P) hj
      have hz := zeta_lt_xi (P := P) i
      omega
    · let l : Fin B.rows := ⟨i, by have := j.isLt; omega⟩
      have hli : l.castSucc = i := Fin.ext rfl
      have hlj : l.succ = j := Fin.ext hj.symm
      have h := hg l hli
      have e := P.xi_succ_sub_zeta_castSucc l
      rw [hli, hlj] at e
      omega
    · exact (ne_of_lt (hlt hj)) he
  have sink (j : Fin (B.rows + 1)) (hg : ∀ i : Fin B.rows, i.succ = j → 0 < P.g i) :
      P.xi j ∈ xiSet P \ zetaSet P := by
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
    rintro hz
    obtain ⟨i, _, he⟩ := mem_image.mp hz
    rcases (show (j : ℕ) ≤ i ∨ (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) + 2 ≤ j by omega)
      with hj | hj | hj
    · have hx := zeta_le_of_le (P := P) hj
      have hz := zeta_lt_xi (P := P) j
      omega
    · let l : Fin B.rows := ⟨i, by have := j.isLt; omega⟩
      have hli : l.castSucc = i := Fin.ext rfl
      have hlj : l.succ = j := Fin.ext hj.symm
      have h := hg l hlj
      have e := P.xi_succ_sub_zeta_castSucc l
      rw [hli, hlj] at e
      omega
    · exact (ne_of_gt (hlt hj)) he
  intro i hi hj
  change ∀ j : Fin B.rows, j.succ = i → P.g j = 1 at hi
  change ∀ j : Fin B.rows, j.castSucc = i → P.g j = 1 at hj
  have hdiag := P.xi_sub_zeta i
  change 3 ≤ P.r i
  by_cases h0 : (i : ℕ) = 0
  · let u := (zetaSet P \ xiSet P).orderEmbOfFin B.source_count
    let w := (xiSet P \ zetaSet P).orderEmbOfFin B.sink_count
    have hu : P.zeta i ∈ Set.range u := by
      rw [range_orderEmbOfFin]
      exact source i (fun j h => by rw [hj j h]; decide)
    obtain ⟨j, hj'⟩ := hu
    have hw := orderEmbOfFin_mem _ B.sink_count j
    obtain ⟨l, _, hl⟩ := mem_image.mp (mem_sdiff.mp hw).1
    change P.xi l = w j at hl
    have hd := B.length_eq j
    change (B.length j : ℤ) = w j - u j at hd
    have hmax := xi_le_of_le (P := P) (show (i : ℕ) ≤ l by omega)
    have h := hlen j
    omega
  by_cases hlast : (i : ℕ) = B.rows
  · let u := (zetaSet P \ xiSet P).orderEmbOfFin B.source_count
    let w := (xiSet P \ zetaSet P).orderEmbOfFin B.sink_count
    have hw : P.xi i ∈ Set.range w := by
      rw [range_orderEmbOfFin]
      exact sink i (fun j h => by rw [hi j h]; decide)
    obtain ⟨j, hj'⟩ := hw
    have hu := orderEmbOfFin_mem _ B.source_count j
    obtain ⟨l, _, hl⟩ := mem_image.mp (mem_sdiff.mp hu).1
    change P.zeta l = u j at hl
    have hd := B.length_eq j
    change (B.length j : ℤ) = w j - u j at hd
    have hmin := zeta_le_of_le (P := P) (show (l : ℕ) ≤ i by have := l.isLt; omega)
    have h := hlen j
    omega
  · let a : Fin B.rows := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
    let b : Fin B.rows := ⟨i, by have := i.isLt; omega⟩
    have ha : a.succ = i := Fin.ext (by dsimp [a]; omega)
    have hb : b.castSucc = i := Fin.ext rfl
    have hgap := hlt (i := a.castSucc) (j := b.succ) (by
      change (i : ℕ) - 1 + 2 ≤ (i : ℕ) + 1
      omega)
    have ha' := P.xi_succ_sub_zeta_castSucc a
    have hb' := P.xi_succ_sub_zeta_castSucc b
    rw [ha, hi a ha] at ha'
    rw [hb, hj b hb] at hb'
    omega

private theorem component_eq_actual_row {D A : Diagram} (hD : IsSkew D)
    (hA : A ∈ CornerGluing.edgeComponents D) (hrows : rows A = 1)
    {x : ℤ × ℤ} (hx : x ∈ A) : A = AlphaSectionGrid.actualRow D x.1 := by
  obtain ⟨r, hr⟩ := card_eq_one.mp hrows
  have hx' := mem_image_of_mem Prod.fst hx
  rw [hr, mem_singleton] at hx'
  ext y
  rw [AlphaSectionGrid.actualRow, mem_filter]
  constructor
  · intro hy
    have hy' := mem_image_of_mem Prod.fst hy
    rw [hr, mem_singleton] at hy'
    exact ⟨CornerGluing.component_subset hA hy, hy'.trans hx'.symm⟩
  · rintro ⟨hy, he⟩
    obtain ⟨B, hB, hyB⟩ := component_at_cell hy
    exact (CornerGluing.component_eq_of_row hD hB hA hyB hx he) ▸ hyB

private theorem gaps_eq_of_rows {C : Diagram} {n m : ℕ} (P : CornerGluing.Profile n)
    (v : ℤ × ℤ) (hCP : C = translate v P.cells)
    (hg : ∀ i, 0 < P.g i)
    (hrow : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), rows A = 1)
    (hcard : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), A.card = m) :
    ∀ j, P.g j = m := by
  intro j
  let I := CornerGluing.diagramInterior P.cells
  let l : ℤ := P.zeta j.castSucc + j
  let u : ℤ := P.xi j.succ + j
  let x : ℤ × ℤ := ((j : ℤ), l)
  have hlen : u - l = P.g j := by
    dsimp only [u, l]
    have := P.xi_succ_sub_zeta_castSucc j
    omega
  have hx : x ∈ I :=
    (P.mem_interior_cells _ _).mpr ⟨j, rfl, le_rfl, by have := hg j; omega⟩
  obtain ⟨A, hA, hxA⟩ := component_at_cell hx
  have h := component_eq_actual_row P.isSkew_cells.interior hA
    (normalized_component_rows P v hCP hrow A hA) hxA
  have he : AlphaSectionGrid.actualRow I x.1 =
      (Ico l u).image (fun b : ℤ => ((j : ℤ), b)) := by
    ext ⟨a, b⟩
    simp only [AlphaSectionGrid.actualRow, mem_filter, mem_image, mem_Ico, Prod.mk.injEq]
    change ((a, b) ∈ CornerGluing.diagramInterior P.cells ∧ a = (j : ℤ)) ↔ _
    rw [P.mem_interior_cells]
    constructor
    · rintro ⟨⟨i, hi, hb, hb'⟩, ha⟩
      have hij : i = j := Fin.ext (Int.natCast_inj.mp (hi.trans ha))
      subst i
      exact ⟨b, ⟨hb, hb'⟩, ha.symm, rfl⟩
    · rintro ⟨b', ⟨hb, hb'⟩, ha, rfl⟩
      exact ⟨⟨j, ha, hb, hb'⟩, ha.symm⟩
  have hA' : CornerGluing.translate v A ∈
      CornerGluing.edgeComponents (CornerGluing.diagramInterior C) := by
    rw [show C = CornerGluing.translate v P.cells from hCP,
      CornerGluing.interior_translate, CornerGluing.edgeComponents_translate]
    exact mem_image_of_mem _ hA
  have hc := hcard _ hA'
  change (GluingCore.translate v A).card = m at hc
  rw [GluingCore.card_translate, h, he, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Int.card_Ico, hlen, Int.toNat_natCast] at hc
  exact hc

private theorem board_row_lengths {C : Diagram} {t n : ℕ}
    (B : ProbeOutsideBoard C (t + 1)) (hrows : rows C = t + 1)
    (P : CornerGluing.Profile n) (v : ℤ × ℤ) (hCP : C = translate v P.cells) :
    (univ : Finset (Fin (t + 1))).val.map (fun i => (B.length i : ℕ)) = P.rowMultiset := by
  classical
  have hn : B.rows + 1 = t + 1 := by
    have he := hrows
    change (C.image Prod.fst).card = t + 1 at he
    rwa [show C = CornerGluing.translate B.translation B.profile.cells from B.diagram_eq,
      CornerGluing.rowCount_translate, B.profile.rowCount_cells] at he
  let Xs := xiSet B.profile
  let Zs := zetaSet B.profile
  have hXs : Xs.card = t + 1 := by
    simp only [Xs, xiSet, card_image_of_injective _ B.profile.xi_strictAnti.injective,
      card_univ, Fintype.card_fin, hn]
  have hd : Disjoint Xs Zs := by
    rw [disjoint_iff_inter_eq_empty]
    apply card_eq_zero.mp
    have h := card_sdiff_add_card_inter Xs Zs
    have hcount := B.sink_count
    change (Xs \ Zs).card = t + 1 at hcount
    rw [hcount, hXs] at h
    omega
  let j (i : Fin (t + 1)) : Fin (B.rows + 1) := (Fin.cast hn.symm i).rev
  have hj : StrictAnti j := by
    intro x y hxy
    exact Fin.rev_strictAnti (Fin.lt_def.mpr (Fin.lt_def.mp hxy))
  have hjSurj : Function.Surjective j := by
    intro i
    exact ⟨Fin.cast hn i.rev, by simp [j]⟩
  have hx : (fun i => B.profile.xi (j i)) =
      ⇑((Xs \ Zs).orderEmbOfFin B.sink_count) :=
    orderEmbOfFin_unique B.sink_count (fun i => by
      rw [Finset.sdiff_eq_self_iff_disjoint.mpr hd]; exact mem_image_of_mem _ (mem_univ _))
      (B.profile.xi_strictAnti.comp hj)
  have hz : (fun i => B.profile.zeta (j i)) =
      ⇑((Zs \ Xs).orderEmbOfFin B.source_count) :=
    orderEmbOfFin_unique B.source_count (fun i => by
      rw [Finset.sdiff_eq_self_iff_disjoint.mpr hd.symm]; exact mem_image_of_mem _ (mem_univ _))
      (B.profile.zeta_strictAnti.comp hj)
  have hlen (i) : (B.length i : ℕ) = B.profile.r (j i) := by
    have h := B.length_eq i
    change (B.length i : ℤ) = (Xs \ Zs).orderEmbOfFin B.sink_count i -
      (Zs \ Xs).orderEmbOfFin B.source_count i at h
    rw [← congrFun hx i, ← congrFun hz i, B.profile.xi_sub_zeta] at h
    exact_mod_cast h
  have he : B.profile.schur = P.schur :=
    (cellSchur_eq_profile B.profile B.translation B.diagram_eq).symm.trans
      (cellSchur_eq_profile P v hCP)
  calc
    _ = (univ : Finset (Fin (t + 1))).val.map (B.profile.r ∘ j) := by
      congr 1
      funext i
      exact hlen i
    _ = B.profile.rowMultiset := by
      have hj' : (univ : Finset (Fin (t + 1))).image j = univ := by
        ext y
        obtain ⟨i, rfl⟩ := hjSurj y
        simp
      rw [← Multiset.map_map, ← image_val_of_injOn hj.injective.injOn, hj']
      rfl
    _ = _ := (CornerGluing.Profile.rows_eq_of_schur_eq he).2

private theorem long_identity {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χω χη : Lambda} {ρω ρη : ℚ} (hωCov : WeightedCov ω χω ρω)
    (hηCov : WeightedCov η χη ρη) (hphase : |ρω| < (ω.period : ℚ))
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hV : IsConnectedSkew V) (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {n : ℕ} (P : SkewGluing.Profile n) (v : ℤ × ℤ) (hDP : D = translate v P.cells)
    (hS : SeamHigh.SectionsAtLeastThree P) (hdis : CornerGluing.HasDiscreteInterior D)
    (ht : (CornerGluing.diagramInterior D).Nonempty) :
    ∃ c : ℚ, 0 < span C - span V ∧ c ≠ 0 ∧
      corner V * mixedOp (η.period : ℚ) ρη (span C - span V) (cellSchur C) =
        MvPolynomial.C c * cellSchur V * corner C := by
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ := ht
    have he := (congrArg CornerGluing.diagramInterior hDP).trans
      (CornerGluing.interior_translate (toCornerProfile P).cells v)
    rw [he, CornerGluing.mem_translate] at hx
    obtain ⟨j, _, _, _⟩ := ((toCornerProfile P).mem_interior_cells _ _).mp hx
    exact Fin.elim0 j
  | succ n =>
    obtain ⟨_, hk, _, _, _, _, _, _, hc, _, hLong⟩ :=
      MixedLongIdentity.long_high_identity_of_actual_source hω hη hωCov hηCov hphase
        hD hC hV hPar hinner P v hDP hS hdis ht
    exact ⟨_, hk, hc, hLong⟩

/-- `lem:supplied-gap-test` on the supplied charts. The strict-entry inputs are the actual
source section grid and the buffered spacing of the maximal-span candidate components.
The long identity proves the ribbon condition before fine response matching. -/
theorem supplied_gap_test {ω η : MarkedInner} {D C V : Diagram}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hC : IsConnectedSkew C)
    {χω χη : Lambda} {ρω ρη : ℚ}
    (hωCov : WeightedCov ω χω ρω) (hηCov : WeightedCov η χη ρη)
    (hphase : |ρω| < (ω.period : ℚ))
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (hV : IsConnectedSkew V) (hV₂ : 2 ≤ V.card)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    (hcomp : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      cellSchur A = cellSchur V)
    (hspace : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      span A = span V → ∀ x ∈ A, (span V : ℤ) < content x - minContent C ∧
        content x - minContent C + 1 < (span C : ℤ) - span V)
    {a b n : ℕ} (hb : 2 ≤ b) (hclock : b * ω.period.toNat = a * η.period.toNat)
    (W : BandLattice) (B : ProbeOutsideBoard D (W.t + 1)) (hG : SectionGrid W B)
    (hWa : W.a = b) (hWm : W.m = 1)
    (hDt : (CornerGluing.diagramInterior D).card = W.t)
    (P : CornerGluing.Profile n) (v : ℤ × ℤ) (hCP : C = translate v P.cells) :
    let I := CornerGluing.edgeComponents (CornerGluing.diagramInterior C)
    (∀ i, 3 ≤ (B.length i : ℕ)) ∧
      SeamHigh.SectionsAtLeastThree (skewProfile B.profile) ∧
      Plan.IsRibbon V ∧ I.card = W.t ∧ corner C = cellSchur V ^ W.t ∧
      (∀ x ∈ CornerGluing.diagramInterior C,
        (span V : ℤ) < content x - minContent C ∧
          content x - minContent C + 1 < (span C : ℤ) - span V) ∧
      ((∀ j, 0 < P.g j) →
        (∀ A ∈ I, ∃ r : ℤ, A = AlphaSectionGrid.actualRow (CornerGluing.diagramInterior C) r ∧
          A.card = span V) ∧
        (∀ j, P.g j = span V) ∧
        (∀ i j : Fin (n + 1), (i : ℕ) + 2 ≤ j → P.xi j < P.zeta i) ∧
        P.rowMultiset =
          (univ : Finset (Fin (W.t + 1))).val.map
            (fun i : Fin (W.t + 1) => span V + a * W.k (i : ℕ))) ∧
      ((¬ ∀ j, 0 < P.g j) →
        ∃ j : Fin n, P.g j = 0 ∧ GluingCore.rowOverlap C (v.1 + (j : ℕ)) = 1) := by
  classical
  let I := CornerGluing.edgeComponents (CornerGluing.diagramInterior C)
  let t := I.card
  have ht : 0 < t := card_pos.mpr ⟨V, hVmem⟩
  have hDpos : (CornerGluing.diagramInterior D).Nonempty :=
    card_pos.mp (hDt.symm ▸ W.t_pos)
  have h3 (i : Fin (W.t + 1)) : 3 ≤ (B.length i : ℕ) := by
    have h := Nat.mul_le_mul_left b (show 1 ≤ W.k i from W.k_pos i)
    rw [Nat.mul_one] at h
    rw [hG.diagonal, hWm, hWa]
    omega
  have hS := source_sections_long_enough B hdis h3
  obtain ⟨c, hk, hc, hLong⟩ := long_identity hω hη hωCov hηCov hphase
    B.connected hC hV hPar hinner (skewProfile B.profile) B.translation
    B.diagram_eq hS hdis hDpos
  have hk' : ((span C - span V : ℕ) : ℤ) = (span C : ℤ) - span V := by omega
  obtain ⟨hVR, hκ⟩ := MixedEndpointAncestry.uniform_ribbon_of_strict_max_spacing hC hV hV₂
    hk hk' (η.period : ℚ) ρη hc hLong hspace hcomp
  change corner C = cellSchur V ^ t at hκ
  have hm : 0 < span V := card_pos.mpr (hV.2.1.image _)
  let m : ℕ+ := ⟨span V, hm⟩
  have hRibbon (A : Diagram) (hA : A ∈ I) : Plan.IsRibbon A := by
    have hAc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hA
    exact ⟨hAc, (SkewGluing.card_eq_of_cellSchur_eq hV hAc.1 (hcomp A hA)).trans
      (hVR.2.trans (span_eq_of_cellSchur_eq hAc hV (hcomp A hA)).symm)⟩
  obtain ⟨F, hFb, hFl⟩ := ProbeOutsideGeometry.exists_fine_board_of_uniform_ribbons hC hVR
    (fun A hA => ⟨hRibbon A hA, hcomp A hA⟩) ht
  have hΦ : compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur ω.E := by
    rw [compositionMap_cellSchur hη hV, hinner]
  have hPivot : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m := by
    have h₁ := hω.1.span_eq
    have h₂ := MarkedInner.span_compose hV hη
    rw [span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV) hω.1.1 hinner] at h₂
    apply PNat.eq
    simp only [pv_coe, periodPNat_coe, PNat.one_coe, one_mul]
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [Int.toNat_of_nonneg hω.period_pos.le, Int.toNat_of_nonneg hη.period_pos.le]
    exact h₁.symm.trans h₂
  have hBb (i : Fin W.t) : B.entry i.succ i.castSucc = X 1 := by
    apply B.singleton_entry i.succ i.castSucc
    change outsideSink B i.castSucc = outsideSource B i.succ + 1
    have e := hG.band i
    rw [hWm, Nat.cast_one] at e
    omega
  have hdB (i j : Fin (W.t + 1)) (h : (j : ℕ) + 1 = i) : X 1 ∣ B.entry i j := by
    obtain ⟨l, hl⟩ := ProbeOutsideGeometry.lower_entry_eq_of_succ B (fun _ => X 1) hBb i j h
    rw [hl]
  have hdF (i j : Fin (t + 1)) (h : (j : ℕ) + 1 = i) : cellSchur V ∣ F.entry i j := by
    rw [hFb i j h]
  have hmatch := probe_outside_response_matching hω hη hPivot B F hPar hΦ hdB hdF
    (fun i => show (1 : ℕ) < (B.length i : ℕ) from (by have := h3 i; omega))
    (fun j => hFl j)
  have htEq : I.card = W.t := by
    have h := Multiset.card_eq_card_of_rel hmatch
    simp only [Finset.card_val, card_univ, Fintype.card_fin] at h
    change W.t + 1 = I.card + 1 at h
    omega
  have hcollar (x : ℤ × ℤ) (hx : x ∈ CornerGluing.diagramInterior C) :
      (span V : ℤ) < content x - minContent C ∧
        content x - minContent C + 1 < (span C : ℤ) - span V := by
    obtain ⟨A, hA, hxA⟩ := component_at_cell hx
    exact hspace A hA (span_eq_of_cellSchur_eq
      (CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hA) hV
      (hcomp A hA)) x hxA
  refine ⟨h3, hS, hVR, htEq, htEq ▸ hκ, hcollar, ?_, ?_⟩
  · intro hg
    have hL : mixedOp (η.period : ℚ) ρη (span C - span V) (cellSchur C) =
        MvPolynomial.C c * cellSchur V ^ (t + 1) := by
      change cellSchur (CornerGluing.diagramInterior V) * _ =
        MvPolynomial.C c * cellSchur V * corner C at hLong
      rw [interior_ribbon hVR, cellSchur_empty, one_mul, hκ, mul_assoc, ← pow_succ'] at hLong
      exact hLong
    have hRV := one_row_of_long_identity hC P v hCP hV hg hk hc hL hcomp
    have hrow (A : Diagram) (hA : A ∈ I) : rows A = 1 :=
      (cellSchur_degree (hRibbon A hA).1).symm.trans
        ((congrArg totalDegree (hcomp A hA)).trans ((cellSchur_degree hV).trans hRV))
    have hcard (A : Diagram) (hA : A ∈ I) : A.card = span V :=
      (hRibbon A hA).2.trans (span_eq_of_cellSchur_eq (hRibbon A hA).1 hV (hcomp A hA))
    have hCN : rows C = t + 1 := by
      change (C.image Prod.fst).card = _
      rw [show C = CornerGluing.translate v P.cells from hCP,
        CornerGluing.rowCount_translate, P.rowCount_cells]
      have e := CornerGluing.sum_component_rows (CornerGluing.IsSkew.interior hC.1)
      change (∑ A ∈ I, rows A) = ((CornerGluing.diagramInterior C).image Prod.fst).card at e
      rw [sum_congr rfl hrow, sum_const, Nat.nsmul_eq_mul, mul_one] at e
      rw [show C = CornerGluing.translate v P.cells from hCP,
        CornerGluing.interior_translate, CornerGluing.rowCount_translate] at e
      have he : ((CornerGluing.diagramInterior P.cells).image Prod.fst).card = n :=
        interior_rows_of_positive_gaps P hg
      exact congrArg (· + 1) (e.trans he).symm
    refine ⟨fun A hA => ?_, gaps_eq_of_rows P v hCP hg hrow hcard,
      fun _ _ hh => strict_lower_of_single_rows P (normalized_component_rows P v hCP hrow) hh, ?_⟩
    · obtain ⟨x, hx⟩ := (hRibbon A hA).1.2.1
      exact ⟨x.1, component_eq_actual_row (CornerGluing.IsSkew.interior hC.1) hA
        (hrow A hA) hx, hcard A hA⟩
    · rw [← board_row_lengths F hCN P v hCP]
      have hrel : Multiset.Rel
          (fun (i : Fin (W.t + 1)) (j : Fin (t + 1)) =>
            span V + a * W.k (i : ℕ) = (F.length j : ℕ))
          (univ : Finset (Fin (W.t + 1))).val (univ : Finset (Fin (t + 1))).val := by
        refine hmatch.mono fun i _ j _ hij => ?_
        have e := congrArg PNat.val hij.1
        have e₀ := congrArg PNat.val hPivot
        simp only [pv_coe, periodPNat_coe, PNat.one_coe, one_mul] at e e₀
        have hi := hG.diagonal i
        rw [hWm, hWa] at hi
        have he₁ : b * W.k i * ω.period.toNat = a * W.k i * η.period.toNat := by
          rw [Nat.mul_right_comm b, hclock, Nat.mul_right_comm a]
        rw [hi, Nat.add_mul, one_mul, he₁] at e
        have he₂ : (span V + a * W.k i) * η.period.toNat =
            (F.length j : ℕ) * η.period.toNat := by
          rw [Nat.add_mul]
          change (m : ℕ) * η.period.toNat + (a * W.k i) * η.period.toNat = _
          omega
        exact Nat.eq_of_mul_eq_mul_right (by have := hη.period_pos; omega) he₂
      exact (Multiset.rel_eq.mp (Multiset.rel_map.mpr hrel)).symm
  · intro hn
    push Not at hn
    obtain ⟨j, hj⟩ := hn
    use j, (show P.g j = 0 by omega)
    rw [hCP]
    have e := GluingCore.rowOverlap_translate_cells P.toGluing v j
    exact e.trans (by change P.g j + 1 = 1; omega)

end SkewPeriodComparison.SuppliedGapTest
