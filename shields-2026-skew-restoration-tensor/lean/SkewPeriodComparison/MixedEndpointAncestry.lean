-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/MixedEndpointAncestry.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/MixedEndpointAncestry.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/MixedEndpointAncestry.lean (dependency closure of the cell admission)
import SkewPeriodComparison.MixedRibbonObstruction
import SkewPeriodComparison.EndpointCofactor
import SkewGluing.OlsonHarris.Plan.MurnaghanNakayama.RowMoveDet

/-!
# Endpoint ancestry from Jacobi–Trudi cofactors

The geometric and divisibility arguments of `lem:endpoint-ancestry`. Beta contents are
zero-based: the common high-cofactor band is `[m, N-m)`. A middle component is retained
with both adjacent diagonals in that band.
-/

noncomputable section

namespace SkewPeriodComparison.MixedEndpointAncestry

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open SkewGluing.Plan

private abbrev corner (D : Diagram) := cellSchur (CornerGluing.diagramInterior D)

/-- The actual beta diagram of the minor deleting row `i` and column `j`. -/
def cofactorCells {n : ℕ} (P : CornerGluing.Profile n) (i j : Fin (n + 1)) : Diagram :=
  Finset.univ.biUnion fun k : Fin n =>
    (Ico (P.zeta (j.succAbove k) + k) (P.xi (i.succAbove k) + k)).image fun b => ((k : ℤ), b)

private theorem mem_cofactorCells {n : ℕ} (P : CornerGluing.Profile n) (i j : Fin (n + 1))
    (a b : ℤ) : (a, b) ∈ cofactorCells P i j ↔ ∃ k : Fin n, (k : ℤ) = a ∧
      P.zeta (j.succAbove k) + k ≤ b ∧ b < P.xi (i.succAbove k) + k := by
  simp only [cofactorCells, mem_biUnion, mem_univ, true_and, mem_image, mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨k, c, ⟨hl, hu⟩, rfl, rfl⟩
    exact ⟨k, rfl, hl, hu⟩
  · rintro ⟨k, rfl, hl, hu⟩
    exact ⟨k, b, ⟨hl, hu⟩, rfl, rfl⟩

/-- Every row interval in the arbitrary cofactor agrees with the corner cofactor between
the deleted beta endpoints. Both statements compare membership of the same literal cell. -/
theorem cofactor_agrees_on_band {n : ℕ} (P : CornerGluing.Profile n) (i j : Fin (n + 1))
    {x : ℤ × ℤ} (hl : P.zeta j ≤ content x) (hu : content x < P.xi i) :
    x ∈ cofactorCells P i j ↔ x ∈ CornerGluing.diagramInterior P.cells := by
  obtain ⟨a, b⟩ := x
  change P.zeta j ≤ b - a at hl
  change b - a < P.xi i at hu
  rw [mem_cofactorCells, P.mem_interior_cells]
  refine exists_congr fun k => and_congr_right fun hk => ?_
  have hL : P.zeta (j.succAbove k) + k ≤ b ↔ P.zeta k.castSucc + k ≤ b := by
    by_cases hs : k.castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ hs]
    · have hle : j ≤ k.castSucc := le_of_not_gt hs
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      have hz := P.zeta_strictAnti.antitone hle
      have hz' := P.zeta_strictAnti.antitone (show j ≤ k.succ from hle.trans k.castSucc_le_succ)
      omega
  have hU : b < P.xi (i.succAbove k) + k ↔ b < P.xi k.succ + k := by
    by_cases hs : k.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ hs]
      have hi : k.succ ≤ i := Fin.castSucc_lt_iff_succ_le.mp hs
      have hx := P.xi_strictAnti.antitone hi
      have hx' := P.xi_strictAnti.antitone (show k.castSucc ≤ i from k.castSucc_le_succ.trans hi)
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hs)]
  exact and_congr hL hU

/-- The two endpoints of a high entry enclose the common band `[m,N-m)`. -/
theorem cofactor_agrees_on_middle {n m : ℕ} (P : CornerGluing.Profile n)
    (i j : Fin (n + 1)) (hh : P.xi 0 - m ≤ P.xi i - P.zeta j)
    {x : ℤ × ℤ} (hl : (m : ℤ) ≤ content x) (hu : content x < P.xi 0 - m) :
    x ∈ cofactorCells P i j ↔ x ∈ CornerGluing.diagramInterior P.cells := by
  have hx := P.xi_strictAnti.antitone (Fin.zero_le i)
  have hz := P.zeta_nonneg j
  exact cofactor_agrees_on_band P i j (by omega) (by omega)

private theorem cellAdj_content_dist {x y : ℤ × ℤ} (h : CellAdj x y) :
    content x - 1 ≤ content y ∧ content y ≤ content x + 1 := by
  rw [cellAdj_iff] at h
  unfold content
  rcases h with ⟨h, e | e⟩ | ⟨h, e | e⟩ <;> omega

/-- The entire closed edge neighborhood stays in the guaranteed band. The use of both
neighboring diagonals prevents a new endpoint cell from joining a retained component. -/
def BufferedMiddle (m : ℕ) (N : ℤ) (A : Diagram) : Prop :=
  ∀ x ∈ A, (m : ℤ) < content x ∧ content x + 1 < N - m

/-- Literal component transport across cell agreement on its closed edge neighborhood. -/
private theorem component_of_local_agreement {D E A : Diagram}
    (hA : A ∈ CornerGluing.edgeComponents D)
    (hEq : ∀ x, (x ∈ A ∨ ∃ y ∈ A, CellAdj y x) → (x ∈ E ↔ x ∈ D)) :
    A ∈ CornerGluing.edgeComponents E := by
  classical
  have hAc := CornerGluing.isEdgeConnected_component hA
  obtain ⟨a, ha⟩ := hAc.1
  have hsub : A ⊆ E := fun x hx => (hEq x (Or.inl hx)).2 (CornerGluing.component_subset hA hx)
  have step {x y : ℤ × ℤ} (hx : x ∈ A) (hy : y ∈ E) (hxy : CellAdj x y) : y ∈ A := by
    have hd := (hEq y (Or.inr ⟨x, hx, hxy⟩)).mp hy
    rw [CornerGluing.component_eq_of_mem hA hx, mem_filter]
    exact ⟨hd, Relation.ReflTransGen.single ⟨CornerGluing.component_subset hA hx, hd, hxy⟩⟩
  refine CornerGluing.mem_edgeComponents.mpr ⟨a, hsub ha, ?_⟩
  ext x
  rw [mem_filter]
  constructor
  · intro hx
    exact ⟨hsub hx, SkewGluing.DiagReach.mono hsub (hAc.2 a ha x hx)⟩
  · rintro ⟨-, hr⟩
    induction hr with
    | refl => exact ha
    | tail _ hlast ih => exact step ih hlast.2.1 hlast.2.2

/-- Every buffered middle component occurs whole in every high cofactor diagram. -/
theorem high_cofactor_component {n m : ℕ} (P : CornerGluing.Profile n)
    (i j : Fin (n + 1)) (hh : P.xi 0 - m ≤ P.xi i - P.zeta j)
    {A : Diagram} (hA : A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells))
    (hb : BufferedMiddle m (P.xi 0) A) :
    A ∈ CornerGluing.edgeComponents (cofactorCells P i j) := by
  apply component_of_local_agreement hA
  intro x hx
  apply cofactor_agrees_on_middle P i j hh
  · rcases hx with hx | ⟨y, hy, hadj⟩
    · have h := (hb x hx).1
      omega
    · have h := (hb y hy).1
      have h' := (cellAdj_content_dist hadj).1
      omega
  · rcases hx with hx | ⟨y, hy, hadj⟩
    · have h := (hb x hx).2
      omega
    · have h := (hb y hy).2
      have h' := (cellAdj_content_dist hadj).2
      omega

/-- Only Hall terms at the exact shift can have a high cofactor whose deleted beta
endpoints do not strictly enclose the unbuffered middle. There is at most one term
of each endpoint type. -/
theorem high_cofactor_boundary_indices {n m : ℕ} (P : CornerGluing.Profile n)
    (i j : Fin (n + 1)) (hh : P.xi 0 - m ≤ P.xi i - P.zeta j)
    (hn : ¬ (P.zeta j < (m : ℤ) ∧ P.xi 0 - m < P.xi i)) :
    (i = 0 ∧ P.zeta j = m) ∨ (j = Fin.last n ∧ P.xi i = P.xi 0 - m) := by
  have hx := P.xi_strictAnti.antitone (Fin.zero_le i)
  have hz := P.zeta_nonneg j
  by_cases hl : P.zeta j < (m : ℤ)
  · have hr : P.xi i ≤ P.xi 0 - m := le_of_not_gt fun h => hn ⟨hl, h⟩
    have he : P.zeta j = P.zeta (Fin.last n) := by rw [P.zeta_last]; omega
    exact Or.inr ⟨P.zeta_strictAnti.injective he, by omega⟩
  · have hm : (m : ℤ) ≤ P.zeta j := le_of_not_gt hl
    have he : P.xi i = P.xi 0 := by omega
    exact Or.inl ⟨P.xi_strictAnti.injective he, by omega⟩

/-- Above the exact Hall threshold, no extra buffer is needed for a component to
survive whole. Both neighbors still lie within the deleted beta endpoints. -/
theorem strict_high_cofactor_unbuffered_component {n m : ℕ} (P : CornerGluing.Profile n)
    (i j : Fin (n + 1)) (hh : P.xi 0 - m < P.xi i - P.zeta j)
    {A : Diagram} (hA : A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells))
    (hm : ∀ x ∈ A, (m : ℤ) ≤ content x ∧ content x < P.xi 0 - m) :
    A ∈ CornerGluing.edgeComponents (cofactorCells P i j) := by
  have hx := P.xi_strictAnti.antitone (Fin.zero_le i)
  have hz := P.zeta_nonneg j
  apply component_of_local_agreement hA
  intro x h
  rcases h with h | ⟨y, hy, hadj⟩
  · obtain ⟨hl, hu⟩ := hm x h
    exact cofactor_agrees_on_band P i j (by omega) (by omega)
  · obtain ⟨hl, hu⟩ := hm y hy
    obtain ⟨h₁, h₂⟩ := cellAdj_content_dist hadj
    exact cofactor_agrees_on_band P i j (by omega) (by omega)

private theorem component_product {D : Diagram} (hD : IsSkew D) :
    cellSchur D = ∏ A ∈ CornerGluing.edgeComponents D, cellSchur A := by
  rw [SkewGluing.cellSchur_eq_prod hD]
  refine prod_congr rfl fun A hA => ?_
  exact (SkewGluing.cellSchur_of_isConnectedSkew
    (CornerGluing.isConnectedSkew_component hD hA)).symm

private theorem cofactorDet_eq {n : ℕ} (P : CornerGluing.Profile n) (i j : Fin (n + 1))
    (hdom : ∀ k, P.zeta (j.succAbove k) ≤ P.xi (i.succAbove k)) :
    IsSkew (cofactorCells P i j) ∧
      CornerGluing.betaDet (P.xi ∘ i.succAbove) (P.zeta ∘ j.succAbove) =
        cellSchur (cofactorCells P i j) := by
  cases n with
  | zero =>
    have h0 : cofactorCells P i j = ∅ := by simp [cofactorCells]
    rw [h0, cellSchur_empty]
    exact ⟨by simp [IsSkew], Matrix.det_fin_zero⟩
  | succ n =>
    have hξ := P.xi_strictAnti.comp_strictMono (Fin.strictMono_succAbove i)
    have hζ := P.zeta_strictAnti.comp_strictMono (Fin.strictMono_succAbove j)
    have hn (k : Fin (n + 1)) : 0 ≤ (P.zeta ∘ j.succAbove) k := P.zeta_nonneg _
    have he : cofactorCells P i j = CornerGluing.betaCells (P.xi ∘ i.succAbove)
        (P.zeta ∘ j.succAbove) := rfl
    have hs : IsSkew (cofactorCells P i j) := by
      rw [he, CornerGluing.betaCells_eq_skewDiagram hξ hζ hn]
      exact CornerGluing.isSkew_skewDiagram _ _
    refine ⟨hs, ?_⟩
    have h := CornerGluing.betaDet_eq_cellSchur hξ hζ hn hdom
    rw [cornerCellSchur_eq, ← he] at h
    exact h

private theorem cofactorDet_zero {n : ℕ} (P : CornerGluing.Profile n)
    (i j : Fin (n + 1)) {k : Fin n} (hk : P.xi (i.succAbove k) < P.zeta (j.succAbove k)) :
    CornerGluing.betaDet (P.xi ∘ i.succAbove) (P.zeta ∘ j.succAbove) = 0 := by
  have hξ := P.xi_strictAnti.comp_strictMono (Fin.strictMono_succAbove i)
  have hζ := P.zeta_strictAnti.comp_strictMono (Fin.strictMono_succAbove j)
  change MN.jtDet (P.xi ∘ i.succAbove) (P.zeta ∘ j.succAbove) = 0
  exact MN.jtDet_eq_zero_of_lt _ _ hξ.antitone hζ.antitone k hk

/-- All buffered middle components divide the same cofactor as a product. Using a
subset of the actual component set retains repetitions of equal component functions. -/
theorem middle_product_dvd_high_cofactor {n m : ℕ} (P : CornerGluing.Profile n)
    (i j : Fin (n + 1)) (hh : P.xi 0 - m ≤ P.xi i - P.zeta j)
    (M : Finset Diagram)
    (hM : M ⊆ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells))
    (hbuf : ∀ A ∈ M, BufferedMiddle m (P.xi 0) A) :
    (∏ A ∈ M, cellSchur A) ∣
      CornerGluing.betaDet (P.xi ∘ i.succAbove) (P.zeta ∘ j.succAbove) := by
  classical
  by_cases hdom : ∀ k, P.zeta (j.succAbove k) ≤ P.xi (i.succAbove k)
  · obtain ⟨hs, he⟩ := cofactorDet_eq P i j hdom
    rw [he, component_product hs]
    exact prod_dvd_prod_of_subset M _ _ fun A hA =>
      high_cofactor_component P i j hh (hM hA) (hbuf A hA)
  · push Not at hdom
    obtain ⟨k, hk⟩ := hdom
    rw [cofactorDet_zero P i j hk]
    exact dvd_zero _

private theorem mixedOp_hh_zero_of_lt {k : ℕ} (hk : 0 < k) {a : ℤ}
    (ha : a < k) (p ρ : ℚ) : mixedOp p ρ k (CornerGluing.hh a) = 0 := by
  change mixedOp p ρ k (SkewGluing.hh a) = 0
  rw [mixedOp_apply, wDeriv_hh, MN.pDeriv_hh hk, SkewGluing.hh_of_neg (by omega : a - k < 0)]
  simp

/-- Each summand of the differentiated actual JT determinant contains the product
of the retained components, not just the radical of that product. -/
theorem middle_product_dvd_mixedOp {n m k : ℕ} (P : CornerGluing.Profile n)
    (hk : 0 < k) (hclock : (k : ℤ) = P.xi 0 - m) (p ρ : ℚ)
    (M : Finset Diagram)
    (hM : M ⊆ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells))
    (hbuf : ∀ A ∈ M, BufferedMiddle m (P.xi 0) A) :
    (∏ A ∈ M, cellSchur A) ∣ mixedOp p ρ k P.schur := by
  classical
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
    Matrix.of fun i j => CornerGluing.hh (P.xi i - P.zeta j)
  let D := mixedOp p ρ k
  change (∏ A ∈ M, cellSchur A) ∣ D A.det
  rw [MN.derivation_det]
  apply Finset.dvd_sum
  intro j _
  rw [Matrix.det_succ_column _ j]
  apply Finset.dvd_sum
  intro i _
  rw [Matrix.updateCol_self]
  have hminor :
      ((A.updateCol j fun i => D (A i j)).submatrix i.succAbove j.succAbove).det =
        CornerGluing.betaDet (P.xi ∘ i.succAbove) (P.zeta ∘ j.succAbove) := by
    unfold CornerGluing.betaDet
    congr 1
    ext r c
    rw [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succAbove_ne _ _)]
    rfl
  rw [hminor]
  by_cases hh : (k : ℤ) ≤ P.xi i - P.zeta j
  · exact dvd_mul_of_dvd_right
      (middle_product_dvd_high_cofactor P i j (hclock ▸ hh) M hM hbuf) _
  · have h := mixedOp_hh_zero_of_lt hk (lt_of_not_ge hh) p ρ
    change D (A i j) = 0 at h
    rw [h, mul_zero, zero_mul]
    exact dvd_zero _

private theorem corner_ne_zero {D : Diagram} (hD : IsSkew D) : corner D ≠ 0 := by
  change cellSchur (CornerGluing.diagramInterior D) ≠ 0
  rw [skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hD)]
  exact CornerGluing.cellSchur_ne_zero _ _

private theorem corner_relprime {V : Diagram} (hV : IsConnectedSkew V) (hV₂ : 2 ≤ V.card) :
    IsRelPrime (cellSchur V) (corner V) := by
  apply (irreducible_cellSchur_connected hV).isRelPrime_iff_not_dvd.mpr
  intro hd
  have hs := SkewCornerDescent.Matrix.polynomialSpan_le_of_dvd (corner_ne_zero hV.1) hd
  rw [cellSchur_eq_corner hV, CornerGluing.polynomialSpan_cellSchur hV] at hs
  have he := CornerGluing.interior_span_le_of_two_le_card hV hV₂
  have hs' := CornerGluing.polynomialSpan_cellSchur_le (CornerGluing.diagramInterior V)
    (CornerGluing.IsSkew.interior hV.1)
  rw [cornerCellSchur_eq] at hs'
  change SkewCornerDescent.Matrix.polynomialSpan (corner V) ≤ _ at hs'
  omega

/-- Which component functions remain once the actual middle components are canceled. -/
theorem ancestry_of_middle {n m k : ℕ} (P : CornerGluing.Profile n) {V : Diagram}
    (hV : IsConnectedSkew V) (hV₂ : 2 ≤ V.card)
    (hk : 0 < k) (hclock : (k : ℤ) = P.xi 0 - m) (p ρ : ℚ)
    {c : ℚ} (hc : c ≠ 0)
    (hLong : corner V * mixedOp p ρ k P.schur =
      C c * cellSchur V * corner P.cells)
    (M : Finset Diagram)
    (hM : M ⊆ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells))
    (hbuf : ∀ A ∈ M, BufferedMiddle m (P.xi 0) A) :
    corner V ∣ ∏ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells) \ M,
      cellSchur A := by
  classical
  let I := CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells)
  let K := ∏ A ∈ M, cellSchur A
  let E := ∏ A ∈ I \ M, cellSchur A
  have hK0 : K ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro A hA
    exact (irreducible_cellSchur_connected
      (CornerGluing.isConnectedSkew_component P.isSkew_cells.interior (hM hA))).ne_zero
  have hsplit : K * E = corner P.cells := by
    change _ = cellSchur (CornerGluing.diagramInterior P.cells)
    rw [component_product P.isSkew_cells.interior]
    change (∏ A ∈ M, cellSchur A) * (∏ A ∈ I \ M, cellSchur A) = ∏ A ∈ I, cellSchur A
    rw [mul_comm]
    exact prod_sdiff hM
  obtain ⟨R, hR⟩ := middle_product_dvd_mixedOp P hk hclock p ρ M hM hbuf
  change mixedOp p ρ k P.schur = K * R at hR
  rw [hR, ← hsplit] at hLong
  have he : corner V * R = C c * cellSchur V * E := by
    apply mul_left_cancel₀ hK0
    calc
      _ = corner V * (K * R) := by ac_rfl
      _ = C c * cellSchur V * (K * E) := hLong
      _ = _ := by ac_rfl
  have hd : corner V ∣ cellSchur V * E := by
    refine ⟨C c⁻¹ * R, ?_⟩
    calc
      _ = C c⁻¹ * (C c * cellSchur V * E) := by
        rw [mul_assoc (C c), ← mul_assoc (C c⁻¹), ← C_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      _ = _ := by rw [← he]; ring
  exact (corner_relprime hV hV₂).symm.dvd_of_dvd_mul_left hd

/-- With a guaranteed empty neighboring diagonal on both sides of every non-end
component, the remaining product is exactly the product on the two printed collars.
The buffer is explicit: a component meeting an edge of the common band but neither
collar is not justified by individual cofactor agreement. -/
theorem endpoint_ancestry_of_buffer {n m k : ℕ} (P : CornerGluing.Profile n) {V : Diagram}
    (hV : IsConnectedSkew V) (hV₂ : 2 ≤ V.card)
    (hk : 0 < k) (hclock : (k : ℤ) = P.xi 0 - m) (p ρ : ℚ)
    {c : ℚ} (hc : c ≠ 0)
    (hLong : corner V * mixedOp p ρ k P.schur = C c * cellSchur V * corner P.cells)
    (hbuf : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells),
      (∀ x ∈ A, (m : ℤ) ≤ content x ∧ content x < P.xi 0 - m) →
        BufferedMiddle m (P.xi 0) A) :
    corner V ∣ ∏ A ∈ (CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells)).filter
      (fun A => ∃ x ∈ A, content x < (m : ℤ) ∨ P.xi 0 - m ≤ content x), cellSchur A := by
  classical
  let I := CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells)
  let M := I.filter (fun A => ∀ x ∈ A, (m : ℤ) ≤ content x ∧ content x < P.xi 0 - m)
  have he : I \ M = I.filter
      (fun A => ∃ x ∈ A, content x < (m : ℤ) ∨ P.xi 0 - m ≤ content x) := by
    ext A
    simp only [M, mem_sdiff, mem_filter]
    constructor
    · rintro ⟨hI, hM⟩
      refine ⟨hI, ?_⟩
      by_contra! hn
      apply hM
      exact ⟨hI, hn⟩
    · rintro ⟨hI, x, hx, hs | hs⟩
      · exact ⟨hI, fun h => (not_lt_of_ge (h.2 x hx).1) hs⟩
      · exact ⟨hI, fun h => (not_le_of_gt (h.2 x hx).2) hs⟩
  rw [← he]
  exact ancestry_of_middle P hV hV₂ hk hclock p ρ hc hLong M (filter_subset _ _)
    (fun A hA => hbuf A (mem_filter.mp hA).1 (mem_filter.mp hA).2)

/-- The uniform case of `lem:endpoint-ancestry`: strict spacing puts every actual
component, and both neighbors, inside the band. Thus the endpoint product is empty. -/
theorem uniform_ribbon_of_buffered_middle {n m k : ℕ} (P : CornerGluing.Profile n)
    {V : Diagram} (hV : IsConnectedSkew V) (hV₂ : 2 ≤ V.card)
    (hk : 0 < k) (hclock : (k : ℤ) = P.xi 0 - m) (p ρ : ℚ)
    {c : ℚ} (hc : c ≠ 0)
    (hLong : corner V * mixedOp p ρ k P.schur = C c * cellSchur V * corner P.cells)
    (hbuf : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells),
      BufferedMiddle m (P.xi 0) A)
    (hcomp : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells),
      cellSchur A = cellSchur V) :
    IsRibbon V ∧ corner P.cells = cellSchur V ^
      (CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells)).card := by
  let I := CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells)
  have hd := ancestry_of_middle P hV hV₂ hk hclock p ρ hc hLong I Subset.rfl hbuf
  have hone : corner V ∣ (1 : Lambda) := by
    change corner V ∣ ∏ A ∈ I \ I, cellSchur A at hd
    simpa using hd
  have hVpow : corner P.cells = cellSchur V ^ I.card := by
    change cellSchur (CornerGluing.diagramInterior P.cells) = _
    rw [component_product P.isSkew_cells.interior]
    exact (prod_congr rfl hcomp).trans (prod_const _)
  have hΓunit := isUnit_of_dvd_one hone
  obtain ⟨q, hq, hΓ⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hΓunit
  have hwt := isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hV.1)
  change (corner V).IsWeightedHomogeneous degWeight _ at hwt
  rw [hΓ] at hwt
  have hw := hwt.inj_right (MvPolynomial.C_ne_zero.mpr hq.ne_zero)
    (MvPolynomial.isWeightedHomogeneous_C degWeight q)
  have hcard := CornerGluing.card_eq_span_add_interior hV.1
  change V.card = span V + (CornerGluing.diagramInterior V).card at hcard
  exact ⟨⟨hV, by omega⟩, hVpow⟩

/-- Translated profile wrapper for an actual supplied candidate. The buffer is measured
from the candidate's southwest content, and the power counts actual components. -/
theorem uniform_ribbon_of_actual_candidate {C V : Diagram}
    (hC : IsConnectedSkew C) (hV : IsConnectedSkew V) (hV₂ : 2 ≤ V.card)
    {k : ℕ} (hk : 0 < k) (hclock : (k : ℤ) = (span C : ℤ) - span V) (p ρ : ℚ)
    {c : ℚ} (hc : c ≠ 0)
    (hLong : corner V * mixedOp p ρ k (cellSchur C) =
      MvPolynomial.C c * cellSchur V * corner C)
    (hbuf : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), ∀ x ∈ A,
      (span V : ℤ) < content x - minContent C ∧
        content x - minContent C + 1 < (span C : ℤ) - span V)
    (hcomp : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      cellSchur A = cellSchur V) :
    IsRibbon V ∧ corner C = cellSchur V ^
      (CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).card := by
  let P := toCornerProfile (cellProfile C).2
  obtain ⟨v, hv⟩ := hC.exists_translate_cells
  have hCP : C = translate v P.cells := hv
  have hCschur : cellSchur C = P.schur := by
    calc
      _ = cellSchur (translate v P.cells) := congrArg cellSchur hCP
      _ = _ := by rw [cellSchur_translate, skewCellSchur_eq_corner P.isSkew_cells,
        CornerGluing.cellSchur_cells]
  have hI : CornerGluing.diagramInterior C =
      CornerGluing.translate v (CornerGluing.diagramInterior P.cells) := by
    exact (congrArg CornerGluing.diagramInterior hCP).trans (CornerGluing.interior_translate _ _)
  have hCcorner : corner C = corner P.cells := by
    change cellSchur (CornerGluing.diagramInterior C) = _
    rw [hI]
    exact cellSchur_translate v (CornerGluing.diagramInterior P.cells)
  have hCspan : (span C : ℤ) = P.xi 0 := by
    have he := congrArg span hCP
    rw [span_translate] at he
    change span C = CornerGluing.span P.cells at he
    rw [he, P.span_cells_eq_topVar, P.topVar_coe]
  have hCm : minContent C = content v := by
    have he := congrArg CornerGluing.minContent hCP
    change CornerGluing.minContent C = CornerGluing.minContent
      (CornerGluing.translate v P.cells) at he
    rw [CornerGluing.minContent_translate P.isConnectedSkew_cells.2.1 v,
      P.minContent_cells, zero_add] at he
    exact he
  let I := CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells)
  have hI' : CornerGluing.edgeComponents (CornerGluing.diagramInterior C) =
      I.image (CornerGluing.translate v) := by
    rw [hI, CornerGluing.edgeComponents_translate]
  have hLift (A : Diagram) (hA : A ∈ I) :
      CornerGluing.translate v A ∈ CornerGluing.edgeComponents
        (CornerGluing.diagramInterior C) := hI'.symm ▸ mem_image_of_mem _ hA
  have hB (A : Diagram) (hA : A ∈ I) : BufferedMiddle (span V) (P.xi 0) A := by
    intro x hx
    have h := hbuf (CornerGluing.translate v A) (hLift A hA) (x + v)
      (mem_image_of_mem _ hx)
    rw [content_add, hCm, add_sub_cancel_right, hCspan] at h
    exact h
  have hU (A : Diagram) (hA : A ∈ I) : cellSchur A = cellSchur V := by
    have h := hcomp (CornerGluing.translate v A) (hLift A hA)
    exact (cellSchur_translate v A).symm.trans h
  have hcount : (CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).card = I.card := by
    rw [hI', card_image_of_injective]
    intro A B h
    exact Finset.image_injective (add_left_injective v) h
  rw [hCschur, hCcorner] at hLong
  rw [hCcorner, hcount]
  exact uniform_ribbon_of_buffered_middle P hV hV₂ hk (by rwa [← hCspan])
    p ρ hc hLong hB hU

private def boundaryProfile : CornerGluing.Profile 1 where
  r := ![5, 4]
  g := fun _ => 2
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- Failure of the *individual-cofactor* inference for the unbuffered band. This example
does not assume the candidate long identity and is not a counterexample to that identity. -/
theorem unbuffered_individual_cofactor_example :
    let P := boundaryProfile
    let A : Diagram := {(0, 2), (0, 3)}
    A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells) ∧
      (∀ x ∈ A, (2 : ℤ) ≤ content x ∧ content x < P.xi 0 - 2) ∧
      P.xi 0 - 2 ≤ P.xi 0 - P.zeta 0 ∧
      ¬ cellSchur A ∣ CornerGluing.betaDet (P.xi ∘ (0 : Fin 2).succAbove)
        (P.zeta ∘ (0 : Fin 2).succAbove) := by
  let P := boundaryProfile
  let A : Diagram := {(0, 2), (0, 3)}
  change A ∈ _ ∧ _ ∧ _ ∧ _
  have hx₀ : P.xi 0 = 7 := by decide
  have hz₀ : P.zeta 0 = 2 := by decide
  have hx₁ : P.xi 1 = 4 := by decide
  have hz₁ : P.zeta 1 = 0 := by decide
  have hI : CornerGluing.diagramInterior P.cells = A := by
    ext ⟨r, b⟩
    rw [P.mem_interior_cells]
    change (∃ k : Fin 1, (k : ℤ) = r ∧ _ ∧ _) ↔ (r, b) ∈ A
    constructor
    · rintro ⟨k, hk, hlo, hhi⟩
      have h0 : k = 0 := Subsingleton.elim _ _
      subst k
      change 0 = r at hk
      change P.zeta 0 + 0 ≤ b at hlo
      change b < P.xi 1 + 0 at hhi
      rw [hz₀] at hlo
      rw [hx₁] at hhi
      simp only [A, mem_insert, mem_singleton, Prod.mk.injEq]
      omega
    · intro hb
      simp only [A, mem_insert, mem_singleton, Prod.mk.injEq] at hb
      refine ⟨0, ?_, ?_, ?_⟩
      · change 0 = r; omega
      · change P.zeta 0 + 0 ≤ b; omega
      · change b < P.xi 1 + 0; omega
  have hAc : IsConnectedSkew A := by
    have h := isConnectedSkew_rowCells (s := 2) (e := 4) (by decide : (2 : ℤ) < 4)
    exact (show rowCells 2 4 = A by decide) ▸ h
  have hg : cellSchur A = X (2 : ℕ+) := by
    have h := P.minorDet_eq_interiorSchur
    rw [cornerCellSchur_eq, hI] at h
    rw [← h, CornerGluing.betaDet, Matrix.det_fin_one]
    change CornerGluing.hh (P.xi 1 - P.zeta 0) = _
    rw [hx₁, hz₀]
    exact CornerGluing.hh_pnat 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hI, CornerGluing.edgeComponents_eq_singleton hAc.2]
    exact mem_singleton_self _
  · rintro ⟨r, b⟩ hx
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hx
    change 2 ≤ b - r ∧ b - r < P.xi 0 - 2
    omega
  · change P.xi 0 - (2 : ℤ) ≤ P.xi 0 - P.zeta 0
    omega
  · have hminor : CornerGluing.betaDet (P.xi ∘ (0 : Fin 2).succAbove)
        (P.zeta ∘ (0 : Fin 2).succAbove) = X (4 : ℕ+) := by
      rw [CornerGluing.betaDet, Matrix.det_fin_one]
      change CornerGluing.hh (P.xi 1 - P.zeta 1) = _
      rw [hx₁, hz₁]
      exact CornerGluing.hh_pnat 4
    rw [hg, hminor]
    rintro ⟨T, hT⟩
    have hT0 : T ≠ 0 := fun he => X_ne_zero (4 : ℕ+) (by rw [hT, he, mul_zero])
    have hdeg := congrArg (degreeOf (2 : ℕ+)) hT
    rw [degreeOf_X_of_ne (show (2 : ℕ+) ≠ 4 by decide),
      degreeOf_mul_eq (X_ne_zero _) hT0, degreeOf_X_self] at hdeg
    omega

/-- The uniform ribbon conclusion consumes strict spacing only for components of the
maximal span, as supplied by `lem:corner-spacing`; uniformity makes this every component. -/
theorem uniform_ribbon_of_strict_max_spacing {C V : Diagram}
    (hC : IsConnectedSkew C) (hV : IsConnectedSkew V) (hV₂ : 2 ≤ V.card)
    {k : ℕ} (hk : 0 < k) (hclock : (k : ℤ) = (span C : ℤ) - span V) (p ρ : ℚ)
    {c : ℚ} (hc : c ≠ 0)
    (hLong : corner V * mixedOp p ρ k (cellSchur C) =
      MvPolynomial.C c * cellSchur V * corner C)
    (hspace : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      span A = span V → ∀ x ∈ A, (span V : ℤ) < content x - minContent C ∧
        content x - minContent C + 1 < (span C : ℤ) - span V)
    (hcomp : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      cellSchur A = cellSchur V) :
    IsRibbon V ∧ corner C = cellSchur V ^
      (CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).card := by
  apply uniform_ribbon_of_actual_candidate hC hV hV₂ hk hclock p ρ hc hLong _ hcomp
  intro A hA
  have hAc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hA
  exact hspace A hA (span_eq_of_cellSchur_eq hAc hV (hcomp A hA))

private def spacingBoundaryProfile : CornerGluing.Profile 2 where
  r := ![7, 5, 3]
  g := ![2, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- Maximal-component spacing and the two endpoint section lengths alone do not give
the no-boundary condition for smaller components. This is only a profile example;
it does not assert Schur equality of two parent charts. -/
theorem maximal_spacing_does_not_buffer_smaller_components :
    let P := spacingBoundaryProfile
    let I := CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells)
    P.xi 0 = 2 + 5 * 2 ∧ P.xi 1 = 2 + 5 ∧ P.xi 0 - P.zeta 0 = 2 + 5 ∧
    (∀ A ∈ I, span A ≤ 2) ∧
    (∀ A ∈ I, span A = 2 → BufferedMiddle 2 (P.xi 0) A) ∧
    ∃ A ∈ I, (∀ x ∈ A, (2 : ℤ) ≤ content x ∧ content x < P.xi 0 - 2) ∧
      ¬ BufferedMiddle 2 (P.xi 0) A := by
  classical
  let P := spacingBoundaryProfile
  let L : Diagram := {(0, 5), (0, 6)}
  let S : Diagram := {(1, 3)}
  have hx₀ : P.xi 0 = 12 := by decide
  have hx₁ : P.xi 1 = 7 := by decide
  have hx₂ : P.xi 2 = 3 := by decide
  have hz₀ : P.zeta 0 = 5 := by decide
  have hz₁ : P.zeta 1 = 2 := by decide
  have he : CornerGluing.diagramInterior P.cells = L ∪ S := by
    ext ⟨r, b⟩
    rw [P.mem_interior_cells]
    constructor
    · rintro ⟨i, hi, lo, up⟩
      fin_cases i
      · change (0 : ℤ) = r at hi
        change P.zeta 0 + 0 ≤ b at lo
        change b < P.xi 1 + 0 at up
        rw [hz₀] at lo
        rw [hx₁] at up
        simp only [L, S, mem_union, mem_insert, mem_singleton, Prod.mk.injEq]
        omega
      · change (1 : ℤ) = r at hi
        change P.zeta 1 + 1 ≤ b at lo
        change b < P.xi 2 + 1 at up
        rw [hz₁] at lo
        rw [hx₂] at up
        simp only [L, S, mem_union, mem_insert, mem_singleton, Prod.mk.injEq]
        omega
    · intro hx
      simp only [L, S, mem_union, mem_insert, mem_singleton, Prod.mk.injEq] at hx
      rcases hx with (hx | hx) | hx
      · refine ⟨0, ?_, ?_, ?_⟩
        · change 0 = r; omega
        · change P.zeta 0 + 0 ≤ b; omega
        · change b < P.xi 1 + 0; omega
      · refine ⟨0, ?_, ?_, ?_⟩
        · change 0 = r; omega
        · change P.zeta 0 + 0 ≤ b; omega
        · change b < P.xi 1 + 0; omega
      · refine ⟨1, ?_, ?_, ?_⟩
        · change 1 = r; omega
        · change P.zeta 1 + 1 ≤ b; omega
        · change b < P.xi 2 + 1; omega
  have hLc : IsConnectedSkew L :=
    (show rowCells 5 7 = L by decide) ▸
      isConnectedSkew_rowCells (s := 5) (e := 7) (by decide)
  have hSc : IsConnectedSkew S := isConnectedSkew_singleton (1, 3)
  have hsep : ∀ x ∈ L, ∀ y ∈ S, ¬ CornerGluing.CellAdj x y := by
    intro x hx y hy h
    simp only [L, S, mem_insert, mem_singleton] at hx hy
    rcases hx with hx | hx <;> rw [hx, hy, CornerGluing.cellAdj_iff] at h <;> omega
  have hI : CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells) = {L, S} := by
    rw [he, CornerGluing.edgeComponents_union hsep,
      CornerGluing.edgeComponents_eq_singleton hLc.2, CornerGluing.edgeComponents_eq_singleton hSc.2]
    ext A
    simp
  have hLspan : span L = 2 := by decide
  have hSspan : span S = 1 := by decide
  change P.xi 0 = _ ∧ P.xi 1 = _ ∧ P.xi 0 - P.zeta 0 = _ ∧ _
  rw [hI]
  refine ⟨hx₀, hx₁, by omega, ?_, ?_, S, mem_insert_of_mem (mem_singleton_self S), ?_, ?_⟩
  · intro A hA
    simp only [mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl <;> omega
  · intro A hA hs x hx
    simp only [mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl
    · change x ∈ ({(0, 5), (0, 6)} : Diagram) at hx
      simp only [mem_insert, mem_singleton] at hx
      change (2 : ℤ) < content x ∧ content x + 1 < P.xi 0 - 2
      rw [hx₀]
      rcases hx with rfl | rfl <;> norm_num [content]
    · omega
  · intro x hx
    have hx' : x = (1, 3) := mem_singleton.mp hx
    rw [hx', hx₀]
    decide
  · intro h
    have hz := (h (1, 3) (mem_singleton_self _)).1
    change (2 : ℤ) < 3 - 1 at hz
    omega

end SkewPeriodComparison.MixedEndpointAncestry


