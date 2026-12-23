/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.MixedEndpointAncestry
import SkewPeriodComparison.MixedResidueReduction

/-!
# Exact-shift Hall terms at the endpoint collars

The unbuffered comparison of `lem:endpoint-ancestry`. The difference between the actual
shortfall and the two printed collar products is governed by the signed Hall minors at
the exact threshold.
-/

noncomputable section

namespace SkewPeriodComparison.MixedEndpointBoundary

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open MixedEndpointAncestry OutsideHighRay ProbeHighRayRealization

private abbrev corner (D : Diagram) := cellSchur (CornerGluing.diagramInterior D)

private abbrev components {n : ℕ} (P : CornerGluing.Profile n) :=
  CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells)

/-- The two possible exposed endpoint entries. Each side has at most one such entry
because its beta list is strictly decreasing. -/
def IsBoundaryEntry {n : ℕ} (P : CornerGluing.Profile n) (m : ℕ)
    (i j : Fin (n + 1)) : Prop :=
  (i = 0 ∧ P.zeta j = (m : ℤ)) ∨ (j = Fin.last n ∧ P.xi i = P.xi 0 - m)

instance {n : ℕ} (P : CornerGluing.Profile n) (m : ℕ) (i j : Fin (n + 1)) :
    Decidable (IsBoundaryEntry P m i j) := by unfold IsBoundaryEntry; infer_instance

/-- The unsigned actual Jacobi–Trudi minor of a deleted pair. -/
abbrev minor {n : ℕ} (P : CornerGluing.Profile n) (i j : Fin (n + 1)) : Lambda :=
  CornerGluing.betaDet (P.xi ∘ i.succAbove) (P.zeta ∘ j.succAbove)

/-- The sum of the exact-threshold boundary Hall cofactors, with their actual signs.
An entry satisfying both descriptions is counted once. -/
def boundaryHall {n : ℕ} (P : CornerGluing.Profile n) (m : ℕ) : Lambda :=
  ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
    if IsBoundaryEntry P m i j then (-1) ^ (i.val + j.val) * minor P i j else 0

private theorem boundary_shift {n m k : ℕ} {P : CornerGluing.Profile n}
    {i j : Fin (n + 1)} (hclock : (k : ℤ) = P.xi 0 - m)
    (h : IsBoundaryEntry P m i j) : P.xi i - P.zeta j = (k : ℤ) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [h, hclock]
  · rw [P.zeta_last, sub_zero, h, hclock]

private theorem cellAdj_content_dist {x y : ℤ × ℤ} (h : CellAdj x y) :
    content x - 1 ≤ content y ∧ content y ≤ content x + 1 := by
  rw [cellAdj_iff] at h
  unfold content
  rcases h with ⟨h, e | e⟩ | ⟨h, e | e⟩ <;> omega

private theorem component_unchanged {D E A : Diagram} (hA : A ∈ CornerGluing.edgeComponents D)
    (he : ∀ x, (x ∈ A ∨ ∃ y ∈ A, CellAdj y x) → (x ∈ E ↔ x ∈ D)) :
    A ∈ CornerGluing.edgeComponents E := by
  classical
  have hAc := CornerGluing.isEdgeConnected_component hA
  obtain ⟨a, ha⟩ := hAc.1
  have hs : A ⊆ E := fun x hx => (he x (Or.inl hx)).2 (CornerGluing.component_subset hA hx)
  have hstep {x y : ℤ × ℤ} (hx : x ∈ A) (hy : y ∈ E) (hxy : CellAdj x y) : y ∈ A := by
    have hd := (he y (Or.inr ⟨x, hx, hxy⟩)).mp hy
    rw [CornerGluing.component_eq_of_mem hA hx, mem_filter]
    exact ⟨hd, Relation.ReflTransGen.single ⟨CornerGluing.component_subset hA hx, hd, hxy⟩⟩
  refine CornerGluing.mem_edgeComponents.mpr ⟨a, hs ha, ?_⟩
  ext x
  rw [mem_filter]
  constructor
  · intro hx
    exact ⟨hs hx, SkewGluing.DiagReach.mono hs (hAc.2 a ha x hx)⟩
  · rintro ⟨-, hr⟩
    induction hr with
    | refl => exact ha
    | tail _ hlast ih => exact hstep ih hlast.2.1 hlast.2.2

/-- Every high entry other than the two boundary entries preserves each whole component
in the unbuffered middle. In particular, regular entries at the exact threshold are safe. -/
theorem regular_high_component {n m : ℕ} (P : CornerGluing.Profile n) (i j : Fin (n + 1))
    (hh : P.xi 0 - m ≤ P.xi i - P.zeta j) (hn : ¬ IsBoundaryEntry P m i j)
    {A : Diagram} (hA : A ∈ components P)
    (hmid : ∀ x ∈ A, (m : ℤ) ≤ content x ∧ content x < P.xi 0 - m) :
    A ∈ CornerGluing.edgeComponents (cofactorCells P i j) := by
  have he : P.zeta j < (m : ℤ) ∧ P.xi 0 - m < P.xi i := by
    by_contra h
    exact hn (high_cofactor_boundary_indices P i j hh h)
  apply component_unchanged hA
  intro x hx
  rcases hx with h | ⟨y, hy, hadj⟩
  · obtain ⟨hl, hu⟩ := hmid x h
    exact cofactor_agrees_on_band P i j (by omega) (by omega)
  · obtain ⟨hl, hu⟩ := hmid y hy
    obtain ⟨h₁, h₂⟩ := cellAdj_content_dist hadj
    exact cofactor_agrees_on_band P i j (by omega) (by omega)

private theorem component_product {D : Diagram} (hD : IsSkew D) :
    cellSchur D = ∏ A ∈ CornerGluing.edgeComponents D, cellSchur A := by
  rw [SkewGluing.cellSchur_eq_prod hD]
  refine prod_congr rfl fun A hA => ?_
  exact (SkewGluing.cellSchur_of_isConnectedSkew
    (CornerGluing.isConnectedSkew_component hD hA)).symm

private theorem product_dvd_minor_of_components {n : ℕ} (P : CornerGluing.Profile n)
    (i j : Fin (n + 1)) (M : Finset Diagram)
    (hM : M ⊆ CornerGluing.edgeComponents (cofactorCells P i j)) :
    (∏ A ∈ M, cellSchur A) ∣ minor P i j := by
  classical
  let ξ := P.xi ∘ i.succAbove
  let ζ := P.zeta ∘ j.succAbove
  have hξ := P.xi_strictAnti.comp_strictMono (Fin.strictMono_succAbove i)
  have hζ := P.zeta_strictAnti.comp_strictMono (Fin.strictMono_succAbove j)
  by_cases hd : ∀ k, ζ k ≤ ξ k
  · cases n with
    | zero =>
      have he : cofactorCells P i j = ∅ := by simp [cofactorCells]
      have hzero : M = ∅ := by
        apply subset_empty.mp
        exact hM.trans (by rw [he]; simp [CornerGluing.edgeComponents])
      rw [hzero, prod_empty]
      exact one_dvd _
    | succ n =>
      have hn (k : Fin (n + 1)) : 0 ≤ ζ k := P.zeta_nonneg _
      have he : cofactorCells P i j = CornerGluing.betaCells ξ ζ := rfl
      have hs : IsSkew (cofactorCells P i j) := by
        rw [he, CornerGluing.betaCells_eq_skewDiagram hξ hζ hn]
        exact CornerGluing.isSkew_skewDiagram _ _
      have h := CornerGluing.betaDet_eq_cellSchur hξ hζ hn hd
      rw [cornerCellSchur_eq, ← he, component_product hs] at h
      change _ ∣ CornerGluing.betaDet ξ ζ
      rw [h]
      exact prod_dvd_prod_of_subset M _ _ hM
  · push Not at hd
    obtain ⟨k, hk⟩ := hd
    change _ ∣ MN.jtDet ξ ζ
    rw [MN.jtDet_eq_zero_of_lt _ _ hξ.antitone hζ.antitone k hk]
    exact dvd_zero _

private theorem mixedOp_hh_zero_under {k : ℕ} (hk : 0 < k) {a : ℤ}
    (ha : a < k) (p ρ : ℚ) : mixedOp p ρ k (CornerGluing.hh a) = 0 := by
  change mixedOp p ρ k (SkewGluing.hh a) = 0
  rw [mixedOp_apply, wDeriv_hh, MN.pDeriv_hh hk, SkewGluing.hh_of_neg (by omega : a - k < 0)]
  simp

private theorem mixedOp_hh_at_shift {k : ℕ} (hk : 0 < k) (p ρ : ℚ) :
    mixedOp p ρ k (CornerGluing.hh k) = C ρ := by
  change mixedOp p ρ k (SkewGluing.hh k) = _
  rw [mixedOp_apply, wDeriv_hh, MN.pDeriv_hh hk, sub_self, SkewGluing.hh_zero]
  simp

private theorem mixedOp_det_at_minors {n k : ℕ} (P : CornerGluing.Profile n) (p ρ : ℚ) :
    mixedOp p ρ k P.schur =
      ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), (-1) ^ (i.val + j.val) *
        mixedOp p ρ k (CornerGluing.hh (P.xi i - P.zeta j)) * minor P i j := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
    Matrix.of fun i j => CornerGluing.hh (P.xi i - P.zeta j)
  let D := mixedOp p ρ k
  change D A.det = _
  rw [MN.derivation_det]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.det_succ_column _ j]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.updateCol_self]
  have hminor : ((A.updateCol j fun i => D (A i j)).submatrix i.succAbove j.succAbove).det =
      minor P i j := by
    unfold minor CornerGluing.betaDet
    congr 1
    ext r c
    rw [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succAbove_ne _ _)]
    rfl
  rw [hminor]
  rfl

/-- The complete unbuffered middle product divides the long derivative after subtracting
exactly the two possible Hall boundary terms. The determinant expansion carries their signs. -/
theorem middle_dvd_derivative_sub_boundary {n m k : ℕ} (P : CornerGluing.Profile n)
    (hk : 0 < k) (hclock : (k : ℤ) = P.xi 0 - m) (p ρ : ℚ) (M : Finset Diagram)
    (hM : M ⊆ components P)
    (hmid : ∀ A ∈ M, ∀ x ∈ A, (m : ℤ) ≤ content x ∧ content x < P.xi 0 - m) :
    (∏ A ∈ M, cellSchur A) ∣ mixedOp p ρ k P.schur - C ρ * boundaryHall P m := by
  classical
  rw [mixedOp_det_at_minors, boundaryHall, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  by_cases hB : IsBoundaryEntry P m i j
  · rw [ite_eq_left hB, boundary_shift hclock hB, mixedOp_hh_at_shift hk]
    have he : (-1 : Lambda) ^ (i.val + j.val) * C ρ * minor P i j =
        C ρ * ((-1) ^ (i.val + j.val) * minor P i j) := by ac_rfl
    rw [he, sub_self]
    exact dvd_zero _
  · rw [ite_eq_right hB, mul_zero, sub_zero]
    by_cases h : (k : ℤ) ≤ P.xi i - P.zeta j
    · have hHi : P.xi 0 - m ≤ P.xi i - P.zeta j := by rwa [← hclock]
      apply dvd_mul_of_dvd_right
      exact product_dvd_minor_of_components P i j M (fun A hA =>
        regular_high_component P i j hHi hB (hM hA) (hmid A hA))
    · rw [mixedOp_hh_zero_under hk (lt_of_not_ge h), mul_zero, zero_mul]
      exact dvd_zero _

/-- The product of all components that do not meet the printed collars. -/
def middleProduct {n : ℕ} (P : CornerGluing.Profile n) (m : ℕ) : Lambda := by
  classical
  exact ∏ A ∈ (components P).filter
    (fun A => ∀ x ∈ A, (m : ℤ) ≤ content x ∧ content x < P.xi 0 - m), cellSchur A

/-- The product of the whole components meeting at least one printed collar. -/
def collarProduct {n : ℕ} (P : CornerGluing.Profile n) (m : ℕ) : Lambda := by
  classical
  exact ∏ A ∈ (components P).filter
    (fun A => ∃ x ∈ A, content x < (m : ℤ) ∨ P.xi 0 - m ≤ content x), cellSchur A

private theorem middle_mul_collar {n : ℕ} (P : CornerGluing.Profile n) (m : ℕ) :
    middleProduct P m * collarProduct P m = corner P.cells := by
  classical
  change _ = cellSchur (CornerGluing.diagramInterior P.cells)
  rw [component_product P.isSkew_cells.interior]
  unfold middleProduct collarProduct
  rw [← Finset.prod_filter_mul_prod_filter_not (components P)
    (fun A => ∀ x ∈ A, (m : ℤ) ≤ content x ∧ content x < P.xi 0 - m) cellSchur]
  congr 1
  apply prod_congr _ (fun _ _ => rfl)
  ext A
  simp only [mem_filter]
  constructor
  · rintro ⟨hA, x, hx, h | h⟩
    · exact ⟨hA, fun he => (not_lt.mpr (he x hx).1) h⟩
    · exact ⟨hA, fun he => (not_le.mpr (he x hx).2) h⟩
  · rintro ⟨hA, h⟩
    refine ⟨hA, ?_⟩
    by_contra! hn
    exact h hn

private theorem middle_ne_zero {n : ℕ} (P : CornerGluing.Profile n) (m : ℕ) :
    middleProduct P m ≠ 0 := by
  classical
  unfold middleProduct
  exact prod_ne_zero_iff.mpr fun A hA => (irreducible_cellSchur_connected
    (CornerGluing.isConnectedSkew_component P.isSkew_cells.interior (mem_filter.mp hA).1)).ne_zero

private theorem corner_ne_zero {V : Diagram} (hV : IsSkew V) : corner V ≠ 0 := by
  change cellSchur (CornerGluing.diagramInterior V) ≠ 0
  rw [skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hV)]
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

private theorem constUnit {c : ℚ} (hc : c ≠ 0) : IsUnit (C c : Lambda) :=
  (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

/-- Under the actual long identity, the printed collar product is equivalent to
divisibility of the signed boundary sum. The common nonzero phase is kept in the
statement, so it also covers the zero-phase case. -/
theorem collar_dvd_iff_boundaryHall {n m k : ℕ} (P : CornerGluing.Profile n) {V : Diagram}
    (hV : IsConnectedSkew V) (hV₂ : 2 ≤ V.card)
    (hk : 0 < k) (hclock : (k : ℤ) = P.xi 0 - m) {p ρ c : ℚ} (hc : c ≠ 0)
    (hLong : corner V * mixedOp p ρ k P.schur =
      C c * cellSchur V * corner P.cells) :
    corner V ∣ collarProduct P m ↔ middleProduct P m ∣ C ρ * boundaryHall P m := by
  classical
  let D := mixedOp p ρ k P.schur
  let Γ := corner V
  let g := cellSchur V
  let K := middleProduct P m
  let E := collarProduct P m
  have hK : K ≠ 0 := middle_ne_zero P m
  have hGE : Γ * D = C c * g * (K * E) := by rwa [middle_mul_collar]
  have hsub : K ∣ D - C ρ * boundaryHall P m := by
    apply middle_dvd_derivative_sub_boundary P hk hclock p ρ
      ((components P).filter
        (fun A => ∀ x ∈ A, (m : ℤ) ≤ content x ∧ content x < P.xi 0 - m)) (filter_subset _ _)
    exact fun A hA => (mem_filter.mp hA).2
  have he : Γ ∣ E ↔ K ∣ D := by
    constructor
    · rintro ⟨Q, hQ⟩
      refine ⟨C c * g * Q, mul_left_cancel₀ (show Γ ≠ 0 from corner_ne_zero hV.1) ?_⟩
      calc
        Γ * D = C c * g * (K * E) := hGE
        _ = _ := by rw [hQ]; ac_rfl
    · rintro ⟨Q, hQ⟩
      rw [hQ] at hGE
      have hh : Γ * Q = C c * g * E := by
        apply mul_left_cancel₀ hK
        calc
          _ = Γ * (K * Q) := by ac_rfl
          _ = _ := hGE
          _ = _ := by ac_rfl
      have hd : Γ ∣ C c * (g * E) := ⟨Q, by rw [← mul_assoc, ← hh]⟩
      exact (corner_relprime hV hV₂).symm.dvd_of_dvd_mul_left ((constUnit hc).dvd_mul_left.mp hd)
  rw [he]
  constructor
  · intro h
    have h' := dvd_sub h hsub
    have he : D - (D - C ρ * boundaryHall P m) = C ρ * boundaryHall P m := by ring
    rwa [he] at h'
  · intro h
    simpa only [sub_add_cancel] using dvd_add hsub h

/-- For nonzero phase the remaining obligation is precisely the unscaled Hall sum. -/
theorem collar_dvd_iff_boundary_sum {n m k : ℕ} (P : CornerGluing.Profile n) {V : Diagram}
    (hV : IsConnectedSkew V) (hV₂ : 2 ≤ V.card)
    (hk : 0 < k) (hclock : (k : ℤ) = P.xi 0 - m) {p ρ c : ℚ} (hc : c ≠ 0) (hρ : ρ ≠ 0)
    (hLong : corner V * mixedOp p ρ k P.schur =
      C c * cellSchur V * corner P.cells) :
    corner V ∣ collarProduct P m ↔ middleProduct P m ∣ boundaryHall P m :=
  (collar_dvd_iff_boundaryHall P hV hV₂ hk hclock hc hLong).trans (constUnit hρ).dvd_mul_left

/-- With the full mixed strict entry, the later mixed residue obstruction already makes
the inherited component a ribbon. Thus the printed collar product follows, independently
of boundary cancellation. The actual source section data and both exact short quotients
are the extra inputs of this route. -/
theorem collar_dvd_of_mixed_strict_entry {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    {sω tω sη tη : ℤ} (hφω : ω.dForm.IsPhases sω tω) (hφη : η.dForm.IsPhases sη tη)
    {D Y V : Diagram} (hD : IsConnectedSkew D) (hY : IsConnectedSkew Y)
    (hV : IsConnectedSkew V) (hD₂ : 2 ≤ D.card) (hY₂ : 2 ≤ Y.card) (hV₂ : 2 ≤ V.card)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) (hdis : CornerGluing.HasDiscreteInterior D)
    (hu : 0 < η.width) (hnd : ¬ η.period ∣ ω.period)
    {a b K : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) b)
    (hclock : b * ω.period.toNat = a * η.period.toNat)
    (B : BandLattice) (S : ProbeOutsideBoard D (B.t + 1))
    (hGrid : SectionGrid B S) (hBm : B.m = 1) (hBa : B.a = b)
    (ht : (CornerGluing.diagramInterior D).card = B.t) (hK : B.t + 1 ≤ K)
    (hTotal : ∑ i ∈ range (B.t + 1), B.k i = K)
    (hDspan : span D = 1 + b * K) (hYspan : span Y = span V + a * K)
    {R T : Lambda}
    (hR : mixedOp (ω.period : ℚ) ((sω - tω : ℤ) : ℚ) (b * (K - 1)) (cellSchur D) =
      X 1 ^ B.t * R)
    (hTop : R.coeff (Finsupp.single b.succPNat 1) ≠ 0)
    (hT : mixedOp (η.period : ℚ) ((sη - tη : ℤ) : ℚ) (a * (K - 1)) (cellSchur Y) =
      cellSchur V ^ B.t * T) :
    IsRibbon V ∧ corner V ∣
      ∏ A ∈ (CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)).filter
        (fun A => ∃ x ∈ A, content x - minContent Y < (span V : ℤ) ∨
          (span Y : ℤ) - span V ≤ content x - minContent Y), cellSchur A := by
  classical
  have hVr : IsRibbon V := by
    by_contra hnr
    exact MixedResidueReduction.heterogeneous_reduction hω hη hmω hmη hφω hφη hD hY hV
      hD₂ hY₂ hV₂ hPar hinner hdis hu hnd hnr ha hb hcop hclock B S hGrid hBm hBa
      ht hK hTotal hDspan hYspan hR hTop hT
  refine ⟨hVr, ?_⟩
  change cellSchur (CornerGluing.diagramInterior V) ∣ _
  rw [interior_ribbon hVr, cellSchur_empty]
  exact one_dvd _

end SkewPeriodComparison.MixedEndpointBoundary

