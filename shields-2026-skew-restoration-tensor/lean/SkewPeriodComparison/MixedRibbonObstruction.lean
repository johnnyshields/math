-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/MixedRibbonObstruction.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/MixedRibbonObstruction.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/MixedRibbonObstruction.lean (dependency closure of the cell admission)
import SkewPeriodComparison.Arithmetic
import SkewPeriodComparison.ExactHighIdentity
import SkewGluing.Decoder
import SkewGluing.Local.ComposeD

/-!
# Heterogeneous ribbon obstruction for mixed marks

The corner ancestry and diagonal thickness comparison of `prop:heterogeneous-ribbon`.
-/

noncomputable section

namespace SkewPeriodComparison.MixedRibbonObstruction

open Finset SkewGluing SkewRibbonPeriod SkewMarkedFactor
open SkewCornerDescent.Matrix

private abbrev corner (D : Diagram) := cellSchur (CornerGluing.diagramInterior D)

private theorem component_product {D : Diagram} (hD : IsSkew D) :
    cellSchur D = ∏ C ∈ CornerGluing.edgeComponents D, cellSchur C := by
  rw [SkewGluing.cellSchur_eq_prod hD]
  refine prod_congr rfl fun C hC => ?_
  exact (SkewGluing.cellSchur_of_isConnectedSkew
    (CornerGluing.isConnectedSkew_component hD hC)).symm

private theorem schur_span {D : Diagram} (hD : IsConnectedSkew D) :
    polynomialSpan (cellSchur D) = span D := by
  rw [cellSchur_eq_corner hD]
  exact CornerGluing.polynomialSpan_cellSchur hD

private theorem component_factor {D C : Diagram} (hD : IsSkew D)
    (hC : C ∈ CornerGluing.edgeComponents D) : cellSchur C ∣ cellSchur D := by
  rw [component_product hD]
  exact dvd_prod_of_mem (fun C => cellSchur C) hC

private theorem component_of_prime {D P : Diagram} (hD : IsSkew D) (hP : IsConnectedSkew P)
    (h : cellSchur P ∣ cellSchur D) :
    ∃ C ∈ CornerGluing.edgeComponents D, cellSchur P = cellSchur C := by
  rw [component_product hD] at h
  have hp := irreducible_cellSchur_connected hP
  obtain ⟨C, hC, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have hCc := CornerGluing.isConnectedSkew_component hD hC
  have he := hp.associated_of_dvd (irreducible_cellSchur_connected hCc) hd
  refine ⟨C, hC, ?_⟩
  rw [cellSchur_eq_corner hP, cellSchur_eq_corner hCc]
  apply CornerGluing.cellSchur_eq_of_associated hP.1 hCc.1
  rwa [← cellSchur_eq_corner hP, ← cellSchur_eq_corner hCc]

/-- Each content diagonal contains at most `n` cells. -/
def DiagonalBound (n : ℕ) (D : Diagram) : Prop :=
  ∀ z : ℤ, (CornerGluing.diagRows D z).card ≤ n

private theorem diagRows_mono {D E : Diagram} (h : D ⊆ E) (z : ℤ) :
    CornerGluing.diagRows D z ⊆ CornerGluing.diagRows E z := by
  intro x hx
  exact CornerGluing.mem_diagRows.mpr (h (CornerGluing.mem_diagRows.mp hx))

private theorem DiagonalBound.mono {n : ℕ} {D E : Diagram} (h : DiagonalBound n E)
    (hDE : D ⊆ E) : DiagonalBound n D :=
  fun z => (card_le_card (diagRows_mono hDE z)).trans (h z)

private theorem diagonalBound_components {D : Diagram} (hD : IsSkew D) (n : ℕ)
    (h : ∀ C ∈ CornerGluing.edgeComponents D, DiagonalBound n C) : DiagonalBound n D := by
  intro z
  by_cases he : (CornerGluing.diagRows D z).Nonempty
  · obtain ⟨r, hr⟩ := he
    have hx := CornerGluing.mem_diagRows.mp hr
    have hm : (r, r + z) ∈ (CornerGluing.edgeComponents D).biUnion id := by
      rw [CornerGluing.biUnion_edgeComponents]; exact hx
    obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hm
    have hs : CornerGluing.diagRows D z ⊆ CornerGluing.diagRows C z := by
      intro i hi
      have hy := CornerGluing.mem_diagRows.mp hi
      have hm : (i, i + z) ∈ (CornerGluing.edgeComponents D).biUnion id := by
        rw [CornerGluing.biUnion_edgeComponents]; exact hy
      obtain ⟨C', hC', hyC⟩ := mem_biUnion.mp hm
      have heq := CornerGluing.component_eq_of_content hD hC hC' hxC hyC (by
        simp [CornerGluing.content])
      exact CornerGluing.mem_diagRows.mpr (heq.symm ▸ hyC)
    exact (card_le_card hs).trans (h C hC z)
  · simp [not_nonempty_iff_eq_empty.mp he]

private theorem diagRows_interior {D : Diagram} (hD : IsSkew D) (z : ℤ) :
    (CornerGluing.diagRows (CornerGluing.diagramInterior D) z).card =
      (CornerGluing.diagRows D z).card - 1 := by
  classical
  let F := CornerGluing.diagRows D z
  by_cases hF : F.Nonempty
  · let m := F.max' hF
    have hmax : CornerGluing.diagHi D z = m := CornerGluing.diagHi_eq hF
    have hmem : m ∈ F := max'_mem _ _
    have he : CornerGluing.diagRows (CornerGluing.diagramInterior D) z = F.erase m := by
      ext r
      simp only [CornerGluing.mem_diagRows, mem_erase]
      constructor
      · intro hr
        obtain ⟨hr, hr'⟩ := mem_filter.mp hr
        change (r + 1, r + z + 1) ∈ D at hr'
        refine ⟨?_, CornerGluing.mem_diagRows.mpr hr⟩
        have hrm : r + 1 ≤ m := Finset.le_max' _ _
          (CornerGluing.mem_diagRows.mpr (by convert hr' using 2; ring) : r + 1 ∈ F)
        omega
      · rintro ⟨hn, hr⟩
        have hrm := Finset.le_max' F _ hr
        have hz := CornerGluing.mem_diagRows.mp hmem
        have hr' := CornerGluing.mem_diagRows.mp hr
        apply mem_filter.mpr
        refine ⟨hr', ?_⟩
        change (r + 1, r + z + 1) ∈ D
        exact CornerGluing.IsSkew.mem hD hr' hz (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
    rw [he, card_erase_of_mem hmem]
  · have he := not_nonempty_iff_eq_empty.mp hF
    have hs : CornerGluing.diagramInterior D ⊆ D := filter_subset _ _
    have hz := diagRows_mono hs z
    change CornerGluing.diagRows (CornerGluing.diagramInterior D) z ⊆ F at hz
    rw [he] at hz
    change (CornerGluing.diagRows (CornerGluing.diagramInterior D) z).card = F.card - 1
    rw [subset_empty.mp hz, he]
    rfl

private theorem diagonalBound_interior {D : Diagram} (hD : IsSkew D) (n : ℕ) :
    DiagonalBound (n + 1) D ↔ DiagonalBound n (CornerGluing.diagramInterior D) := by
  simp only [DiagonalBound, diagRows_interior hD]
  exact forall_congr' fun z => by omega

/-- Diagonal thickness is Schur-invariant. For a disconnected skew diagram, each content
belongs to at most one connected component. Passing to the corner reduces each nonempty
diagonal by one cell. -/
theorem diagonalBound_of_cellSchur_eq {D E : Diagram} (hD : IsSkew D) (hE : IsSkew E)
    (h : cellSchur D = cellSchur E) {n : ℕ} (hB : DiagonalBound n E) : DiagonalBound n D := by
  induction n generalizing D E with
  | zero =>
    have he : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨r, c⟩ := x
      have hm : r ∈ CornerGluing.diagRows E (c - r) := CornerGluing.mem_diagRows.mpr (by
        convert hx using 2; ring)
      have hp := card_pos.mpr ⟨r, hm⟩
      have hb := hB (c - r)
      omega
    have h0 : cellSchur D = 1 := h.trans (by rw [he, cellSchur_empty])
    have hd := SkewGluing.isWeightedHomogeneous_cellSchur hD
    rw [h0] at hd
    have hc := hd.inj_right (one_ne_zero : (1 : Lambda) ≠ 0)
      (MvPolynomial.isWeightedHomogeneous_one ℚ degWeight)
    have hD0 := card_eq_zero.mp hc
    rw [hD0]
    exact fun z => by simp [CornerGluing.diagRows]
  | succ n ih =>
    apply diagonalBound_components hD
    intro C hC
    have hCc := CornerGluing.isConnectedSkew_component hD hC
    obtain ⟨F, hF, he⟩ := component_of_prime hE hCc
      (h ▸ component_factor hD hC)
    have hFc := CornerGluing.isConnectedSkew_component hE hF
    have hFcBound := hB.mono (CornerGluing.component_subset hF)
    have hc := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq hCc hFc he
    rw [cornerCellSchur_eq, cornerCellSchur_eq] at hc
    exact (diagonalBound_interior hCc.1 n).mpr (ih hCc.1.interior hFc.1.interior hc
      ((diagonalBound_interior hFc.1 n).mp hFcBound))

private abbrev cmark := toCornerMark

/-- The transport scalar for a ribbon outer is bounded by the maximum of the width and
the private middle cap bound, not just by the period. -/
private theorem ribbon_corner_span {η : MarkedInner} (hη : η.IsLegal)
    {V : Diagram} (hV : Plan.IsRibbon V) (hV₂ : 2 ≤ V.card) :
    (polynomialSpan (corner (η.compose V)) : ℤ) ≤
      max (η.width : ℤ) (η.period - η.width - 2) := by
  let U := cmark η
  let hU := toCornerMark_isLegal hη
  have h := hU.corner_transport hV.1 hV₂
  have he := interior_ribbon hV
  have hprod : U.childProduct hU V hV.1.1 = 1 := by
    have he' : CornerGluing.edgeComponents (CornerGluing.diagramInterior V) = ∅ := by
      rw [he]; simp [CornerGluing.edgeComponents]
    unfold CornerGluing.MarkedInner.childProduct
    apply Finset.prod_eq_one
    intro X _
    exact False.elim (notMem_empty X.val (he' ▸ X.property))
  rw [hprod, mul_one, cornerCellSchur_eq, toCornerMark_compose] at h
  change cellSchur (CornerGluing.diagramInterior (η.compose V)) = _ at h
  change (polynomialSpan (cellSchur (CornerGluing.diagramInterior (η.compose V))) : ℤ) ≤ _
  rw [h]
  let R := max (η.width : ℤ) (η.period - η.width - 2)
  have hR0 : (0 : ℤ) ≤ R := (Int.natCast_nonneg _).trans (le_max_left _ _)
  have hA : (polynomialSpan (U.normalA hU) : ℤ) ≤ R :=
    hU.normal_mark_spans.1.trans (le_max_left _ _)
  have hB : (polynomialSpan (U.normalB hU) : ℤ) ≤ R :=
    hU.normal_mark_spans.2.trans (le_max_left _ _)
  have hZ : (polynomialSpan (U.normalC hU) : ℤ) ≤ R :=
    hU.normalC_span_le.trans (max_le hR0 (le_max_right _ _))
  have ht := hU.normalTheta_span_le
  change (polynomialSpan (U.normalTheta hU) : ℤ) ≤ max 0 ((η.width : ℤ) - 1) at ht
  have hΘ : (polynomialSpan (U.normalTheta hU) : ℤ) ≤ R :=
    ht.trans (max_le hR0 (by have hw : (η.width : ℤ) ≤ R := le_max_left _ _; omega))
  have hm {A B : Lambda} (hA : (polynomialSpan A : ℤ) ≤ R)
      (hB : (polynomialSpan B : ℤ) ≤ R) : (polynomialSpan (A * B) : ℤ) ≤ R := by
    have h := polynomialSpan_mul_le A B
    exact (by exact_mod_cast h : (polynomialSpan (A * B) : ℤ) ≤
      max (polynomialSpan A : ℤ) (polynomialSpan B : ℤ)).trans (max_le hA hB)
  have hp {A : Lambda} (hA : (polynomialSpan A : ℤ) ≤ R) (n : ℕ) :
      (polynomialSpan (A ^ n) : ℤ) ≤ R :=
    (by exact_mod_cast polynomialSpan_pow_le A n : (polynomialSpan (A ^ n) : ℤ) ≤
      polynomialSpan A).trans hA
  exact hm (hm (hm hΘ (hp hA _)) (hp hB _)) (hp hZ _)

private theorem parent_corner_eq {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {D C : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (h : cellSchur (ω.compose D) = cellSchur (η.compose C)) :
    corner (ω.compose D) = corner (η.compose C) := by
  have he := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq
    (hω.isConnectedSkew_compose hD) (hη.isConnectedSkew_compose hC) h
  rw [cornerCellSchur_eq, cornerCellSchur_eq] at he
  exact he

private theorem normalTheta_diagonal_corner {ω : MarkedInner} (hω : ω.IsLegal) :
    corner ω.E = (cmark ω).normalTheta (toCornerMark_isLegal hω) * normalizerDiagonal ω := by
  have he := (toCornerMark_isLegal hω).interiorSchur_single_normalization
  rw [cornerCellSchur_eq, ← normalizerDiagonal_eq hω] at he
  exact he

private theorem parent_child_dvd {η : MarkedInner} (hη : η.IsLegal)
    {C T : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hT : T ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C)) :
    cellSchur (η.compose T) ∣ corner (η.compose C) := by
  have h := (toCornerMark_isLegal hη).child_dvd_cofactor hC hC₂ hT
  rw [cornerCellSchur_eq, cornerCellSchur_eq, toCornerMark_compose, toCornerMark_compose] at h
  exact h

private theorem source_corner_product {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (hD₂ : 2 ≤ D.card) (hd : CornerGluing.HasDiscreteInterior D) :
    corner (ω.compose D) = (cmark ω).normalTheta (toCornerMark_isLegal hω) *
      normalizerRow ω ^ ((D.image Prod.fst).card - 1 -
        ((CornerGluing.diagramInterior D).image Prod.fst).card) *
      normalizerColumn ω ^ ((D.image Prod.snd).card - 1 -
        ((CornerGluing.diagramInterior D).image Prod.snd).card) *
      normalizerDiagonal ω ^ (span D - CornerGluing.span (CornerGluing.diagramInterior D)) *
      cellSchur ω.E ^ (CornerGluing.diagramInterior D).card := by
  let h := toCornerMark_isLegal hω
  have he := h.corner_transport hD hD₂
  rw [cornerCellSchur_eq, toCornerMark_compose] at he
  have hd' := h.discrete_child_product hD hd
  rw [cornerCellSchur_eq] at hd'
  change cellSchur (CornerGluing.diagramInterior (ω.compose D)) = _
  rw [he, hd', CornerGluing.MarkedInner.transportScalar, ← normalizerRow_eq hω,
    ← normalizerColumn_eq hω, ← normalizerDiagonal_eq hω]
  rfl

private theorem compose_span {η : MarkedInner} (hη : η.IsLegal)
    {T : Diagram} (hT : IsConnectedSkew T) :
    (span (η.compose T) : ℤ) = (span T : ℤ) * η.period + η.width := by
  have he := CornerGluing.MarkedInner.span_compose hT (toCornerMark_isLegal hη)
  rw [toCornerMark_compose, toCornerMark_period, toCornerMark_width] at he
  exact he

set_option maxHeartbeats 800000 in
-- The signed corner expands across both copies of the diagram API.
/-- A different candidate child must be a source hat component. This is a function equality
with an actual component, not a conclusion about a literal placement of either child. -/
theorem different_child_is_hat {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hωW : ω.W.Nonempty) {D C V T : Diagram}
    (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : Plan.IsRibbon V)
    (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hV₂ : 2 ≤ V.card)
    (hdis : CornerGluing.HasDiscreteInterior D) (hnd : ¬ η.period ∣ ω.period)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hT : T ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    (hne : cellSchur (η.compose T) ≠ cellSchur ω.E) :
    ∃ Y ∈ CornerGluing.edgeComponents (cmark ω).hatMarkWindow,
      cellSchur Y = cellSchur (η.compose T) := by
  let W := cmark ω
  let hW := toCornerMark_isLegal hω
  let X := η.compose T
  let Θ := W.normalTheta hW
  let A := normalizerRow ω
  let B := normalizerColumn ω
  let Z := normalizerDiagonal ω
  let f := cellSchur ω.E
  have hTc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hT
  have hX := hη.isConnectedSkew_compose hTc
  have hp := irreducible_cellSchur_connected hX
  have hXs := compose_span hη hTc
  have hq := hη.period_pos
  have hTpos : 0 < span T := card_pos.mpr (hTc.2.1.image _)
  have hXq : η.period ≤ span X := by
    have hx : 1 ≤ (span T : ℤ) := by exact_mod_cast hTpos
    have hu : 0 ≤ (η.width : ℤ) := Int.natCast_nonneg _
    have he := mul_le_mul_of_nonneg_right hx hq.le
    change η.period ≤ (span X : ℤ)
    change (span X : ℤ) = (span T : ℤ) * η.period + η.width at hXs
    omega
  have hthreshold : (polynomialSpan (cellSchur X) : ℤ) ≥ η.period := by rwa [schur_span hX]
  have hF := ribbon_corner_span hη hV hV₂
  have hF' : (polynomialSpan (corner ω.E) : ℤ) < η.period := by
    have hc := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq
      (hη.isConnectedSkew_compose hV.1) hω.1.1 hinner
    rw [cornerCellSchur_eq, cornerCellSchur_eq] at hc
    change corner (η.compose V) = corner ω.E at hc
    rw [← hc]
    have hu := hη.2.2.1.2
    have hu0 : (0 : ℤ) ≤ η.width := Int.natCast_nonneg _
    exact hF.trans_lt (max_lt hu (by omega))
  have hN := hW.normal_factors_ne_zero
  have hZ0 := (normalizers_ne_zero hω.readoutLegal).2.2
  have hnotΘ : ¬ cellSchur X ∣ Θ := by
    intro h
    have hh := h.trans (show Θ ∣ corner ω.E by rw [normalTheta_diagonal_corner hω]; exact dvd_mul_right _ _)
    have he := polynomialSpan_le_of_dvd (by rw [normalTheta_diagonal_corner hω]; exact mul_ne_zero hN.2.2.2 hZ0) hh
    exact (not_lt_of_ge (hthreshold.trans (Int.ofNat_le.mpr he))) hF'
  have hnotZ : ¬ cellSchur X ∣ Z := by
    intro h
    have hh := h.trans (show Z ∣ corner ω.E by rw [normalTheta_diagonal_corner hω]; exact dvd_mul_left _ _)
    have he := polynomialSpan_le_of_dvd (by rw [normalTheta_diagonal_corner hω]; exact mul_ne_zero hN.2.2.2 hZ0) hh
    exact (not_lt_of_ge (hthreshold.trans (Int.ofNat_le.mpr he))) hF'
  have hnotA : ¬ cellSchur X ∣ A := by
    intro h
    have hw := hω.width_pos_of_nonempty hωW
    obtain ⟨hAi, hAs⟩ := hW.normalA_irreducible_span (show 0 < W.width from hw)
    change cellSchur X ∣ normalizerRow ω at h
    rw [normalizerRow_eq hω] at h
    have he := CornerGluing.MarkedInner.polynomialSpan_eq_of_associated hAi.ne_zero
      (hp.associated_of_dvd hAi h)
    rw [schur_span hX, hAs] at he
    change span X = ω.width at he
    have hVspan := compose_span hη hV.1
    have hfspan := span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV.1) hω.1.1 hinner
    rw [hfspan, hω.1.span_eq] at hVspan
    have hmod := wide_mark_not_dvd hVspan hnd
    apply hmod
    refine ⟨(span T : ℤ), ?_⟩
    change (span X : ℤ) = (span T : ℤ) * η.period + η.width at hXs
    rw [he] at hXs
    linarith [mul_comm (span T : ℤ) η.period]
  have hnotf : ¬ cellSchur X ∣ f := by
    intro h
    have he := hp.associated_of_dvd (irreducible_cellSchur_connected hω.1.1) h
    apply hne
    rw [cellSchur_eq_corner hX, cellSchur_eq_corner hω.1.1]
    apply CornerGluing.cellSchur_eq_of_associated hX.1 hω.1.1.1
    rwa [← cellSchur_eq_corner hX, ← cellSchur_eq_corner hω.1.1]
  have hd : cellSchur X ∣ corner (ω.compose D) :=
    (parent_corner_eq hω hη hD hC hPar).symm ▸ parent_child_dvd hη hC hC₂ hT
  rw [source_corner_product hω hD hD₂ hdis] at hd
  have hB : cellSchur X ∣ B := by
    have h := (hp.prime.dvd_or_dvd hd).resolve_right (fun h => hnotf (hp.prime.dvd_of_dvd_pow h))
    have h := (hp.prime.dvd_or_dvd h).resolve_right (fun h => hnotZ (hp.prime.dvd_of_dvd_pow h))
    have h := (hp.prime.dvd_or_dvd h).resolve_left (fun h => by
      rcases hp.prime.dvd_or_dvd h with h | h
      · exact hnotΘ h
      · exact hnotA (hp.prime.dvd_of_dvd_pow h))
    exact hp.prime.dvd_of_dvd_pow h
  have hHat := hW.isSkew_hatMarkWindow hωW
  have hB' : B = cellSchur W.hatMarkWindow := by
    change normalizerColumn ω = _
    rw [normalizerColumn_eq hω]
    change W.normalB hW = _
    have hn : W.W.Nonempty := hωW
    rw [CornerGluing.MarkedInner.normalB, dite_eq_left hn,
      CornerGluing.MarkedInner.hatMarkB, cornerCellSchur_eq]
  rw [hB'] at hB
  obtain ⟨Y, hY, he⟩ := component_of_prime hHat hX hB
  exact ⟨Y, hY, he.symm⟩

private abbrev lower (ω : MarkedInner) := (cmark ω).lowerCap
private abbrev alignedUpper (ω : MarkedInner) :=
  CornerGluing.translate (-ω.v) (cmark ω).upperCap
private abbrev hat (ω : MarkedInner) := (cmark ω).hatMarkWindow

/-- In the mixed `(V,H)` reading the two aligned cap fibers share the same right endpoint.
Their containment direction is determined by the two actual tail phases. -/
theorem mixed_cap_intervals {ω : MarkedInner} (hω : ω.IsLegalNonempty) (hc : ω.case = .d)
    {s t : ℤ} (hph : ω.IsPhases s t) {a r : ℤ} (ha : 0 ≤ a) (hw : a < ω.widthZ) :
    (ω.cell a r ∈ lower ω ↔ ω.lo a ≤ r ∧ r ≤ ω.hi a - 1) ∧
      (ω.cell a r ∈ alignedUpper ω ↔ ω.lo a + ω.dLo a ≤ r ∧ r ≤ ω.hi a - 1) ∧
      (a < s → (ω.cell a r ∈ lower ω → ω.cell a r ∈ alignedUpper ω)) ∧
      (t ≤ a → (ω.cell a r ∈ alignedUpper ω → ω.cell a r ∈ lower ω)) := by
  have hq := hω.width_lt_period
  have hB := MarkedInner.d_E_facts hω hc hph ha (by omega : a ≤ ω.widthZ - 1)
  have hL : ω.cell a r ∈ lower ω ↔ ω.lo a ≤ r ∧ r ≤ ω.hi a - 1 := by
    change (ω.cell a r ∈ (CornerGluing.diagramInterior ω.E).filter
      (fun x => CornerGluing.content x < CornerGluing.minContent ω.E + ω.width)) ↔ _
    rw [mem_filter, CornerGluing.diagramInterior, mem_filter]
    have hcontent : CornerGluing.content (ω.cell a r) = CornerGluing.minContent ω.E + a :=
      ω.content_cell a r
    change (ω.cell a r ∈ ω.E ∧ ω.cell a r + SkewGluing.eCell ∈ ω.E) ∧ _ ↔ _
    have hBand : CornerGluing.content (ω.cell a r) < CornerGluing.minContent ω.E + ω.width := by
      rw [hcontent]
      change minContent ω.E + a < minContent ω.E + ω.widthZ
      omega
    rw [ω.cell_add_e, hω.mem_E, hω.mem_E]
    simp only [hBand, and_true]
    omega
  have hU : ω.cell a r ∈ alignedUpper ω ↔ ω.lo a + ω.dLo a ≤ r ∧ r ≤ ω.hi a - 1 := by
    change ω.cell a r ∈ CornerGluing.translate (-ω.v) (cmark ω).upperCap ↔ _
    rw [CornerGluing.mem_translate, sub_neg_eq_add, ω.cell_add_v]
    change (ω.cell (a + ω.period) (r + ω.rowShift) ∈
      (CornerGluing.diagramInterior ω.E).filter (fun x =>
        CornerGluing.minContent ω.E + ω.period - 1 < CornerGluing.content x)) ↔ _
    rw [mem_filter, CornerGluing.diagramInterior, mem_filter]
    have hcontent : CornerGluing.content (ω.cell (a + ω.period) (r + ω.rowShift)) =
        CornerGluing.minContent ω.E + (a + ω.period) :=
      ω.content_cell _ _
    change (ω.cell (a + ω.period) (r + ω.rowShift) ∈ ω.E ∧
      ω.cell (a + ω.period) (r + ω.rowShift) + SkewGluing.eCell ∈ ω.E) ∧ _ ↔ _
    rw [ω.cell_add_e, hω.mem_E, hω.mem_E, hcontent]
    have he := hB.1
    unfold MarkedInner.dHi at he
    unfold MarkedInner.dLo
    omega
  refine ⟨hL, hU, ?_, ?_⟩
  · intro hs h
    rw [hL] at h
    rw [hU]
    have he := hB.2.2.2.2.2.2 hs
    omega
  · intro ht h
    rw [hU] at h
    rw [hL]
    have he := hB.2.2.2.2.1 ht
    omega

private theorem component_through {D : Diagram} {x : ℤ × ℤ} (hx : x ∈ D) :
    ∃ C ∈ CornerGluing.edgeComponents D, x ∈ C := by
  have he : x ∈ (CornerGluing.edgeComponents D).biUnion id := by
    rw [CornerGluing.biUnion_edgeComponents]; exact hx
  exact mem_biUnion.mp he

private theorem component_restrict {A B C : Diagram} (hAB : A ⊆ B)
    (hC : C ∈ CornerGluing.edgeComponents A) {x : ℤ × ℤ} (hx : x ∈ C)
    {Y : Diagram} (hY : Y ∈ CornerGluing.edgeComponents B) (hxY : x ∈ Y) :
    C ⊆ Y := by
  classical
  have hCc := CornerGluing.isEdgeConnected_component hC
  intro y hy
  rw [CornerGluing.component_eq_of_mem hY hxY, mem_filter]
  have hr : DiagReach C x y := hCc.2 x hx y hy
  exact ⟨hAB (CornerGluing.component_subset hC hy),
    SkewGluing.DiagReach.mono (fun _ hy' => hAB (CornerGluing.component_subset hC hy')) hr⟩

private theorem content_component {D C : Diagram} (hD : IsSkew D)
    (hC : C ∈ CornerGluing.edgeComponents D) {x y : ℤ × ℤ}
    (hx : x ∈ C) (hy : y ∈ D)
    (h : ∀ z : ℤ, min (content x) (content y) ≤ z → z ≤ max (content x) (content y) →
      z ∈ contents D) : y ∈ C := by
  have extend (u v : ℤ × ℤ) (hu : u ∈ D) (hv : v ∈ D)
      (hclose : |content u - content v| ≤ 1) : DiagReach D u v := by
    unfold content at hclose
    have hd := abs_le.mp hclose
    by_cases hr : u.1 ≤ v.1
    · by_cases hc : u.2 ≤ v.2
      · exact CornerGluing.IsSkew.reach_of_le hD hu hv hr hc
      · have he : u.1 = v.1 ∧ u.2 = v.2 + 1 := by omega
        exact Relation.ReflTransGen.single ⟨hu, hv, cellAdj_iff.mpr (Or.inl ⟨he.1, Or.inl he.2⟩)⟩
    · by_cases hc : v.2 ≤ u.2
      · exact (CornerGluing.IsSkew.reach_of_le hD hv hu (by omega) hc).symm
      · have he : v.1 + 1 = u.1 ∧ v.2 = u.2 := by omega
        exact Relation.ReflTransGen.single ⟨hu, hv, cellAdj_iff.mpr (Or.inr ⟨he.2.symm, Or.inl he.1.symm⟩)⟩
  have connect (u v : ℤ × ℤ) (hu : u ∈ D) (hv : v ∈ D)
      (huv : content u ≤ content v)
      (hh : ∀ z, content u ≤ z → z ≤ content v → z ∈ contents D) : DiagReach D u v := by
    have aux (n : ℕ) (u : ℤ × ℤ) (hu : u ∈ D) (hn : content v = content u + n)
        (hh : ∀ z, content u ≤ z → z ≤ content v → z ∈ contents D) : DiagReach D u v := by
      induction n generalizing u with
      | zero =>
        apply extend u v hu hv
        rw [abs_le]
        omega
      | succ n ih =>
        have hm := hh (content u + 1) (by omega) (by omega)
        obtain ⟨w, hw, hwe⟩ := mem_image.mp hm
        have h₁ := extend u w hu hw (abs_le.mpr ⟨by omega, by omega⟩)
        have h₂ := ih w hw (by omega) (fun z hz hz' => hh z (by omega) hz')
        exact h₁.trans h₂
    exact aux (content v - content u).toNat u hu (by omega) hh
  have hxD := CornerGluing.component_subset hC hx
  have hr : DiagReach D x y := by
    rcases le_total (content x) (content y) with hxy | hyx
    · exact connect x y hxD hy hxy (by simpa only [min_eq_left hxy, max_eq_right hxy] using h)
    · exact (connect y x hy hxD hyx (by
        simpa only [min_eq_right hyx, max_eq_left hyx] using h)).symm
  classical
  rw [CornerGluing.component_eq_of_mem hC hx]
  exact mem_filter.mpr ⟨hy, hr⟩

private theorem span_mono {D E : Diagram} (h : D ⊆ E) : span D ≤ span E :=
  card_le_card (Finset.image_mono content h)

private theorem cap_union {ω : MarkedInner} (hω : ω.IsLegalNonempty) :
    hat ω = lower ω ∪ alignedUpper ω :=
  (toCornerMark_isLegal hω.1).hatMarkWindow_eq_caps hω.2

private theorem hat_bounds {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    {x : ℤ × ℤ} (hx : x ∈ hat ω) :
    0 ≤ content x - minContent ω.E ∧ content x - minContent ω.E < ω.widthZ := by
  have hh := (toCornerMark_isLegal hω.1).hatMarkWindow_eq_band hω.2
  rw [show hat ω = (cmark ω).hatMarkWindow from rfl, hh] at hx
  have h := (mem_filter.mp hx).2
  change minContent ω.E ≤ content x ∧ content x ≤ minContent ω.E + ω.widthZ - 1 at h
  omega

private theorem cap_fiber_transfer {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (hc : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t)
    {x : ℤ × ℤ} (hx : x ∈ hat ω) :
    (content x - minContent ω.E < s → x ∈ alignedUpper ω) ∧
    (t ≤ content x - minContent ω.E → x ∈ lower ω) := by
  obtain ⟨a, r, rfl⟩ := ω.exists_cell x
  have hb := hat_bounds hω hx
  rw [ω.content_cell, add_sub_cancel_left] at hb ⊢
  have hh := mixed_cap_intervals hω hc hph (r := r) hb.1 hb.2
  rw [cap_union hω, mem_union] at hx
  exact ⟨fun hs => hx.elim (hh.2.2.1 hs) id, fun ht => hx.elim id (hh.2.2.2 ht)⟩

/-- A hat component longer than every cap component is the union of two actual cap
components. Both contain a cell on each diagonal in the interval between the two phases. -/
theorem hat_component_caps {ω : MarkedInner} (hω : ω.IsLegalNonempty) (hc : ω.case = .d)
    {s t : ℤ} (hph : ω.IsPhases s t)
    {Y : Diagram} (hY : Y ∈ CornerGluing.edgeComponents (hat ω)) {R : ℤ}
    (hl : ∀ A ∈ CornerGluing.edgeComponents (lower ω), (span A : ℤ) ≤ R)
    (hu : ∀ A ∈ CornerGluing.edgeComponents (alignedUpper ω), (span A : ℤ) ≤ R)
    (hlarge : R < span Y) :
    ∃ L ∈ CornerGluing.edgeComponents (lower ω),
      ∃ U ∈ CornerGluing.edgeComponents (alignedUpper ω), Y = L ∪ U ∧
        (span Y : ℤ) + (s - t) ≤ (span L : ℤ) + span U := by
  classical
  have hω' := toCornerMark_isLegal hω.1
  have hLc : IsSkew (lower ω) := hω'.isSkew_lowerCap hω.2
  have hUc : IsSkew (alignedUpper ω) :=
    isSkew_translate _ (hω'.isSkew_upperCap hω.2)
  have hYc := CornerGluing.isConnectedSkew_component (hω'.isSkew_hatMarkWindow hω.2) hY
  have hlt : t < s := hω.phases_lt (Or.inr hc) hph
  have nl : ¬ Y ⊆ lower ω := by
    intro hsub
    obtain ⟨x, hx⟩ := hYc.2.1
    obtain ⟨L, hL, hxL⟩ := component_through (hsub hx)
    have hle := span_mono (component_restrict hsub
      (CornerGluing.edgeComponents_eq_singleton hYc.2 ▸ mem_singleton_self Y) hx hL hxL)
    exact (not_lt_of_ge ((Int.ofNat_le.mpr hle).trans (hl L hL))) hlarge
  have nu : ¬ Y ⊆ alignedUpper ω := by
    intro hsub
    obtain ⟨x, hx⟩ := hYc.2.1
    obtain ⟨U, hU, hxU⟩ := component_through (hsub hx)
    have hle := span_mono (component_restrict hsub
      (CornerGluing.edgeComponents_eq_singleton hYc.2 ▸ mem_singleton_self Y) hx hU hxU)
    exact (not_lt_of_ge ((Int.ofNat_le.mpr hle).trans (hu U hU))) hlarge
  obtain ⟨x, hxY, hx⟩ : ∃ x ∈ Y, x ∉ lower ω := by
    by_contra! h
    exact nl h
  obtain ⟨y, hyY, hy⟩ : ∃ y ∈ Y, y ∉ alignedUpper ω := by
    by_contra! h
    exact nu h
  have hxH := CornerGluing.component_subset hY hxY
  have hyH := CornerGluing.component_subset hY hyY
  have hxt : content x - minContent ω.E < t :=
    lt_of_not_ge (fun h => hx ((cap_fiber_transfer hω hc hph hxH).2 h))
  have hys : s ≤ content y - minContent ω.E :=
    le_of_not_gt (fun h => hy ((cap_fiber_transfer hω hc hph hyH).1 h))
  obtain ⟨L, hL, hyL⟩ := component_through
    ((cap_fiber_transfer hω hc hph hyH).2 (by omega))
  obtain ⟨U, hU, hxU⟩ := component_through
    ((cap_fiber_transfer hω hc hph hxH).1 (by omega))
  have hLsub : lower ω ⊆ hat ω := by rw [cap_union hω]; exact subset_union_left
  have hUsub : alignedUpper ω ⊆ hat ω := by rw [cap_union hω]; exact subset_union_right
  have hsubL := component_restrict hLsub hL hyL hY hyY
  have hsubU := component_restrict hUsub hU hxU hY hxY
  have hi {a b k : ℤ} (ha : a ∈ contents Y) (hb : b ∈ contents Y)
      (h₁ : a ≤ k) (h₂ : k ≤ b) : k ∈ contents Y :=
    (hasDiagonalShape_of_isConnectedSkew hYc).between ha hb h₁ h₂
  have inL {z : ℤ × ℤ} (hz : z ∈ Y) (ht : t ≤ content z - minContent ω.E) : z ∈ L := by
    have hzH := CornerGluing.component_subset hY hz
    apply content_component hLc hL hyL ((cap_fiber_transfer hω hc hph hzH).2 ht)
    intro k hmin hmax
    have hkY : k ∈ contents Y := by
      rcases le_total (content y) (content z) with h | h
      · exact hi (content_mem_contents hyY) (content_mem_contents hz) (by omega) (by omega)
      · exact hi (content_mem_contents hz) (content_mem_contents hyY) (by omega) (by omega)
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hkY
    exact content_mem_contents ((cap_fiber_transfer hω hc hph
      (CornerGluing.component_subset hY hv)).2 (by omega))
  have inU {z : ℤ × ℤ} (hz : z ∈ Y) (hs : content z - minContent ω.E < s) : z ∈ U := by
    have hzH := CornerGluing.component_subset hY hz
    apply content_component hUc hU hxU ((cap_fiber_transfer hω hc hph hzH).1 hs)
    intro k hmin hmax
    have hkY : k ∈ contents Y := by
      rcases le_total (content x) (content z) with h | h
      · exact hi (content_mem_contents hxY) (content_mem_contents hz) (by omega) (by omega)
      · exact hi (content_mem_contents hz) (content_mem_contents hxY) (by omega) (by omega)
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hkY
    exact content_mem_contents ((cap_fiber_transfer hω hc hph
      (CornerGluing.component_subset hY hv)).1 (by omega))
  have hcover : Y = L ∪ U := by
    refine Subset.antisymm ?_ (union_subset hsubL hsubU)
    intro z hz
    by_cases hk : t ≤ content z - minContent ω.E
    · exact mem_union_left _ (inL hz hk)
    · exact mem_union_right _ (inU hz (by omega))
  have hOverlap : Ico (minContent ω.E + t) (minContent ω.E + s) ⊆
      contents L ∩ contents U := by
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := mem_Ico.mp hk
    have hkY : k ∈ contents Y :=
      hi (content_mem_contents hxY) (content_mem_contents hyY) (by omega) (by omega)
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hkY
    exact mem_inter.mpr ⟨content_mem_contents (inL hz (by omega)),
      content_mem_contents (inU hz (by omega))⟩
  have hcount := card_le_card hOverlap
  rw [Int.card_Ico] at hcount
  have hSum := card_union_add_card_inter (contents L) (contents U)
  have hYcontent : contents Y = contents L ∪ contents U := by
    rw [hcover]
    exact image_union L U
  rw [← hYcontent] at hSum
  change span Y + (contents L ∩ contents U).card = span L + span U at hSum
  exact ⟨L, hL, U, hU, hcover, by omega⟩

private theorem cap_component_thickness {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (hc : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t)
    {Y L U : Diagram} (hY : Y ∈ CornerGluing.edgeComponents (hat ω))
    (hL : L ∈ CornerGluing.edgeComponents (lower ω))
    (hU : U ∈ CornerGluing.edgeComponents (alignedUpper ω))
    (he : Y = L ∪ U) {n : ℕ} (hl : DiagonalBound n L) (hu : DiagonalBound n U) :
    DiagonalBound n Y := by
  have hω' := toCornerMark_isLegal hω.1
  have hLc : IsSkew (lower ω) := hω'.isSkew_lowerCap hω.2
  have hUc : IsSkew (alignedUpper ω) := isSkew_translate _ (hω'.isSkew_upperCap hω.2)
  have hst := hω.phases_lt (Or.inr hc) hph
  have full {D A : Diagram} (hD : IsSkew D) (hA : A ∈ CornerGluing.edgeComponents D)
      {z : ℤ} (h : (CornerGluing.diagRows A z).Nonempty) :
      CornerGluing.diagRows D z ⊆ CornerGluing.diagRows A z := by
    obtain ⟨r, hr⟩ := h
    intro k hk
    have hx := CornerGluing.mem_diagRows.mp hr
    have hy := CornerGluing.mem_diagRows.mp hk
    exact CornerGluing.mem_diagRows.mpr (content_component hD hA hx hy (by
      intro v h₁ h₂
      have hv : v = z := by simp [content] at h₁ h₂; omega
      exact CornerGluing.mem_contents_iff.mpr ⟨k, hv.symm ▸ hy⟩))
  intro z
  have hdiag : CornerGluing.diagRows Y z =
      CornerGluing.diagRows L z ∪ CornerGluing.diagRows U z := by
    ext r
    simp only [CornerGluing.mem_diagRows, he, mem_union]
  rw [hdiag]
  by_cases hLo : (CornerGluing.diagRows L z).Nonempty
  · by_cases hUp : (CornerGluing.diagRows U z).Nonempty
    · by_cases hzs : z - minContent ω.E < s
      · have hsub : CornerGluing.diagRows L z ⊆ CornerGluing.diagRows U z := by
          intro r hr
          have hx := CornerGluing.mem_diagRows.mp hr
          have hYx : (r, r + z) ∈ Y := by rw [he]; exact mem_union_left _ hx
          have h := (cap_fiber_transfer hω hc hph (CornerGluing.component_subset hY hYx)).1
          exact full hUc hU hUp (CornerGluing.mem_diagRows.mpr
            (h (by simpa [content] using hzs)))
        rw [union_eq_right.mpr hsub]
        exact hu z
      · have hsub : CornerGluing.diagRows U z ⊆ CornerGluing.diagRows L z := by
          intro r hr
          have hx := CornerGluing.mem_diagRows.mp hr
          have hYx : (r, r + z) ∈ Y := by rw [he]; exact mem_union_right _ hx
          have h := (cap_fiber_transfer hω hc hph (CornerGluing.component_subset hY hYx)).2
          exact full hLc hL hLo (CornerGluing.mem_diagRows.mpr
            (h (by simp only [content]; omega)))
        rw [union_eq_left.mpr hsub]
        exact hl z
    · rw [not_nonempty_iff_eq_empty.mp hUp, union_empty]
      exact hl z
  · rw [not_nonempty_iff_eq_empty.mp hLo, empty_union]
    exact hu z

private theorem cap_factors {ω : MarkedInner} (hω : ω.IsLegalNonempty) :
    cellSchur (lower ω) ∣ corner ω.E ∧ cellSchur (alignedUpper ω) ∣ corner ω.E := by
  let h := toCornerMark_isLegal hω.1
  have hu : cellSchur (alignedUpper ω) = cellSchur (cmark ω).upperCap :=
    cellSchur_translate (-ω.v) (cmark ω).upperCap
  have hE := normalTheta_diagonal_corner hω.1
  change corner ω.E = (cmark ω).normalTheta h * _ at hE
  have hw : (cmark ω).W.Nonempty := hω.2
  rw [CornerGluing.MarkedInner.normalTheta, dite_eq_left hw,
    CornerGluing.MarkedInner.capTheta, cornerCellSchur_eq, cornerCellSchur_eq] at hE
  rw [hu, hE]
  exact ⟨(dvd_mul_right _ _).trans (dvd_mul_right _ _),
    (dvd_mul_left _ _).trans (dvd_mul_right _ _)⟩

private theorem cap_private_of_span {η : MarkedInner} (hη : η.IsLegal)
    {V A : Diagram} (hV : Plan.IsRibbon V) (hV₂ : 2 ≤ V.card)
    (hA : IsConnectedSkew A) (hu : η.width < span A)
    (hd : cellSchur A ∣ corner (η.compose V)) :
    ∃ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior η.E),
      cellSchur A = cellSchur Z := by
  let U := cmark η
  let h := toCornerMark_isLegal hη
  have hTransport := h.corner_transport hV.1 hV₂
  have hprod : U.childProduct h V hV.1.1 = 1 := by
    have he : CornerGluing.edgeComponents (CornerGluing.diagramInterior V) = ∅ := by
      rw [interior_ribbon hV]; simp [CornerGluing.edgeComponents]
    unfold CornerGluing.MarkedInner.childProduct
    apply Finset.prod_eq_one
    intro X _
    exact False.elim (notMem_empty X.val (he ▸ X.property))
  rw [hprod, mul_one, cornerCellSchur_eq, toCornerMark_compose] at hTransport
  change cellSchur A ∣ cellSchur (CornerGluing.diagramInterior (η.compose V)) at hd
  rw [hTransport, CornerGluing.MarkedInner.transportScalar] at hd
  have hi := irreducible_cellSchur_connected hA
  have exclude {P : Lambda} (hP : P ≠ 0) (hs : (polynomialSpan P : ℤ) ≤ η.width) :
      ¬ cellSchur A ∣ P := by
    intro hp
    have hl := polynomialSpan_le_of_dvd hP hp
    rw [schur_span hA] at hl
    exact (not_lt_of_ge ((Int.ofNat_le.mpr hl).trans hs)) (by exact_mod_cast hu)
  obtain ⟨hA0, hB0, _, hΘ0⟩ := h.normal_factors_ne_zero
  obtain ⟨hAl, hBl⟩ := h.normal_mark_spans
  have hΘl : (polynomialSpan (U.normalTheta h) : ℤ) ≤ η.width := by
    have hh := h.normalTheta_span_le
    change (polynomialSpan (U.normalTheta h) : ℤ) ≤ max 0 ((η.width : ℤ) - 1) at hh
    exact hh.trans (max_le (Int.natCast_nonneg _) (by omega))
  have hp := hi.prime
  have hZ : cellSchur A ∣ U.normalC h := by
    apply hp.dvd_of_dvd_pow
    apply (hp.dvd_or_dvd hd).resolve_left
    intro he
    rcases hp.dvd_or_dvd he with he | he
    · rcases hp.dvd_or_dvd he with he | he
      · exact exclude hΘ0 hΘl he
      · exact exclude hA0 hAl (hp.dvd_of_dvd_pow he)
    · exact exclude hB0 hBl (hp.dvd_of_dvd_pow he)
  have hZ' : cellSchur A ∣ corner η.E := by
    rw [normalTheta_diagonal_corner hη, normalizerDiagonal_eq hη]
    exact hZ.trans (dvd_mul_left _ _)
  exact component_of_prime (CornerGluing.IsSkew.interior hη.1.1.1) hA hZ'

private theorem hat_schur {ω : MarkedInner} (hω : ω.IsLegalNonempty) :
    normalizerColumn ω = cellSchur (hat ω) := by
  rw [normalizerColumn_eq hω.1]
  change (cmark ω).normalB (toCornerMark_isLegal hω.1) = _
  have hw : (cmark ω).W.Nonempty := hω.2
  rw [CornerGluing.MarkedInner.normalB, dite_eq_left hw,
    CornerGluing.MarkedInner.hatMarkB, cornerCellSchur_eq]

private theorem mixed_nonempty {ω : MarkedInner} (hω : ω.IsLegal) (hm : ω.case.IsMixed) :
    ω.IsLegalNonempty := by
  refine ⟨hω, ?_⟩
  rcases hω.1.2 with h | h
  · have hc := h.2.2
    rcases hm with hm | hm <;> rw [hm] at hc <;> cases hc
  · exact h.1

private theorem dForm_hat_schur {ω : MarkedInner} (hω : ω.IsLegal) :
    normalizerColumn ω.dForm = normalizerColumn ω := by
  unfold MarkedInner.dForm
  split_ifs with hc
  · unfold normalizerColumn
    exact Plan.MarkedInner.cellSchur_hatMarkFin_rotate hω.1 hω.2.2.1
  · rfl

private theorem dForm_inner_schur (ω : MarkedInner) : cellSchur ω.dForm.E = cellSchur ω.E := by
  unfold MarkedInner.dForm
  split_ifs
  · exact cellSchur_rotate _
  · rfl

private theorem has_diagonal_bound (X : Diagram) : ∃ n, DiagonalBound n X :=
  ⟨X.card, fun _ => card_image_le.trans (card_le_card (filter_subset _ _))⟩

set_option maxHeartbeats 1000000 in
-- The proof combines the two diagram APIs for actual component and span transport.
/-- `prop:heterogeneous-ribbon`. The strict entry supplies a connected inherited ribbon
of span at least two and a different actual candidate interior component. Parent and
inherited inner equalities are the only Schur equalities assumed. -/
theorem heterogeneous_ribbon_impossible {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    {D C V T : Diagram}
    (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : Plan.IsRibbon V)
    (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hm : 2 ≤ span V)
    (hdis : CornerGluing.HasDiscreteInterior D) (hnd : ¬ η.period ∣ ω.period)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hT : T ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    (hne : cellSchur (η.compose T) ≠ cellSchur ω.E) : False := by
  have hV₂ : 2 ≤ V.card := hV.2.symm ▸ hm
  have hωn := mixed_nonempty hω hmω
  obtain ⟨Y₀, hY₀, he₀⟩ := different_child_is_hat hω hη hωn.2 hD hC hV hD₂ hC₂ hV₂
    hdis hnd hPar hinner hT hne
  let W := ω.dForm
  have hW := dForm_legalNonempty hω hmω
  have hd := dForm_case_d hmω
  obtain ⟨s, t, hph⟩ := hW.exists_phases
  have hTc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hT
  have hXc := hη.isConnectedSkew_compose hTc
  have hx : cellSchur (η.compose T) ∣ cellSchur (hat W) := by
    rw [← hat_schur hW, dForm_hat_schur hω, hat_schur hωn, ← he₀]
    exact component_factor ((toCornerMark_isLegal hω).isSkew_hatMarkWindow hωn.2) hY₀
  have hHat := (toCornerMark_isLegal hW.1).isSkew_hatMarkWindow hW.2
  obtain ⟨Y, hY, he⟩ := component_of_prime hHat hXc hx
  have hYc := CornerGluing.isConnectedSkew_component hHat hY
  have heW : cellSchur (η.compose V) = cellSchur W.E := hinner.trans (dForm_inner_schur ω).symm
  have hcorner := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq
    (hη.isConnectedSkew_compose hV.1) hW.1.1.1 heW
  rw [cornerCellSchur_eq, cornerCellSchur_eq] at hcorner
  have hWE : corner (η.compose V) = corner W.E := hcorner
  let R := max (η.width : ℤ) (η.period - η.width - 2)
  have hR : (polynomialSpan (corner W.E) : ℤ) ≤ R :=
    hWE ▸ ribbon_corner_span hη hV hV₂
  have hp := hη.period_pos
  have hu : (η.width : ℤ) < η.period := hη.2.2.1.2
  have hu0 : (0 : ℤ) < η.width := by
    exact_mod_cast hη.width_pos_of_nonempty (mixed_nonempty hη hmη).2
  have hRq : R < η.period := max_lt hu (by omega)
  have hTpos : 0 < span T := card_pos.mpr (hTc.2.1.image _)
  have hYs : (span Y : ℤ) = (span T : ℤ) * η.period + η.width := by
    rw [← span_eq_of_cellSchur_eq hXc hYc he]
    exact compose_span hη hTc
  have hwide : R < (span Y : ℤ) := by
    have ht : 1 ≤ (span T : ℤ) := by exact_mod_cast hTpos
    have hmul := mul_le_mul_of_nonneg_right ht hp.le
    omega
  have hc0 : corner W.E ≠ 0 := by
    change cellSchur (CornerGluing.diagramInterior W.E) ≠ 0
    rw [skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hW.1.1.1.1)]
    exact CornerGluing.cellSchur_ne_zero _ _
  have capBound {A : Diagram} (hA : IsConnectedSkew A) (hd : cellSchur A ∣ corner W.E) :
      (span A : ℤ) ≤ R := by
    have h := polynomialSpan_le_of_dvd hc0 hd
    rw [schur_span hA] at h
    exact (Int.ofNat_le.mpr h).trans hR
  have hLsk := (toCornerMark_isLegal hW.1).isSkew_lowerCap hW.2
  have hUsk : IsSkew (alignedUpper W) :=
    isSkew_translate _ ((toCornerMark_isLegal hW.1).isSkew_upperCap hW.2)
  obtain ⟨hLfactor, hUfactor⟩ := cap_factors hW
  have hl : ∀ A ∈ CornerGluing.edgeComponents (lower W), (span A : ℤ) ≤ R := by
    intro A hA
    exact capBound (CornerGluing.isConnectedSkew_component hLsk hA)
      ((component_factor hLsk hA).trans hLfactor)
  have huw : ∀ A ∈ CornerGluing.edgeComponents (alignedUpper W), (span A : ℤ) ≤ R := by
    intro A hA
    exact capBound (CornerGluing.isConnectedSkew_component hUsk hA)
      ((component_factor hUsk hA).trans hUfactor)
  obtain ⟨L, hL, U, hU, hcover, hsum⟩ := hat_component_caps hW hd hph hY hl huw hwide
  have hst := hW.phases_lt (Or.inr hd) hph
  have hT₁ : span T = 1 := by
    by_contra hn
    have ht : 2 ≤ (span T : ℤ) := by
      exact_mod_cast (show 2 ≤ span T by omega)
    have hmul := mul_le_mul_of_nonneg_right ht hp.le
    have hLq := hl L hL
    have hUq := huw U hU
    omega
  have hYs' : (span Y : ℤ) = η.period + η.width := by
    rw [hT₁, Nat.cast_one, one_mul] at hYs
    exact hYs
  have hLwidth : η.width < span L := by
    by_contra! h
    have hL' : (span L : ℤ) ≤ η.width := by exact_mod_cast h
    have hU' := huw U hU
    omega
  have hUwidth : η.width < span U := by
    by_contra! h
    have hU' : (span U : ℤ) ≤ η.width := by exact_mod_cast h
    have hL' := hl L hL
    omega
  have hLc := CornerGluing.isConnectedSkew_component hLsk hL
  have hUc := CornerGluing.isConnectedSkew_component hUsk hU
  have hLdiv := (component_factor hLsk hL).trans hLfactor
  have hUdiv := (component_factor hUsk hU).trans hUfactor
  rw [← hWE] at hLdiv hUdiv
  obtain ⟨L', hL', heL⟩ := cap_private_of_span hη hV hV₂ hLc hLwidth hLdiv
  obtain ⟨U', hU', heU⟩ := cap_private_of_span hη hV hV₂ hUc hUwidth hUdiv
  obtain ⟨x, hx⟩ := MarkedInner.eq_singleton_of_span_one hTc hT₁
  have hYU : cellSchur Y = cellSchur η.E := by
    rw [← he, hx, cellSchur_compose_single]
  classical
  let n := Nat.find (has_diagonal_bound η.E)
  have hn : DiagonalBound n η.E := Nat.find_spec (has_diagonal_bound η.E)
  have hn0 : n ≠ 0 := by
    intro hz
    obtain ⟨x, hx⟩ := hη.1.1.2.1
    obtain ⟨r, c⟩ := x
    have he : r ∈ CornerGluing.diagRows η.E (c - r) := CornerGluing.mem_diagRows.mpr (by
      convert hx using 2; ring)
    have hp := card_pos.mpr ⟨r, he⟩
    have h := hn (c - r)
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hn' : DiagonalBound (k + 1) η.E := by
    have hkn : n = k + 1 := hk
    rw [← hkn]
    exact hn
  have hi := (diagonalBound_interior hη.1.1.1 k).mp hn'
  have hl' := diagonalBound_of_cellSchur_eq hLc.1
    (CornerGluing.isSkew_component (CornerGluing.IsSkew.interior hη.1.1.1) hL') heL
    (hi.mono (CornerGluing.component_subset hL'))
  have hu' := diagonalBound_of_cellSchur_eq hUc.1
    (CornerGluing.isSkew_component (CornerGluing.IsSkew.interior hη.1.1.1) hU') heU
    (hi.mono (CornerGluing.component_subset hU'))
  have hy := cap_component_thickness hW hd hph hY hL hU hcover hl' hu'
  have hf := diagonalBound_of_cellSchur_eq hη.1.1.1 hYc.1 hYU.symm hy
  have hf' := Nat.find_min' (has_diagonal_bound η.E) hf
  omega

/-- The same obstruction with either inherited span: in the one-cell case the equal-inner
corner comparison already forces the candidate interior to be discrete. -/
theorem heterogeneous_ribbon_obstruction {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    {D C V T : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hV : Plan.IsRibbon V) (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card)
    (hdis : CornerGluing.HasDiscreteInterior D) (hnd : ¬ η.period ∣ ω.period)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hT : T ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    (hne : cellSchur (η.compose T) ≠ cellSchur ω.E) : False := by
  by_cases hb : 2 ≤ span V
  · exact heterogeneous_ribbon_impossible hω hη hmω hmη hD hC hV hD₂ hC₂ hb
      hdis hnd hPar hinner hT hne
  have hv : 0 < span V := card_pos.mpr (hV.1.2.1.image _)
  obtain ⟨v, hv⟩ := MarkedInner.eq_singleton_of_span_one hV.1 (by omega)
  have hEq : cellSchur ω.E = cellSchur η.E := by
    rw [hv, cellSchur_compose_single] at hinner
    exact hinner.symm
  let hW := toCornerMark_isLegal hω
  let hU := toCornerMark_isLegal hη
  have hk : CornerGluing.cellSchur (CornerGluing.diagramInterior ((cmark ω).compose D))
      (hW.connected_compose hD).1.interior =
    CornerGluing.cellSchur (CornerGluing.diagramInterior ((cmark η).compose C))
      (hU.connected_compose hC).1.interior := by
    rw [cornerCellSchur_eq, cornerCellSchur_eq, toCornerMark_compose, toCornerMark_compose]
    exact parent_corner_eq hω hη hD hC hPar
  have hi : CornerGluing.cellSchur (cmark ω).E hW.1.1.1 =
      CornerGluing.cellSchur (cmark η).E hU.1.1.1 := by
    rwa [cornerCellSchur_eq, cornerCellSchur_eq]
  have hCd := hW.other_discrete_of_equal_inner hU hD hC hD₂ hC₂ hdis hk hi
  obtain ⟨x, hx⟩ := card_eq_one.mp (hCd T hT)
  exact hne (by rw [hx, cellSchur_compose_single, hEq])

end SkewPeriodComparison.MixedRibbonObstruction
