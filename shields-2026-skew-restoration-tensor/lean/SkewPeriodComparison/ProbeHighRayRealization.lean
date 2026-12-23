-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ProbeHighRayRealization.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ProbeHighRayRealization.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ProbeHighRayRealization.lean (dependency closure of the cell admission)
import SkewPeriodComparison.ProbeOutsideGeometry
import SkewPeriodComparison.OutsideHighRay
import SkewPeriodComparison.RibbonWindowReflection
import SkewPeriodComparison.CandidateHighQuotient
import SkewRibbonPeriod.Reduction.RibbonDecomp

/-!
# Ribbon realization of probe high rays

The actual outside board determines its strip and its normalized pencil; `lem:ribbon-end-recognition`
then acts on that pencil rather than on an independently supplied polynomial.
-/

namespace SkewPeriodComparison.ProbeHighRayRealization

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay

noncomputable section

abbrev probeQ (η : MarkedInner) : ℚ := ((2 * η.period : ℤ) : ℚ)

theorem pencil_eq_mixedOp (Q θ : ℚ) {L : ℕ} (hL : 0 < L) :
    pencil L Q θ = mixedOp Q θ L := by
  have hV : Response.weightDer L = SkewMarkedFactor.wDeriv L := by
    apply MvPolynomial.derivation_ext
    intro j
    rw [← SkewGluing.hh_pnat j, Response.weightDer_hh hL]
    rw [SkewGluing.hh_pnat, SkewMarkedFactor.wDeriv_X]
    push_cast
    simp only [map_sub, map_natCast]
  have hδ : Response.hallDer L = SkewGluing.Plan.pDeriv L := by
    apply MvPolynomial.derivation_ext
    intro j
    rw [← SkewGluing.hh_pnat j, Response.hallDer_hh hL, SkewGluing.hh_pnat,
      SkewGluing.Plan.pDeriv_X]
  rw [pencil, mixedOp, hV, hδ]

/-- The actual section operator and the outside pencil agree on each generator. -/
theorem pencil_eq_ordinaryProbeSectionOp (η : MarkedInner) {L : ℕ} (hL : 0 < L) :
    pencil L (probeQ η) (ordinaryProbePhase η : ℚ) = ordinaryProbeSectionOp η L :=
  pencil_eq_mixedOp _ _ hL

def outsideSource {D : Diagram} {d : ℕ} (P : ProbeOutsideBoard D d) : Fin d → ℤ :=
  (OutsideDeterminant.zetaSet P.profile \ OutsideDeterminant.xiSet P.profile).orderEmbOfFin
    P.source_count

def outsideSink {D : Diagram} {d : ℕ} (P : ProbeOutsideBoard D d) : Fin d → ℤ :=
  (OutsideDeterminant.xiSet P.profile \ OutsideDeterminant.zetaSet P.profile).orderEmbOfFin
    P.sink_count

/-- The actual full cutting-strip cuts, starting at content zero. -/
def stripCuts {D : Diagram} {d : ℕ} (P : ProbeOutsideBoard D d) : Finset ℕ :=
  (OutsideDeterminant.xiSet P.profile ∩ OutsideDeterminant.zetaSet P.profile).image Int.toNat

private theorem source_nonneg {D : Diagram} {d : ℕ} (P : ProbeOutsideBoard D d) (i : Fin d) :
    0 ≤ outsideSource P i := by
  have hi := orderEmbOfFin_mem _ P.source_count i
  obtain ⟨j, -, hj⟩ := mem_image.mp (mem_sdiff.mp hi).1
  rw [outsideSource, ← hj]
  exact P.profile.zeta_nonneg j

private theorem source_zero {D : Diagram} (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) : outsideSource P 0 = 0 := by
  let S := OutsideDeterminant.zetaSet P.profile \ OutsideDeterminant.xiSet P.profile
  have hz : (0 : ℤ) ∈ S := (OutsideDeterminant.mem_sources hH 0).mpr (Or.inl rfl)
  have hr : (0 : ℤ) ∈ Set.range (S.orderEmbOfFin P.source_count) := by
    rwa [range_orderEmbOfFin]
  obtain ⟨i, hi⟩ := hr
  have hle := (S.orderEmbOfFin P.source_count).monotone (show (0 : Fin (B.t + 1)) ≤ i by simp)
  change outsideSource P 0 ≤ _ at hle
  rw [hi] at hle
  exact le_antisymm hle (source_nonneg P 0)

private theorem sink_last {D : Diagram} (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) : outsideSink P (Fin.last B.t) = P.profile.xi 0 := by
  let S := OutsideDeterminant.xiSet P.profile \ OutsideDeterminant.zetaSet P.profile
  have hz : P.profile.xi 0 ∈ S :=
    (OutsideDeterminant.mem_sinks hH _).mpr (Or.inl rfl)
  have hr : P.profile.xi 0 ∈ Set.range (S.orderEmbOfFin P.sink_count) := by
    rwa [range_orderEmbOfFin]
  obtain ⟨i, hi⟩ := hr
  have hle := (S.orderEmbOfFin P.sink_count).monotone (Fin.le_last i)
  change _ ≤ outsideSink P (Fin.last B.t) at hle
  rw [hi] at hle
  have hm := orderEmbOfFin_mem _ P.sink_count (Fin.last B.t)
  obtain ⟨j, -, hj⟩ := mem_image.mp (mem_sdiff.mp hm).1
  apply le_antisymm _ hle
  rw [outsideSink, ← hj]
  exact P.profile.xi_strictAnti.antitone (Fin.zero_le j)

/-- A section grid consists of the actual diagonal lengths and the actual subdiagonal spans.
Its order is the order of this board; no matching of the two parents' orders is required. -/
structure SectionGrid {D : Diagram} (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1)) : Prop where
  diagonal : ∀ i, (P.length i : ℕ) = B.m + B.a * B.k i
  band : ∀ i : Fin B.t, outsideSink P i.castSucc - outsideSource P i.succ = (B.m : ℤ)

private theorem outside_section_span {V : Diagram} (hV : IsConnectedSkew V) {m : ℕ}
    (hm : 0 < m) (hmV : span V = m) (S : Finset ℤ) {c r : ℤ}
    (hEq : OutsideDeterminant.stripSchur CornerGluing.hh S c r = cellSchur V) :
    r - c = (m : ℤ) := by
  let j : ℕ+ := ⟨m, hm⟩
  have hdeg := degreeOf_cellSchur_span hV j hmV.symm
  have hcr : c < r := by
    rcases lt_trichotomy c r with h | rfl | h
    · exact h
    · rw [OutsideDeterminant.stripSchur_self, CornerGluing.hh_zero] at hEq
      simp [← hEq] at hdeg
    · rw [OutsideDeterminant.stripSchur_of_lt CornerGluing.hh
        (fun _ h => CornerGluing.hh_of_neg h) S h] at hEq
      simp [← hEq] at hdeg
  obtain ⟨n, P, _, hxi, _, hschur⟩ := OutsideDeterminant.stripSchur_eq_cellSchur S hcr
  have hP : cellSchur P.cells = cellSchur V :=
    (SkewRibbonPeriod.skewCellSchur_eq_corner P.isSkew_cells).trans (hschur.trans hEq)
  have hspan := span_eq_of_cellSchur_eq P.isConnectedSkew_cells hV hP
  have hspan' : CornerGluing.span P.cells = m := hspan.trans hmV
  rw [P.span_cells_eq_topVar] at hspan'
  rw [← hxi, ← P.topVar_coe]
  exact_mod_cast hspan'

/-- The matched diagonal grid supplies the positions. The subdiagonal widths are recovered
from equality with the actual common component function. -/
theorem SectionGrid.of_component {D V : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1))
    (hV : IsConnectedSkew V) (hmV : span V = B.m)
    (hdiag : ∀ i, (P.length i : ℕ) = B.m + B.a * B.k i)
    (hsub : ∀ i : Fin B.t, P.entry i.succ i.castSucc = cellSchur V) :
    SectionGrid B P := by
  refine ⟨hdiag, fun i => ?_⟩
  exact outside_section_span hV B.m_pos hmV _ (hsub i)

/-- The discrete source is the one-cell specialization of the same grid. -/
theorem SectionGrid.of_singletons {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hm : B.m = 1)
    (hdiag : ∀ i, (P.length i : ℕ) = B.m + B.a * B.k i)
    (hsub : ∀ i : Fin B.t, P.entry i.succ i.castSucc = X 1) : SectionGrid B P := by
  have hs : span ({((0 : ℤ), (0 : ℤ))} : Diagram) = B.m := by
    simp [hm, SkewGluing.span, SkewGluing.contents]
  exact SectionGrid.of_component B P (isConnectedSkew_singleton (0, 0)) hs hdiag
    (by simpa only [cellSchur_singleton] using hsub)

/-- The board's shift is `a (K-1)` for the supplied total increment `K`. -/
theorem shift_eq_of_total (B : BandLattice) {K : ℕ}
    (hK : ∑ i ∈ range (B.t + 1), B.k i = K) : B.shift = B.a * (K - 1) := by
  rw [BandLattice.shift, BandLattice.source, hK, Nat.mul_sub, Nat.mul_one]

/-- Actual ribbon interior components certify the height-two condition on this board. -/
theorem heightTwo_of_board_components {D : Diagram} {d : ℕ} (P : ProbeOutsideBoard D d)
    (hR : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D), Plan.IsRibbon Z) :
    OutsideDeterminant.HeightTwo P.profile :=
  ProbeOutsideGeometry.heightTwo_of_ribbon_components P.profile P.translation P.diagram_eq hR

theorem SectionGrid.positions {D : Diagram} {B : BandLattice}
    {P : ProbeOutsideBoard D (B.t + 1)} (hG : SectionGrid B P)
    (hH : OutsideDeterminant.HeightTwo P.profile) :
    (∀ i : Fin (B.t + 1), outsideSource P i = (B.source i : ℤ)) ∧
      ∀ j : Fin (B.t + 1), outsideSink P j = (B.sink j : ℤ) := by
  have hdiag (j : Fin (B.t + 1)) : outsideSink P j - outsideSource P j =
      (B.m : ℤ) + (B.a : ℤ) * (B.k j : ℤ) := by
    unfold outsideSink outsideSource
    rw [← P.length_eq j]
    exact_mod_cast hG.diagonal j
  have hs (i : ℕ) : ∀ hi : i < B.t + 1, outsideSource P ⟨i, hi⟩ = (B.source i : ℤ) := by
    induction i with
    | zero => intro hi; exact (source_zero B P hH).trans (by simp)
    | succ i ih =>
      intro hi
      let j : Fin B.t := ⟨i, by omega⟩
      have h := hG.band j
      have hd := hdiag j.castSucc
      have hp := ih (show i < B.t + 1 by omega)
      have hstep : (B.source (i + 1) : ℤ) = (B.source i : ℤ) + (B.a : ℤ) * B.k i := by
        exact_mod_cast B.source_succ i
      change outsideSink P j.castSucc - outsideSource P ⟨i + 1, hi⟩ = _ at h
      change outsideSource P j.castSucc = _ at hp
      change outsideSink P j.castSucc - outsideSource P j.castSucc =
        (B.m : ℤ) + (B.a : ℤ) * B.k i at hd
      rw [hstep]
      linarith
  refine ⟨fun i => hs i i.isLt, ?_⟩
  intro j
  have h := hdiag j
  have hsu := hs j j.isLt
  have hstep : (B.sink j : ℤ) = (B.m : ℤ) + (B.source j : ℤ) + (B.a : ℤ) * B.k j := by
    rw [BandLattice.sink, B.source_succ]
    push_cast
    ring
  linarith

theorem stripCuts_cast {D : Diagram} {d : ℕ} (P : ProbeOutsideBoard D d) :
    (stripCuts P).image (fun j : ℕ => (j : ℤ)) =
      OutsideDeterminant.xiSet P.profile ∩ OutsideDeterminant.zetaSet P.profile := by
  let T := OutsideDeterminant.xiSet P.profile ∩ OutsideDeterminant.zetaSet P.profile
  change (T.image Int.toNat).image (fun j : ℕ => (j : ℤ)) = T
  rw [image_image]
  ext z
  simp only [mem_image, Function.comp_apply]
  have hnonneg : ∀ x ∈ T, 0 ≤ x := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    exact P.profile.zeta_nonneg _
  constructor
  · rintro ⟨x, hx, he⟩
    rw [Int.toNat_of_nonneg (hnonneg x hx)] at he
    exact he ▸ hx
  · intro hz
    exact ⟨z, hz, Int.toNat_of_nonneg (hnonneg z hz)⟩

theorem stripCuts_valid {D : Diagram} {B : BandLattice}
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) : stripCuts P ⊆ Ioo 0 B.span := by
  have he : P.profile.xi 0 = (B.span : ℤ) :=
    (sink_last B P hH).symm.trans ((hG.positions hH).2 (Fin.last B.t))
  intro x hx
  have hx' : (x : ℤ) ∈ OutsideDeterminant.xiSet P.profile ∩ OutsideDeterminant.zetaSet P.profile :=
    stripCuts_cast P ▸ mem_image_of_mem (fun j : ℕ => (j : ℤ)) hx
  obtain ⟨i, -, hi⟩ := mem_image.mp (mem_inter.mp hx').1
  have hpos := P.profile.xi_pos i
  have hle := P.profile.xi_strictAnti.antitone (Fin.zero_le i)
  have hne : (x : ℤ) ≠ P.profile.xi 0 := by
    intro h
    have hc := (OutsideDeterminant.mem_sinks hH (P.profile.xi 0)).mpr (Or.inl rfl)
    exact (mem_sdiff.mp hc).2 (h ▸ (mem_inter.mp hx').2)
  exact mem_Ioo.mpr ⟨by omega, by omega⟩

/-- On the actual board the corrected ray is derived from the section grid and component
entries; no corrected-ray identity is an input. -/
theorem corrected_pencil_of_actual_board {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) (g : Lambda)
    (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = g)
    (Q θ : ℚ)
    (hFirst : B.FirstComplement (stripCuts P) Q θ)
    (hLast : B.LastComplement (stripCuts P) Q θ) :
    (-1 : MvPolynomial ℕ ℚ) ^ P.rows *
      windowRename (mixedOp Q θ B.shift (cellSchur D)) =
    (windowRename g) ^ B.t * B.correctedWindow (stripCuts P) Q θ := by
  obtain ⟨hu, hw⟩ := hG.positions hH
  have huSet : (univ.image fun i : Fin (B.t + 1) => (B.source i : ℤ)) =
      OutsideDeterminant.zetaSet P.profile \ OutsideDeterminant.xiSet P.profile := by
    simp_rw [← hu]
    apply image_orderEmbOfFin_univ
  have hwSet : (univ.image fun i : Fin (B.t + 1) => (B.sink i : ℤ)) =
      OutsideDeterminant.xiSet P.profile \ OutsideDeterminant.zetaSet P.profile := by
    simp_rw [← hw]
    apply image_orderEmbOfFin_univ
  have hsub : ∀ q < B.t, B.entry ((stripCuts P).image (fun j : ℕ => (j : ℤ))) (q + 1) q = g := by
    intro q hq
    let i : Fin B.t := ⟨q, hq⟩
    have h := hg i
    change OutsideDeterminant.stripSchur CornerGluing.hh _ (outsideSource P i.succ)
      (outsideSink P i.castSucc) = g at h
    rw [hu, hw] at h
    simpa only [stripCuts_cast P, BandLattice.entry, i, Fin.val_succ, Fin.val_castSucc] using h
  have hL := B.m_pos.trans B.component_lt_shift
  have h := B.pencil_schur_eq_correctedWindow P.profile hH
    (fun x => huSet ▸ OutsideDeterminant.mem_sources hH x)
    (fun x => hwSet ▸ OutsideDeterminant.mem_sinks hH x)
    (stripCuts_valid P hH hG) (stripCuts_cast P) g hsub Q θ
    hFirst hLast
  have hSchur : cellSchur D = P.profile.schur := by
    calc
      _ = cellSchur (translate P.translation P.profile.cells) := congrArg cellSchur P.diagram_eq
      _ = _ := by
        rw [SkewGluing.cellSchur_translate, SkewRibbonPeriod.skewCellSchur_eq_corner
          P.profile.isSkew_cells, CornerGluing.cellSchur_cells]
  simpa only [hSchur, pencil_eq_mixedOp Q θ hL] using h

/-- The corrected-ray identity in the ordinary gauge. -/
theorem correctedRay_of_actual_board {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) (g : Lambda)
    (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = g)
    (η : MarkedInner)
    (hFirst : B.FirstComplement (stripCuts P) (probeQ η) (ordinaryProbePhase η : ℚ))
    (hLast : B.LastComplement (stripCuts P) (probeQ η) (ordinaryProbePhase η : ℚ)) :
    (-1 : MvPolynomial ℕ ℚ) ^ P.rows *
      windowRename (ordinaryProbeSectionOp η B.shift (cellSchur D)) =
    (windowRename g) ^ B.t * B.correctedWindow (stripCuts P) (probeQ η)
      (ordinaryProbePhase η : ℚ) :=
  corrected_pencil_of_actual_board B P hH hG g hg _ _ hFirst hLast


private abbrev realMap : ℚ →+* ℝ := Rat.castHom ℝ

private lemma map_hh {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K) (j : ℤ) :
    MvPolynomial.map f (SkewPeriodComparison.hh j) = SkewPeriodComparison.hh j := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · simp [SkewPeriodComparison.hh, h]
  · simp
  · simp [SkewPeriodComparison.hh, h.not_gt, h.ne']

private lemma map_ribbon {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (N : ℕ) (S : Finset ℕ) : MvPolynomial.map f (ribbonPoly N S) = ribbonPoly N S := by
  simp [ribbonPoly, chainProd, map_sum, map_prod, map_hh]

/-- Scalar extension commutes with the full window sum, including its endpoint flags. -/
theorem map_window (Q θ : ℚ) (N : ℕ) (A Cw : Finset ℕ) (U V : Bool) :
    MvPolynomial.map realMap (windowSum Q θ N A Cw U V) =
      windowSum (realMap Q) (realMap θ) N A Cw U V := by
  simp only [windowSum, map_sum]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  split_ifs <;> simp [map_hh, map_ribbon]

private lemma map_smul_poly {q : ℚ} {T : MvPolynomial ℕ ℚ} :
    MvPolynomial.map realMap (q • T) = realMap q • MvPolynomial.map realMap T := by
  simp [MvPolynomial.smul_eq_C_mul]

private lemma chain_top {N : ℕ} (hN : 0 < N) {B : Finset ℕ} (hB : B ⊆ Ioo 0 N) :
    (chainProd (R := ℚ) (insert 0 (insert N B))).coeff (Finsupp.single N 1) =
      if B = ∅ then 1 else 0 := by
  classical
  by_cases he : B = ∅
  · subst B
    have hX : SkewPeriodComparison.hh (R := ℚ) (N : ℤ) = X N := by
      have hp : (0 : ℤ) < N := by exact_mod_cast hN
      simp [SkewPeriodComparison.hh, hp.not_gt, hN.ne']
    simp [chainProd_pair (R := ℚ) (Nat.zero_le N), hX, coeff_X]
  simp only [he, ite_false]
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image B id (nonempty_iff_ne_empty.mpr he)
  have hbi := mem_Ioo.mp (hB hb)
  let K := insert 0 B
  have hp : (b, N) ∈ consecPairs (insert 0 (insert N B)) := by
    have hK : ∀ x ∈ K, x ≤ b := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact Nat.zero_le _
      · exact hmax _ hx
    rw [insert_comm, consecPairs_insert_top (show b ∈ K from mem_insert_of_mem hb) hK hbi.2]
    exact mem_insert_self _ _
  have hX : SkewPeriodComparison.hh (R := ℚ) ((N : ℤ) - b) = X (N - b) := by
    have hp' : (0 : ℤ) < (N : ℤ) - b := by omega
    rw [SkewPeriodComparison.hh, ite_eq_right hp'.not_gt, ite_eq_right hp'.ne']
    congr 1
    omega
  let K' := consecPairs (insert 0 (insert N B))
  change (∏ p ∈ K', SkewPeriodComparison.hh (R := ℚ) ((p.2 : ℤ) - p.1)).coeff _ = 0
  rw [← mul_prod_erase K' _ hp, hX, coeff_X_mul']
  have hneq : N ≠ N - b := by omega
  simp [Finsupp.single_eq_of_ne hneq, hneq, Ne.symm hneq]

private lemma ribbon_top {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : S ⊆ Ioo 0 N) :
    (ribbonPoly (R := ℚ) N S).coeff (Finsupp.single N 1) = 1 := by
  rw [ribbonPoly, coeff_sum, sum_eq_single_of_mem ∅ (by simp)]
  · simpa using chain_top hN (empty_subset (Ioo 0 N))
  · intro B hB hne
    have hzero := chain_top hN ((mem_powerset.mp hB).trans hS)
    rw [if_neg hne] at hzero
    rw [show ((-1 : MvPolynomial ℕ ℚ) ^ #B) = C ((-1 : ℚ) ^ #B) by simp,
      coeff_C_mul, hzero, mul_zero]

/-- The linear top coefficient of the uncorrected window sum. -/
theorem window_top (Q θ : ℚ) {N : ℕ} (hN : 0 < N) {A Cw : Finset ℕ}
    (hA : A ⊆ Ioo 0 N) (hC : Cw ⊆ Ioo 0 N) (U V : Bool) :
    (windowSum Q θ N A Cw U V).coeff (Finsupp.single N 1) =
      (N : ℚ) * Q + (1 - (U.toNat : ℚ) - V.toNat) * θ := by
  rw [windowSum_eq_sum_retained Q θ hN hA hC, coeff_sum, sum_eq_single_of_mem ∅ (by simp)]
  · have he := retainedCoeff_eq Q θ hN hA hC (B := ∅) (empty_subset _) U V
      (σ := N) (τ := 0) (Or.inl rfl) (by simp) (Or.inl rfl) (by simp)
    have hchain := chain_top hN (empty_subset (Ioo 0 N))
    simp only [card_empty, pow_zero, one_mul, coeff_C_mul, ite_true, hchain, mul_one]
    cases U <;> cases V <;> simp [he, hN]
  · intro B hB hne
    have hzero := chain_top hN ((mem_powerset.mp hB).trans (union_subset hA hC))
    rw [if_neg hne] at hzero
    rw [show ((-1 : MvPolynomial ℕ ℚ) ^ #B) = C ((-1 : ℚ) ^ #B) by simp,
      ← C_mul, coeff_C_mul, hzero, mul_zero]

private lemma integral_witness {T : Lambda} (hT : IntegralPolynomial T) :
    ∃ P : MvPolynomial ℕ+ ℤ, MvPolynomial.map (Int.castRingHom ℚ) P = T := by
  classical
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨d, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp (Finset.mem_coe.mp hc)
  obtain ⟨z, hz⟩ := hT d
  exact ⟨z, hz.symm⟩

private lemma topIntegral_of_signed_ray {D : ℚ} {F : MvPolynomial ℕ ℚ}
    {T : Lambda} (hT : IntegralPolynomial T)
    (h : F = C D * windowRename T) :
    WindowTopIntegral (realMap D) (MvPolynomial.map realMap F) := by
  obtain ⟨P, hP⟩ := integral_witness hT
  refine ⟨rename (fun i : ℕ+ => (i : ℕ)) P, ?_⟩
  rw [h, map_mul, map_C, ← hP, windowRename, ← MvPolynomial.map_rename, MvPolynomial.map_map]
  rw [show realMap.comp (Int.castRingHom ℚ) = Int.castRingHom ℝ from Subsingleton.elim _ _]

private lemma realization_of_cuts {N : ℕ} (hN : 0 < N) {S : Finset ℕ}
    (hS : S ⊆ Ioo 0 N) :
    ∃ J : Diagram, Plan.IsRibbon J ∧ J.card = N ∧
      windowRename (cellSchur J) = (-1 : MvPolynomial ℕ ℚ) ^ S.card * ribbonPoly N S := by
  let K := S.image (fun j : ℕ => (j : ℤ))
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨r, P, hg, hxi, _, hschur⟩ := OutsideDeterminant.stripSchur_eq_cellSchur K hN'
  have hspan : span P.cells = N := by
    rw [show span P.cells = CornerGluing.span P.cells from rfl, P.span_cells_eq_topVar]
    apply Nat.cast_injective (R := ℤ)
    simpa only [sub_zero, P.topVar_coe] using hxi
  have hcard : P.cells.card = N := by
    have hs : CornerGluing.span P.cells = N := hspan
    rw [CornerGluing.card_eq_span_add_interior P.isSkew_cells, P.interior_card_eq_sum_g, hs]
    simp [hg]
  refine ⟨P.cells, ⟨P.isConnectedSkew_cells, hcard.trans hspan.symm⟩, hcard, ?_⟩
  rw [SkewRibbonPeriod.skewCellSchur_eq_corner P.isSkew_cells, hschur]
  have h := ribbonPoly_eq_normalized_strip hN hS
  have hs : (-1 : MvPolynomial ℕ ℚ) ^ S.card * (-1 : MvPolynomial ℕ ℚ) ^ S.card = 1 := by
    rw [← mul_pow]
    norm_num
  rw [h, ← mul_assoc, hs, one_mul]

/-- The literal boundary data required by the four rows of finite-window recognition. -/
structure EndWords (B : BandLattice) (S : Finset ℕ) : Prop where
  first : B.k 0 = 1 →
    B.a + B.m ∉ S ∧ B.a ∉ firstCuts S (B.a + B.m) ∧
      firstCuts S (B.a + B.m) ∩ Ioo B.a (B.a + B.m) =
        lastCuts S B.shift (B.a + B.m) ∩ Ioo B.a (B.a + B.m)
  last : B.k B.t = 1 →
    B.shift ∉ S ∧ B.m ∉ lastCuts S B.shift (B.a + B.m) ∧
      firstCuts S (B.a + B.m) ∩ Ioo 0 B.m = lastCuts S B.shift (B.a + B.m) ∩ Ioo 0 B.m

private lemma first_valid (S : Finset ℕ) (N : ℕ) : firstCuts S N ⊆ Ioo 0 N :=
  inter_subset_right

private lemma last_valid (S : Finset ℕ) (L N : ℕ) : lastCuts S L N ⊆ Ioo 0 N := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  obtain ⟨h₁, h₂⟩ := mem_Ioo.mp (mem_inter.mp hx).2
  exact mem_Ioo.mpr ⟨by omega, by omega⟩

/-- Recognition takes the *computed top coefficient*, not an independently assumed scalar. -/
theorem correctedWindow_recognized (B : BandLattice) (S : Finset ℕ) {Q θ : ℚ}
    (hθ : 0 < θ) (hθQ : θ < Q) (hEnds : EndWords B S)
    (hI : WindowTopIntegral
      (realMap ((B.correctedWindow S Q θ).coeff (Finsupp.single (B.a + B.m) 1)))
      (MvPolynomial.map realMap (B.correctedWindow S Q θ))) :
    ∃ R ⊆ Ioo 0 (B.a + B.m), B.correctedWindow S Q θ =
      ((B.correctedWindow S Q θ).coeff (Finsupp.single (B.a + B.m) 1)) •
        ribbonPoly (B.a + B.m) R := by
  let N := B.a + B.m
  let A := firstCuts S N
  let Cw := lastCuts S B.shift N
  let U := decide (N ∈ S)
  let V := decide (B.shift ∈ S)
  let e := decide (B.a ∈ Cw)
  let u := decide (B.m ∈ A)
  let W := windowSum Q θ N A Cw U V
  let i := Finsupp.single N (1 : ℕ)
  have hm := B.m_pos
  have hma := B.spacing
  have ha : 0 < B.a := hm.trans hma
  have hN : 0 < N := by omega
  have hA : A ⊆ Ioo 0 N := first_valid S N
  have hC : Cw ⊆ Ioo 0 N := last_valid S B.shift N
  have hTop : W.coeff i = (N : ℚ) * Q + (1 - (U.toNat : ℚ) - V.toNat) * θ :=
    window_top Q θ hN hA hC U V
  have hTA : (ribbonPoly (R := ℚ) N A).coeff i = 1 := ribbon_top hN hA
  have hTC : (ribbonPoly (R := ℚ) N Cw).coeff i = 1 := ribbon_top hN hC
  have he : B.a ∈ Cw ↔ e = true := by simp [e]
  have hu : B.m ∈ A ↔ u = true := by simp [u]
  have hθ' : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
  have hθQ' : (θ : ℝ) < (Q : ℝ) := by exact_mod_cast hθQ
  have hform : B.correctedWindow S Q θ = W -
      (if B.k 0 = 1 then ((B.m : ℚ) * Q + (1 - (e.toNat : ℚ)) * θ) • ribbonPoly N A else 0) -
      (if B.k B.t = 1 then ((B.m : ℚ) * Q + (1 - (u.toNat : ℚ)) * θ) • ribbonPoly N Cw else 0) :=
    rfl
  change ∃ R ⊆ Ioo 0 N, B.correctedWindow S Q θ =
    ((B.correctedWindow S Q θ).coeff i) • ribbonPoly N R
  change WindowTopIntegral (realMap ((B.correctedWindow S Q θ).coeff i))
    (MvPolynomial.map realMap (B.correctedWindow S Q θ)) at hI
  rw [hform] at hI ⊢
  by_cases hf : B.k 0 = 1 <;> by_cases hl : B.k B.t = 1
  · obtain ⟨hExit, hAa, hLast⟩ := hEnds.first hf
    obtain ⟨hEntrance, hCm, hFirst⟩ := hEnds.last hl
    have hU : U = false := by simp [U, N, hExit]
    have hV : V = false := by simp [V, hEntrance]
    let d := ((B.a : ℚ) - B.m) * Q + ((u.toNat : ℚ) + e.toNat - 1) * θ
    have hCoeff : (W - ((B.m : ℚ) * Q + (1 - (e.toNat : ℚ)) * θ) • ribbonPoly N A -
        ((B.m : ℚ) * Q + (1 - (u.toNat : ℚ)) * θ) • ribbonPoly N Cw).coeff i = d := by
      simp only [coeff_sub, coeff_smul, smul_eq_mul, hTop, hTA, hTC, mul_one,
        hU, hV, Bool.toNat_false, Nat.cast_zero, sub_zero, one_mul]
      simp only [N, d, Nat.cast_add]
      ring
    simp only [hf, hl, ite_true, hCoeff] at hI ⊢
    have hreal := hI
    simp only [W, hU, hV, map_sub, map_smul_poly, map_ribbon, map_window] at hreal
    have hreal' : WindowTopIntegral
        (((B.a : ℝ) - B.m) * (Q : ℝ) + ((u.toNat : ℝ) + e.toNat - 1) * (θ : ℝ))
        (windowSum (Q : ℝ) (θ : ℝ) N A Cw false false -
          ((B.m : ℝ) * (Q : ℝ) + (1 - (e.toNat : ℝ)) * (θ : ℝ)) • ribbonPoly N A -
          ((B.m : ℝ) * (Q : ℝ) + (1 - (u.toNat : ℝ)) * (θ : ℝ)) • ribbonPoly N Cw) := by
      simpa only [d, map_add, map_sub, map_mul, map_one, map_natCast, Rat.coe_castHom] using hreal
    have hEq := windowSum_two_end_cut_eq_of_topIntegral hθ' hθQ' hm hma hA hC
      hAa hCm hFirst hLast hu he hreal'
    refine ⟨A ∪ Cw, union_subset hA hC, ?_⟩
    simpa only [W, hU, hV, d] using windowSum_two_end Q θ hm hma hA hC hAa hCm hEq hu he
  · obtain ⟨hExit, hAa, hLast⟩ := hEnds.first hf
    have hU : U = false := by simp [U, N, hExit]
    let d := (B.a : ℚ) * Q + ((e.toNat : ℚ) - V.toNat) * θ
    have hCoeff : (W - ((B.m : ℚ) * Q + (1 - (e.toNat : ℚ)) * θ) •
        ribbonPoly N A).coeff i = d := by
      simp only [coeff_sub, coeff_smul, smul_eq_mul, hTop, hTA, mul_one,
        hU, Bool.toNat_false, Nat.cast_zero, sub_zero, N, d, Nat.cast_add]
      ring
    simp only [hf, hl, ite_true, ite_false, sub_zero, hCoeff] at hI ⊢
    have hreal := hI
    simp only [W, hU, map_sub, map_smul_poly, map_ribbon, map_window] at hreal
    have hreal' : WindowTopIntegral
        ((B.a : ℝ) * (Q : ℝ) + ((e.toNat : ℝ) - V.toNat) * (θ : ℝ))
        (windowSum (Q : ℝ) (θ : ℝ) N A Cw false V -
          ((B.m : ℝ) * (Q : ℝ) + (1 - (e.toNat : ℝ)) * (θ : ℝ)) • ribbonPoly N A) := by
      simpa only [d, map_add, map_sub, map_mul, map_one, map_natCast, Rat.coe_castHom] using hreal
    have hEq := windowSum_one_end_cut_eq_of_topIntegral hθ' hθQ' hm hma hA hC hAa hLast he hreal'
    refine ⟨Cw, hC, ?_⟩
    simpa only [W, hU, d] using windowSum_one_end Q θ ha hm hC hEq V he
  · obtain ⟨hEntrance, hCm, hFirst⟩ := hEnds.last hl
    have hV : V = false := by simp [V, hEntrance]
    let d := (B.a : ℚ) * Q + ((u.toNat : ℚ) - U.toNat) * θ
    have hCoeff : (W - ((B.m : ℚ) * Q + (1 - (u.toNat : ℚ)) * θ) •
        ribbonPoly N Cw).coeff i = d := by
      simp only [coeff_sub, coeff_smul, smul_eq_mul, hTop, hTC, mul_one,
        hV, Bool.toNat_false, Nat.cast_zero, sub_zero, N, d, Nat.cast_add]
      ring
    simp only [hf, hl, ite_true, ite_false, sub_zero, hCoeff] at hI ⊢
    have hreal := hI
    simp only [W, hV, map_sub, map_smul_poly, map_ribbon, map_window] at hreal
    have hreal' : WindowTopIntegral
        ((B.a : ℝ) * (Q : ℝ) + ((u.toNat : ℝ) - U.toNat) * (θ : ℝ))
        (windowSum (Q : ℝ) (θ : ℝ) N A Cw U false -
          ((B.m : ℝ) * (Q : ℝ) + (1 - (u.toNat : ℝ)) * (θ : ℝ)) • ribbonPoly N Cw) := by
      simpa only [d, map_add, map_sub, map_mul, map_one, map_natCast, Rat.coe_castHom] using hreal
    have hEq := (windowSum_last_end_recognition hθ' hθQ' hm hma hA hC hCm hFirst hu hreal').1
    refine ⟨A, hA, ?_⟩
    simpa only [W, hV, d] using windowSum_last_end Q θ ha hm hA hEq U hu
  · simp only [hf, hl, ite_false, sub_zero, hTop] at hI ⊢
    have hreal := hI
    simp only [W, map_window] at hreal
    have hreal' : WindowTopIntegral
        ((N : ℝ) * (Q : ℝ) + (1 - (U.toNat : ℝ) - V.toNat) * (θ : ℝ))
        (windowSum (Q : ℝ) (θ : ℝ) N A Cw U V) := by
      simpa only [map_add, map_sub, map_mul, map_one, map_natCast, Rat.coe_castHom] using hreal
    have hEq := windowSum_cut_eq_of_topIntegral hθ' hθQ' (by omega) hA hC hreal'
    refine ⟨A, hA, ?_⟩
    simpa only [W, ← hEq] using windowSum_self Q θ hN hA U V

private lemma mem_shiftedCuts {S : Finset ℕ} {c r z : ℕ} :
    z ∈ sectionCuts S c r ↔ c + z ∈ S ∧ 0 < z ∧ c + z < r := by
  simp only [sectionCuts, mem_image, mem_inter, mem_Ioo]
  constructor
  · rintro ⟨y, ⟨hy, hyc, hyr⟩, he⟩
    have hh : c + z = y := by omega
    exact ⟨by simpa only [hh] using hy, by omega, by omega⟩
  · rintro ⟨hy, hz, hr⟩
    exact ⟨c + z, ⟨hy, by omega, hr⟩, by omega⟩

private lemma span_eq_shift_add (B : BandLattice) :
    B.span = B.shift + (B.a + B.m) := by
  have h := B.component_lt_shift
  unfold BandLattice.span BandLattice.shift BandLattice.sink at *
  omega

/-- Literal matching of the overlapping words also supplies the complementary pencils
in this section grid. -/
theorem EndWords.complements {B : BandLattice} {S : Finset ℕ} (h : EndWords B S)
    (Q θ : ℚ) : B.FirstComplement S Q θ ∧ B.LastComplement S Q θ := by
  let N := B.a + B.m
  let A := firstCuts S N
  let Cw := lastCuts S B.shift N
  have hM : B.span = B.shift + N := span_eq_shift_add B
  have ha : 0 < B.a := B.m_pos.trans B.spacing
  have hL := B.m_pos.trans B.component_lt_shift
  constructor
  · intro hf
    obtain ⟨hExit, _, hword⟩ := h.first hf
    have hword' : lastCuts (sectionCuts S B.a B.span) B.shift B.m =
        sectionCuts S B.a N := by
      ext z
      have he : B.a + z ∈ A ∩ Ioo B.a N ↔ B.a + z ∈ Cw ∩ Ioo B.a N := by
        change B.a + z ∈ firstCuts S N ∩ Ioo B.a N ↔
          B.a + z ∈ lastCuts S B.shift N ∩ Ioo B.a N
        rw [hword]
      change z ∈ sectionCuts (sectionCuts S B.a B.span) B.shift (B.shift + B.m) ↔
        z ∈ sectionCuts S B.a N
      change B.a + z ∈ A ∩ Ioo B.a N ↔ B.a + z ∈ Cw ∩ Ioo B.a N at he
      have hCe : Cw = sectionCuts S B.shift (B.shift + N) := rfl
      simp only [A, hCe, firstCuts, mem_inter, mem_Ioo, mem_shiftedCuts] at he
      simp only [mem_shiftedCuts]
      grind
    exact B.firstComplement_of_literal S Q θ hExit hword' hf
  · intro hl
    obtain ⟨hEntrance, _, hword⟩ := h.last hl
    have hword' : firstCuts (sectionCuts S 0 (B.shift + B.m)) B.m =
        sectionCuts S B.shift (B.shift + B.m) := by
      ext z
      have he : z ∈ A ∩ Ioo 0 B.m ↔ z ∈ Cw ∩ Ioo 0 B.m := by
        change z ∈ firstCuts S N ∩ Ioo 0 B.m ↔ z ∈ lastCuts S B.shift N ∩ Ioo 0 B.m
        rw [hword]
      have hCe : Cw = sectionCuts S B.shift (B.shift + N) := rfl
      simp only [A, hCe, firstCuts, mem_inter, mem_Ioo, mem_shiftedCuts] at he ⊢
      grind
    exact B.lastComplement_of_literal S Q θ hEntrance hword' hl

/-- A normalized integral quotient of an actual probe pencil is a nonzero scalar
multiple of the Schur function of a ribbon of the window size. -/
theorem probe_realize_of_actual_pencil {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) {g : Lambda} (hg0 : g ≠ 0)
    (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = g)
    (Q θ : ℚ) (hθ : 0 < θ) (hθQ : θ < Q)
    (hEnds : EndWords B (stripCuts P))
    (hFirst : B.FirstComplement (stripCuts P) Q θ)
    (hLast : B.LastComplement (stripCuts P) Q θ)
    {T : Lambda} {j : ℕ+} (hj : (j : ℕ) = B.a + B.m)
    (hQuot : mixedOp Q θ B.shift (cellSchur D) = g ^ B.t * T)
    (hc0 : T.coeff (Finsupp.single j 1) ≠ 0)
    (hInt : IntegralPolynomial ((T.coeff (Finsupp.single j 1))⁻¹ • T)) :
    ∃ J : Diagram, Plan.IsRibbon J ∧ J.card = B.a + B.m ∧
      ∃ c : ℚ, c ≠ 0 ∧ T = c • cellSchur J := by
  let N := B.a + B.m
  let S := stripCuts P
  let F := B.correctedWindow S Q θ
  let A := windowRename T
  let d := T.coeff (Finsupp.single j 1)
  let d' := F.coeff (Finsupp.single N 1)
  let s : ℚ := (-1) ^ P.rows
  have hRename : Function.Injective windowRename := rename_injective _ PNat.coe_injective
  have hg' : windowRename g ≠ 0 := fun h => hg0 (hRename (h.trans (map_zero _).symm))
  have hs2 : s * s = 1 := by
    unfold s
    rw [← mul_pow]
    norm_num
  have hF : F = C s * A := by
    have he := corrected_pencil_of_actual_board B P hH hG g hg Q θ hFirst hLast
    rw [hQuot, map_mul, map_pow] at he
    apply (mul_right_inj' (pow_ne_zero B.t hg')).mp
    simpa only [A, F, s, map_pow, map_neg, map_one, mul_left_comm] using he.symm
  have hAtop : A.coeff (Finsupp.single N 1) = d := by
    dsimp only [A, d, N]
    rw [windowRename, ← hj, ← Finsupp.mapDomain_single (f := fun i : ℕ+ => (i : ℕ)),
      coeff_rename_mapDomain _ PNat.coe_injective]
  have htop : d' = s * d := by
    dsimp only [d']
    rw [hF, coeff_C_mul, hAtop]
  have hF' : F = C d' * windowRename (d⁻¹ • T) := by
    rw [hF, htop, map_smul, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← C_mul]
    have h : d * d⁻¹ = 1 := mul_inv_cancel₀ hc0
    rw [mul_assoc, h, mul_one]
  have hI := topIntegral_of_signed_ray hInt hF'
  obtain ⟨R, hR, hFR⟩ := correctedWindow_recognized B S hθ hθQ hEnds hI
  change F = d' • ribbonPoly N R at hFR
  obtain ⟨J, hJ, hcard, hJR⟩ := realization_of_cuts (N := N)
    (by have := B.m_pos; omega) hR
  let e : ℚ := (-1) ^ R.card
  have he2 : e * e = 1 := by
    unfold e
    rw [← mul_pow]
    norm_num
  have he' : windowRename (cellSchur J) = C e * ribbonPoly N R := by
    simpa [e] using hJR
  have hAT : A = C d * ribbonPoly N R := by
    have h := congrArg (C s * ·) (hF.symm.trans hFR)
    simp only [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← C_mul, hs2,
      map_one, one_mul, htop, ← mul_assoc] at h
    exact h
  refine ⟨J, hJ, hcard, d * e, mul_ne_zero hc0 (fun h => by simp [h] at he2), ?_⟩
  apply hRename
  rw [map_smul, MvPolynomial.smul_eq_C_mul, he', ← mul_assoc, ← C_mul, mul_assoc, he2, mul_one]
  exact hAT

/-- A normalized integral quotient of an actual ordinary probe pencil is a nonzero
scalar multiple of the Schur function of a ribbon. -/
theorem ordinaryProbe_realize_of_actual_board {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) {g : Lambda} (hg0 : g ≠ 0)
    (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = g)
    (η : MarkedInner) (hθ : 0 < (ordinaryProbePhase η : ℚ))
    (hθQ : (ordinaryProbePhase η : ℚ) < probeQ η)
    (hEnds : EndWords B (stripCuts P)) {T : Lambda} {j : ℕ+} (hj : (j : ℕ) = B.a + B.m)
    (hQuot : ordinaryProbeSectionOp η B.shift (cellSchur D) = g ^ B.t * T)
    (hc0 : T.coeff (Finsupp.single j 1) ≠ 0)
    (hInt : IntegralPolynomial ((T.coeff (Finsupp.single j 1))⁻¹ • T)) :
    ∃ J : Diagram, Plan.IsRibbon J ∧ J.card = B.a + B.m ∧
      ∃ c : ℚ, c ≠ 0 ∧ T = c • cellSchur J := by
  obtain ⟨hFirst, hLast⟩ := hEnds.complements (probeQ η) (ordinaryProbePhase η : ℚ)
  exact probe_realize_of_actual_pencil B P hH hG hg0 hg _ _ hθ hθQ hEnds
    hFirst hLast hj hQuot hc0 hInt

/-- The two literal overlaps are the only endpoint data not supplied by the actual grid.
The four absent cuts are sources or sinks of the outside board. -/
theorem endWords_of_matches {D : Diagram} {B : BandLattice}
    {P : ProbeOutsideBoard D (B.t + 1)} (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P)
    (hFirst : B.k 0 = 1 →
      firstCuts (stripCuts P) (B.a + B.m) ∩ Ioo B.a (B.a + B.m) =
        lastCuts (stripCuts P) B.shift (B.a + B.m) ∩ Ioo B.a (B.a + B.m))
    (hLast : B.k B.t = 1 →
      firstCuts (stripCuts P) (B.a + B.m) ∩ Ioo 0 B.m =
        lastCuts (stripCuts P) B.shift (B.a + B.m) ∩ Ioo 0 B.m) :
    EndWords B (stripCuts P) := by
  obtain ⟨hu, hw⟩ := hG.positions hH
  have hAbsSource (i : Fin (B.t + 1)) : B.source i ∉ stripCuts P := by
    intro h
    have hc : (B.source i : ℤ) ∈ OutsideDeterminant.xiSet P.profile ∩
        OutsideDeterminant.zetaSet P.profile :=
      stripCuts_cast P ▸ mem_image_of_mem (fun x : ℕ => (x : ℤ)) h
    have hy := orderEmbOfFin_mem _ P.source_count i
    change outsideSource P i ∈ _ at hy
    rw [hu] at hy
    exact (mem_sdiff.mp hy).2 (mem_inter.mp hc).1
  have hAbsSink (i : Fin (B.t + 1)) : B.sink i ∉ stripCuts P := by
    intro h
    have hc : (B.sink i : ℤ) ∈ OutsideDeterminant.xiSet P.profile ∩
        OutsideDeterminant.zetaSet P.profile :=
      stripCuts_cast P ▸ mem_image_of_mem (fun x : ℕ => (x : ℤ)) h
    have hy := orderEmbOfFin_mem _ P.sink_count i
    change outsideSink P i ∈ _ at hy
    rw [hw] at hy
    exact (mem_sdiff.mp hy).2 (mem_inter.mp hc).2
  have ht := B.t_pos
  have hL := B.component_lt_shift
  have hM := span_eq_shift_add B
  constructor
  · intro hk
    have h1 : B.source 1 = B.a := by
      simpa [hk] using B.source_succ 0
    have h0 : B.sink 0 = B.a + B.m := by simp [BandLattice.sink, h1, add_comm]
    have hx := hAbsSource (⟨1, by omega⟩ : Fin (B.t + 1))
    have hz := hAbsSink 0
    change B.source 1 ∉ stripCuts P at hx
    change B.sink 0 ∉ stripCuts P at hz
    rw [h1] at hx
    rw [h0] at hz
    exact ⟨hz, fun h => hx (mem_inter.mp h).1, hFirst hk⟩
  · intro hk
    have hstep := B.source_succ B.t
    rw [hk, Nat.mul_one] at hstep
    have hs : B.source B.t = B.shift := by
      unfold BandLattice.shift
      omega
    have hpred : B.sink (B.t - 1) = B.shift + B.m := by
      simp [BandLattice.sink, show B.t - 1 + 1 = B.t by omega, hs, add_comm]
    have hX := hAbsSource (Fin.last B.t)
    have hZ := hAbsSink (⟨B.t - 1, by omega⟩ : Fin (B.t + 1))
    change B.source B.t ∉ stripCuts P at hX
    change B.sink (B.t - 1) ∉ stripCuts P at hZ
    rw [hs] at hX
    rw [hpred] at hZ
    refine ⟨hX, fun h => hZ ?_, hLast hk⟩
    exact (mem_shiftedCuts.mp h).1

/-- Both endpoint overlap conditions are automatic for the source's one-cell components. -/
theorem sourceEndWords {D : Diagram} {B : BandLattice}
    {P : ProbeOutsideBoard D (B.t + 1)} (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) (hm : B.m = 1) : EndWords B (stripCuts P) := by
  apply endWords_of_matches hH hG
  · intro _
    have he : Ioo B.a (B.a + B.m) = ∅ := by
      ext x
      simp [hm]
    simp [he]
  · intro _
    have he : Ioo 0 B.m = ∅ := by
      ext x
      simp only [hm, mem_Ioo, notMem_empty, iff_false]
      omega
    simp [he]

/-- Simultaneous source/fine realization. Their section grids can have different orders.
The factorization and top-normalized integrality hypotheses are the outputs of the
short-quotient and saturation steps, not a separately supplied window identity. -/
theorem ordinaryProbe_realize_pair {D Y V : Diagram} {a b m t : ℕ} (ω η : MarkedInner)
    (Bω Bη : BandLattice) (Pω : ProbeOutsideBoard D (Bω.t + 1))
    (Pη : ProbeOutsideBoard Y (Bη.t + 1))
    (hω : OutsideDeterminant.HeightTwo Pω.profile) (hη : OutsideDeterminant.HeightTwo Pη.profile)
    (hGω : SectionGrid Bω Pω) (hGη : SectionGrid Bη Pη)
    (hmω : Bω.m = 1) (haω : Bω.a = b) (hmη : Bη.m = m) (haη : Bη.a = a)
    (htω : Bω.t = t) (htη : Bη.t = t) (hV : Plan.IsRibbon V)
    (hgω : ∀ i : Fin Bω.t, Pω.entry i.succ i.castSucc = X 1)
    (hgη : ∀ i : Fin Bη.t, Pη.entry i.succ i.castSucc = cellSchur V)
    (hθω : 0 < (ordinaryProbePhase ω : ℚ)) (hθωQ : (ordinaryProbePhase ω : ℚ) < probeQ ω)
    (hθη : 0 < (ordinaryProbePhase η : ℚ)) (hθηQ : (ordinaryProbePhase η : ℚ) < probeQ η)
    (hEndsη : EndWords Bη (stripCuts Pη))
    {R T : Lambda} {i j : ℕ+} (hi : (i : ℕ) = b + 1) (hj : (j : ℕ) = a + m)
    (hR : ordinaryProbeSectionOp ω Bω.shift (cellSchur D) = X 1 ^ t * R)
    (hT : ordinaryProbeSectionOp η Bη.shift (cellSchur Y) = cellSchur V ^ t * T)
    (hcR : R.coeff (Finsupp.single i 1) ≠ 0) (hcT : T.coeff (Finsupp.single j 1) ≠ 0)
    (hIntR : IntegralPolynomial ((R.coeff (Finsupp.single i 1))⁻¹ • R))
    (hIntT : IntegralPolynomial ((T.coeff (Finsupp.single j 1))⁻¹ • T)) :
    ∃ J K : Diagram, Plan.IsRibbon J ∧ Plan.IsRibbon K ∧ J.card = b + 1 ∧ K.card = a + m ∧
      ∃ cR cT : ℚ, cR ≠ 0 ∧ cT ≠ 0 ∧ R = cR • cellSchur J ∧ T = cT • cellSchur K := by
  obtain ⟨J, hJ, hJcard, cR, hcR', hJR⟩ :=
    ordinaryProbe_realize_of_actual_board Bω Pω hω hGω (X_ne_zero 1) hgω ω hθω hθωQ
      (sourceEndWords hω hGω hmω) (by simpa [hmω, haω] using hi)
      (by simpa [htω] using hR) hcR hIntR
  obtain ⟨K, hK, hKcard, cT, hcT', hKT⟩ :=
    ordinaryProbe_realize_of_actual_board Bη Pη hη hGη
      (irreducible_cellSchur_connected hV.1).ne_zero hgη η hθη hθηQ hEndsη
      (by simpa [hmη, haη] using hj) (by simpa [htη] using hT) hcT hIntT
  exact ⟨J, K, hJ, hK, by simpa [hmω, haω] using hJcard,
    by simpa [hmη, haη] using hKcard, cR, cT, hcR', hcT', hJR, hKT⟩

end
end SkewPeriodComparison.ProbeHighRayRealization
