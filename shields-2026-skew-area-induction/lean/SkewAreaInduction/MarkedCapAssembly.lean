/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.HalfBandRank

/-!
# Normalization of the complete marked right cap

The coarse board is in the same normalized alphabet as its whole. The positive
separation of each terminal row entry makes the entire row use the actual positive
capped calibrations. The common signed factor is independent of the probe length.
-/

namespace SkewAreaInduction

open SkewGluing SkewCoframeRigidity.Coframe
open scoped BigOperators

private theorem terminalDet_eq_full_coefficient_sum {K : Type*} [Field K] {r : ℕ}
    (a b : ℕ → K) (D : SkewCofactorIndependence.BetaDiagram (r + 1))
    (hT : (properMatrixOf a D).det ≠ 0) :
    ((fullMatrixOf a D).updateRow 0 (fun j => letterOf b (D.row 0 - D.col j))).det =
      cornerOf a D * (∑ k ∈ Finset.range (SkewCoframeRigidity.Coframe.span D),
        (coframeOf a D).coeff k * b (SkewCoframeRigidity.Coframe.span D - k)) := by
  let m := SkewCoframeRigidity.Coframe.span D
  let g := coframeVecOf a D
  let G := coframeOf a D
  have hs (j : Fin r) : colPos D j < m := colPos_lt_span D j
  have hraw (j : Fin r) : letterOf b (D.row 0 - D.col j.castSucc) = b (m - colPos D j) := by
    rw [← span_sub_colPos D j, ← Nat.cast_sub (hs j).le, letterOf_natCast]
  have hlast : letterOf b (D.row 0 - D.col (Fin.last r)) = b m := by
    change letterOf b D.largestLabel = b m
    rw [← span_cast D, letterOf_natCast]
  have hcoeff (k : ℕ) : G.coeff k = (if k = 0 then 1 else 0) + ∑ j, if colPos D j = k then g j else 0 :=
    uniPoly_coeff g (colPos D) k
  have hc (j : Fin r) : G.coeff (colPos D j) = g j :=
    uniPoly_coeff_apply g (colPos D) (colPos_injective D) (colPos_pos D) j
  have hz : G.coeff 0 = 1 := uniPoly_coeff_zero_of_pos g (colPos D) (colPos_pos D)
  rw [terminalRowDet_eq_coframe_sum a D hT, Fin.sum_univ_castSucc]
  congr 1
  change (∑ j : Fin r, letterOf b (D.row 0 - D.col j.castSucc) * G.coeff (colPos D j)) +
    letterOf b (D.row 0 - D.col (Fin.last r)) *
      G.coeff ((D.col (Fin.last r) - D.col (Fin.last r)).toNat) =
      ∑ k ∈ Finset.range m, G.coeff k * b (m - k)
  simp only [sub_self, Int.toNat_zero, hraw, hlast, hc, hz, mul_one]
  simp_rw [hcoeff, add_mul, Finset.sum_mul, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hm : 0 ∈ Finset.range m := Finset.mem_range.mpr (SkewCoframeRigidity.Coframe.span_pos D)
  have hsingle (j : Fin r) :
      (∑ k ∈ Finset.range m, if colPos D j = k then g j * b (m - k) else 0) =
        g j * b (m - colPos D j) := by
    rw [Finset.sum_eq_single (colPos D j)]
    · simp
    · intro k _ hne
      exact ite_eq_right (Ne.symm hne)
    · exact fun h => (h (Finset.mem_range.mpr (hs j))).elim
  have hzero : (∑ k ∈ Finset.range m, if k = 0 then b (m - k) else 0) = b m := by simp [hm]
  simp_rw [hsingle]
  rw [hzero, add_comm]
  exact congrArg (b m + ·) (Finset.sum_congr rfl fun j _ => mul_comm (b (m - colPos D j)) (g j))

private theorem marked_coarseProper_det_ne_zero {η : MarkedInner} (hη : η.IsLegal)
    {O : Diagram} (hO : IsConnectedSkew O) :
    (properMatrixOf (fun k => markedCapFieldMap hη (physicalCoframeLetters k))
      (profileBetaDiagram (cellProfile O).2)).det ≠ 0 := by
  let f := markedCapFieldMap hη
  let D := profileBetaDiagram (cellProfile O).2
  have h0 := cellPhysicalHead_ne_zero hO
  change (-1 : PhysicalCoframeField) ^ (cellProfile O).fst *
    (properMatrixOf physicalCoframeLetters D).det ≠ 0 at h0
  rw [properMatrixOf_map, ← RingHom.map_det]
  exact (map_ne_zero_iff f f.injective).mpr (mul_ne_zero_iff.mp h0).2

/-- A complete native determinant identity with a common length-independent multiplier
returns the normalized actual cap identity needed by the half-band proof. The hypothesis is
an equality of full determinants with one true terminal row replaced, not an assumption about
coframe coefficients. -/
theorem markedCapExpansionAt_of_terminal_det {η : MarkedInner} (hη : η.IsLegal)
    {O : Diagram} (hO : IsConnectedSkew O) (S : PhysicalCoframeField)
    (hcap : let P := (cellProfile O).2
      let Q := (cellProfile (η.compose O)).2
      let a := fun k => markedCapFieldMap hη (physicalCoframeLetters k)
      ∀ t : ℕ, 0 < t →
        algebraMap Lambda PhysicalCoframeField (cellSchur (rowProbeProfile Q t).cells) =
          S * ((fullMatrixOf a (profileBetaDiagram P)).updateRow 0 (fun j =>
            letterOf (fun k => markedRowHeadFactor η k * markedRowCap η k t false)
              (P.xi 0 - P.zeta j))).det) : MarkedCapExpansionAt η hη O false := by
  let P := (cellProfile O).2
  let Q := (cellProfile (η.compose O)).2
  let a := fun k => markedCapFieldMap hη (physicalCoframeLetters k)
  let A := profileBetaDiagram P
  let F := η.compose O
  let c := cornerOf a A
  let e := cellPhysicalHead F
  have he : e ≠ 0 := cellPhysicalHead_ne_zero (hη.isConnectedSkew_compose hO)
  have hF := hη.isConnectedSkew_compose hO
  have hprof : ∃ v, F = translate v Q.cells := hF.exists_translate_cells
  have hspan : span Q.cells = span F := by obtain ⟨v, hv⟩ := hprof; rw [hv, span_translate]
  have hcf : cellPhysicalCoframe Q.cells = cellPhysicalCoframe F := by
    obtain ⟨v, hv⟩ := hprof
    rw [hv, cellPhysicalCoframe_translate Q.isConnectedSkew_cells]
  have hP : span P.cells = span O := by
    obtain ⟨v, hv⟩ := hO.exists_translate_cells
    change O = translate v P.cells at hv
    exact ((congrArg SkewGluing.span hv).trans (span_translate v)).symm
  have hM : SkewCoframeRigidity.Coframe.span A = span O := by
    change (P.xi 0 - P.zeta (Fin.last _)).toNat = _
    rw [P.zeta_last, sub_zero, ← P.span_cells, hP, Int.toNat_natCast]
  have hg (i : ℕ) : (coframeOf a A).coeff i = markedCapFieldMap hη ((cellPhysicalCoframe O).coeff i) := by
    unfold a
    rw [SkewCoframeRigidity.UnitCase.coframeOf_map, Polynomial.coeff_map]
    rfl
  refine ⟨S * c / e, fun t ht => ?_⟩
  let b := fun k => markedRowHeadFactor η k * markedRowCap η k t false
  have hh := hcap t ht
  change algebraMap Lambda PhysicalCoframeField (cellSchur (rowProbeProfile Q t).cells) =
    S * ((fullMatrixOf a A).updateRow 0 (fun j => letterOf b (A.row 0 - A.col j))).det at hh
  rw [cellSchur_rowProbeProfile, hspan, hcf,
    terminalDet_eq_full_coefficient_sum a b A (marked_coarseProper_det_ne_zero hη hO), hM] at hh
  change e * _ = S * (c * _) at hh
  simp only [hg] at hh
  simp only [Bool.false_eq_true, ite_false]
  rw [← mul_div_right_comm]
  apply (eq_div_iff he).2
  rw [mul_comm _ e, hh, mul_assoc]

end SkewAreaInduction
