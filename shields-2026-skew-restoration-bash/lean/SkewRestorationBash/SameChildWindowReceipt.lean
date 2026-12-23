/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ResidueProbeMonic
import SkewRestorationBash.SameChildWholeStencil

/-!
# Actual original indices for the whole-child window

The physical offsets are the original beta endpoints, and the rank interval
is the actual complete original block. Its cut hypotheses come from the
literal profile of the auxiliary, not from a replacement window.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)
open SkewAreaInduction (profileBetaDiagram)

/-- The physical cut transfers to the original literal successor and
cast-successor flags, in either original matrix field. -/
theorem original_profile_flags_at_physical_cut {n N : ℕ} (P : CornerGluing.Profile n)
    {F : Diagram} (u : ℤ × ℤ) (hF : F = translate u P.cells) (L : ℕ)
    (hcut : HasPhysicalSquareCutBefore F L)
    (r s : Fin n ↪ Fin N)
    (hr : ∀ i, ((r i).val : ℤ) = P.xi i.succ)
    (hs : ∀ i, ((s i).val : ℤ) = P.zeta i.castSucc) :
    HasSquareCutBefore (fun i => (r i).val) (fun i => (s i).val) L := by
  let Q : SkewGluing.Profile n := ⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩
  let B := profileBetaDiagram Q
  have hF' : F = translate u Q.cells := hF
  have hQ : cellProfile F = ⟨n, Q⟩ := by rw [hF', cellProfile_translate_cells]
  have he := hcut
  unfold HasPhysicalSquareCutBefore at he
  rw [hQ] at he
  change HasSquareCutBefore (rowPos B) (colPos B) L at he
  intro i
  have hri := rowPos_cast B i
  have hsi := colPos_cast B i
  change (rowPos B i : ℤ) = P.xi i.succ - P.zeta (Fin.last n) at hri
  change (colPos B i : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last n) at hsi
  rw [P.zeta_last, sub_zero] at hri hsi
  have h₁ : (r i).val = rowPos B i := by exact_mod_cast (hr i).trans hri.symm
  have h₂ : (s i).val = colPos B i := by exact_mod_cast (hs i).trans hsi.symm
  change (r i).val < L ↔ (s i).val < L
  rw [h₁, h₂]
  exact he i

/-- The literal enumeration of all original indices of a complete component. -/
def originalChildIndex {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n) :
    Fin (interiorBlockLength P i + 1) ↪ Fin n :=
  ⟨interiorSliceIndex (interiorBlockFirst P i).val (interiorBlockLength P i)
      (interiorBlock_interval_bound P i), by
    intro j k he
    apply Fin.ext
    have h := congrArg Fin.val he
    change (interiorBlockFirst P i).val + j.val = (interiorBlockFirst P i).val + k.val at h
    omega⟩

private theorem original_child_index_range {n : ℕ} (P : CornerGluing.Profile n) (i j : Fin n) :
    j ∈ Set.range (originalChildIndex P i) ↔
      interiorBlockFirst P i ≤ j ∧ j ≤ interiorBlockLast P i := by
  have hends : (interiorBlockFirst P i).val ≤ (interiorBlockLast P i).val :=
    interiorBlockFirst_le_last P i
  constructor
  · rintro ⟨k, rfl⟩
    have hb := k.isLt
    change (interiorBlockFirst P i).val ≤ (interiorBlockFirst P i).val + k.val ∧
      (interiorBlockFirst P i).val + k.val ≤ (interiorBlockLast P i).val
    unfold interiorBlockLength at hb
    omega
  · rintro ⟨hl, hr⟩
    let k : Fin (interiorBlockLength P i + 1) := ⟨j.val - (interiorBlockFirst P i).val, by
      change (interiorBlockFirst P i).val ≤ j.val at hl
      change j.val ≤ (interiorBlockLast P i).val at hr
      unfold interiorBlockLength
      omega⟩
    refine ⟨k, Fin.ext ?_⟩
    change (interiorBlockFirst P i).val + (j.val - (interiorBlockFirst P i).val) = j.val
    omega

/-- The actual proper minor of the original profile has a two-sided residue
inverse when its signed top cofactor is regular. This is the complete
proper minor and is not an inverse of a padded raw matrix. -/
theorem original_proper_residue_inverse_exists
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {n N : ℕ} (P : CornerGluing.Profile n) (r s : Fin n ↪ Fin N)
    (hr : ∀ i, ((r i).val : ℤ) = P.xi i.succ)
    (hs : ∀ i, ((s i).val : ℤ) = P.zeta i.castSucc)
    (hreg : c.residueMap (MvPolynomial.pderiv P.topVar P.schur) ≠ 0) :
    let A := (residuePhysicalRawMatrix c N).submatrix r s
    ∃ B : Matrix (Fin n) (Fin n) (OtherField c.top), A * B = 1 ∧ B * A = 1 := by
  intro A
  have hA : A = c.residueMap.mapMatrix
      (CornerGluing.jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)) := by
    apply Matrix.ext
    intro i j
    change residuePhysicalRawMatrix c N (r i) (s j) =
      c.residueMap (CornerGluing.hh (P.xi i.succ - P.zeta j.castSucc))
    rw [residuePhysicalRawMatrix_apply, hr, hs]
  have hunit : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply hreg
    rw [P.pderiv_schur_top, map_mul, map_pow, map_neg, map_one]
    change (-1 : OtherField c.top) ^ n *
      c.residueMap (CornerGluing.jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det = 0
    rw [RingHom.map_det, ← hA, h, mul_zero]
  exact ⟨A⁻¹, Matrix.mul_nonsing_inv A hunit, Matrix.nonsing_inv_mul A hunit⟩

/-- The exact original block endpoints and two true cuts produce the
complete closed physical window and its original-index inclusion. -/
theorem residue_child_window_of_original_block
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {n N a d : ℕ} (P : CornerGluing.Profile n) (i : Fin n)
    (r s : Fin n ↪ Fin N) (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (hr : ∀ j, ((r j).val : ℤ) = P.xi j.succ)
    (hs : ∀ j, ((s j).val : ℤ) = P.zeta j.castSucc)
    (hAB : (residuePhysicalRawMatrix c N).submatrix r s * B = 1)
    (hBA : B * (residuePhysicalRawMatrix c N).submatrix r s = 1)
    (h0 : HasSquareCutBefore (fun j => (r j).val) (fun j => (s j).val) a)
    (h1 : HasSquareCutBefore (fun j => (r j).val) (fun j => (s j).val) (a + (d + 1)))
    (hfirst : (r (interiorBlockFirst P i)).val = a + d)
    (hlast : (s (interiorBlockLast P i)).val = a) :
    let J := Fin (interiorBlockLength P i + 1)
    ∃ (r' s' : J ↪ Fin (d + 1)) (W : ResidueChildWindow c N (d + 1) (Fin n) J r' s'),
      W.start = a ∧ W.rows = r ∧ W.cols = s ∧ W.inverse = B ∧
        W.index = originalChildIndex P i := by
  let J := Fin (interiorBlockLength P i + 1)
  let e : J ↪ Fin n := originalChildIndex P i
  have hfit : a + (d + 1) ≤ N := by
    have h := (r (interiorBlockFirst P i)).isLt
    rw [hfirst] at h
    omega
  have hR : StrictAnti (fun j : Fin n => (r j).val) := by
    intro j k hjk
    have h : ((r k).val : ℤ) < ((r j).val : ℤ) := by
      rw [hr, hr]
      apply P.xi_strictAnti
      change j.val + 1 < k.val + 1
      exact Nat.succ_lt_succ hjk
    exact_mod_cast h
  have hS : StrictAnti (fun j : Fin n => (s j).val) := by
    intro j k hjk
    have h : ((s k).val : ℤ) < ((s j).val : ℤ) := by
      rw [hs, hs]
      exact P.zeta_strictAnti (show j.castSucc < k.castSucc from hjk)
    exact_mod_cast h
  have hweak (j : Fin n) : (s j).val ≤ (r j).val := by
    have h : ((s j).val : ℤ) ≤ ((r j).val : ℤ) := by
      rw [hr, hs]
      exact P.zeta_le_xi_succ j
    exact_mod_cast h
  have hwin (j : Fin n) : (a ≤ (r j).val ∧ (r j).val < a + (d + 1)) ↔ j ∈ Set.range e := by
    change _ ↔ j ∈ Set.range (originalChildIndex P i)
    rw [original_child_index_range]
    constructor
    · rintro ⟨hl, hh⟩
      constructor
      · by_contra! hc
        have h := hR hc
        change (r (interiorBlockFirst P i)).val < (r j).val at h
        rw [hfirst] at h
        omega
      · by_contra! hc
        have h := hS hc
        change (s j).val < (s (interiorBlockLast P i)).val at h
        rw [hlast] at h
        exact (not_lt_of_ge hl) ((h0 j).mpr h)
    · rintro ⟨hl, hh⟩
      have h := hR.antitone hl
      change (r j).val ≤ (r (interiorBlockFirst P i)).val at h
      rw [hfirst] at h
      have h' := hS.antitone hh
      change (s (interiorBlockLast P i)).val ≤ (s j).val at h'
      rw [hlast] at h'
      have := hweak j
      omega
  have hri (j : J) : a ≤ (r (e j)).val ∧ (r (e j)).val < a + (d + 1) :=
    (hwin _).mpr ⟨j, rfl⟩
  have hsi (j : J) : a ≤ (s (e j)).val ∧ (s (e j)).val < a + (d + 1) :=
    ⟨(row_col_from_cut_iff h0 _).mp (hri j).1, (h1 _).mp (hri j).2⟩
  let R : J ↪ Fin (d + 1) := ⟨fun j => ⟨(r (e j)).val - a, by have := (hri j).2; omega⟩, by
    intro j k h
    have he := congrArg Fin.val h
    change (r (e j)).val - a = (r (e k)).val - a at he
    exact e.injective (r.injective (Fin.ext (by have := (hri j).1; have := (hri k).1; omega)))⟩
  let S : J ↪ Fin (d + 1) := ⟨fun j => ⟨(s (e j)).val - a, by have := (hsi j).2; omega⟩, by
    intro j k h
    have he := congrArg Fin.val h
    change (s (e j)).val - a = (s (e k)).val - a at he
    exact e.injective (s.injective (Fin.ext (by have := (hsi j).1; have := (hsi k).1; omega)))⟩
  have hrow (j : J) : strideWindow hfit (R j) = r (e j) := by
    apply Fin.ext
    change a + ((r (e j)).val - a) = (r (e j)).val
    have := (hri j).1
    omega
  have hcol (j : J) : strideWindow hfit (S j) = s (e j) := by
    apply Fin.ext
    change a + ((s (e j)).val - a) = (s (e j)).val
    have := (hsi j).1
    omega
  let W : ResidueChildWindow c N (d + 1) (Fin n) J R S :=
    ⟨a, hfit, r, s, B, hAB, hBA, h0, h1, e, hwin, hrow, hcol⟩
  exact ⟨R, S, W, rfl, rfl, rfl, rfl, rfl⟩

/-- The literal native auxiliary itself supplies a certified original residue
window. Its full proper inverse is produced by residue regularity, and the
full child endpoints and both cuts are read from the actual auxiliary. -/
theorem native_auxiliary_residue_window_exists {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hp : 2 ≤ ω.period) (hw : ω.widthZ ≤ 1)
    {D Y : Diagram} (hD : IsConnectedSkew D) {hY : CornerGluing.IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (hhigh : ω.period ≤ (c.top : ℤ))
    (hchild : span (ω.compose D) < (c.top : ℕ))
    {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : ω.compose (thickenedCoarse D) = CornerGluing.translate u P.cells) :
    let d := span (ω.compose D)
    let N := (P.topVar : ℕ) + 1
    let r := (Fin.succEmb n).trans (residueProbeRows P)
    let s := Fin.castSuccEmb.trans (residueProbeCols P)
    ∃ (i : Fin n), P.zeta i.castSucc < P.xi i.succ ∧
      CornerGluing.translate u (interiorBlockCells P i) = ω.compose D ∧
      NativeForwardWordReceipt ω P.cells (span (thickenedCoarse D)) ω.widthZ 0 ∧
      ∃ (R S : Fin (interiorBlockLength P i + 1) ↪ Fin (d + 1))
        (W : ResidueChildWindow c N (d + 1) (Fin n) (Fin (interiorBlockLength P i + 1)) R S),
        W.start = ω.period.toNat ∧ W.rows = r ∧ W.cols = s ∧
          W.index = originalChildIndex P i := by
  let A := thickenedCoarse D
  let F := ω.compose A
  let p := ω.period.toNat
  let d := span (ω.compose D)
  let N := (P.topVar : ℕ) + 1
  let r : Fin n ↪ Fin N := (Fin.succEmb n).trans (residueProbeRows P)
  let s : Fin n ↪ Fin N := Fin.castSuccEmb.trans (residueProbeCols P)
  have hP' : F = SkewGluing.translate u P.cells := hP
  have hr (i : Fin n) : ((r i).val : ℤ) = P.xi i.succ :=
    Int.toNat_of_nonneg (P.xi_pos i.succ).le
  have hs (i : Fin n) : ((s i).val : ℤ) = P.zeta i.castSucc :=
    Int.toNat_of_nonneg (P.zeta_nonneg i.castSucc)
  obtain ⟨hwords, hreg⟩ := native_auxiliary_original_receipt hω hp hw hD c hhigh hchild P u hP
  obtain ⟨B, hAB, hBA⟩ := original_proper_residue_inverse_exists c P r s hr hs hreg
  obtain ⟨i, hi, he, hl, hh⟩ := native_auxiliary_original_child_block hω ha hp hD P u hP
  have hcuts := (native_auxiliary_child_window hω ha hp hD).2.2.2
  have h0 := original_profile_flags_at_physical_cut P u hP' p hcuts.1 r s hr hs
  have h1 := original_profile_flags_at_physical_cut P u hP' (p + d + 1) hcuts.2 r s hr hs
  have h1' : HasSquareCutBefore (fun i => (r i).val) (fun i => (s i).val) (p + (d + 1)) := by
    simpa only [Nat.add_assoc] using h1
  have hp' : (p : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hlast : (s (interiorBlockLast P i)).val = p := by
    have h : ((s (interiorBlockLast P i)).val : ℤ) = (p : ℤ) :=
      (hs _).trans (hl.trans hp'.symm)
    exact_mod_cast h
  have hfirst : (r (interiorBlockFirst P i)).val = p + d := by
    have h : ((r (interiorBlockFirst P i)).val : ℤ) = ((p + d : ℕ) : ℤ) := by
      rw [hr, hh, Nat.cast_add, hp']
    exact_mod_cast h
  obtain ⟨R, S, W, hW, hWr, hWs, _, hWindex⟩ :=
    residue_child_window_of_original_block c P i r s B hr hs hAB hBA h0 h1' hfirst hlast
  exact ⟨i, hi, he, hwords, R, S, W, hW, hWr, hWs, hWindex⟩

end SkewRestorationBash
