/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/SourceHeadStationary.lean (cited tensor)
import SkewRestorationTensor.RibbonHeadAdjoint
import SkewRestorationClock.Operators.SpanHeadWords
import SkewRestorationClock.Operators.HeadsSourceEq
import SkewRestorationClock.Operators.KBlockSupport

/-!
# Source stationarity of the heads of a ribbon chart

Formalizes the stationarity of the source heads used in `lem:ribbon` ("by stationarity on the
source"): any two internal head blocks of the projection of a source chart differ by a multiple of
the scalar-output matrix `Π_0 = e ρ`, the multiple being the difference of their corners.  Equivalently
`B_i - λ_i Π_0` is independent of `i`.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon PowerSeries Matrix

/-- A cut of the source profile at a height-one position is a cut of its padded inverse. -/
theorem isCut_of_height {n d : ℕ} (P : Profile n) (hd : 0 < d) (hd' : d ≤ Prof.span P)
    (h : heightB P.cells (d - 1) = 1) : IsCut (Prof.properPaddedInverse P) d := by
  intro k l hk hl
  exact ext_inverse_crossing P (k := d - 1) (by omega) h (by omega) (by omega)

/-- **Source heads differ by multiples of `Π_0`.** Only the cuts at the two compared heads
and the outside caps are needed, so a large component elsewhere does not affect the comparison. -/
theorem source_head_sub {r p M w : ℕ} (PF : Profile (r + 1)) {R C : Finset ℕ}
    (hSW : SlotWords (wordX PF.cells) (wordY PF.cells) p M w R C) (hp : 0 < p)
    (hN : Prof.span PF = M * p + w)
    (c0 : IsCut (Prof.properPaddedInverse PF) (w + 1))
    (cM : IsCut (Prof.properPaddedInverse PF) (M * p))
    {s t : ℕ} (hs1 : 1 ≤ s) (hsM : s < M) (ht1 : 1 ≤ t) (htM : t < M)
    (csL : IsCut (Prof.properPaddedInverse PF) (s * p))
    (csR : IsCut (Prof.properPaddedInverse PF) (s * p + (w + 1)))
    (ctL : IsCut (Prof.properPaddedInverse PF) (t * p))
    (ctR : IsCut (Prof.properPaddedInverse PF) (t * p + (w + 1))) :
    blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (s * p) (s * p) (w + 1) -
        blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (t * p) (t * p)
          (w + 1) =
      (blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (s * p) (s * p)
            (w + 1) 0 (Fin.last w) -
        blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (t * p) (t * p)
            (w + 1) 0 (Fin.last w)) •
        Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → LambdaField)
          (fun k : Fin (w + 1) => coeff (w - (k : ℕ))
            (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries *
              unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)) := by
  classical
  have hM : 2 ≤ M := by omega
  set m := Prof.span PF with hmdef
  set L := Prof.properPaddedInverse PF with hLdef
  have hL := Prof.isPaddedInverse_properPaddedInverse PF
  have h0 := Prof.properPadded_zero_notMem PF
  have hlast := Prof.properPadded_last_notMem PF
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  have hUc : constantCoeff (unitU m L jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)
  have hUc' : constantCoeff (unitU m (antiT L) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')
  have n1 : constantCoeff (unitU m L jtSeries) ≠ 0 := by rw [hUc]; exact one_ne_zero
  have n2 : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by rw [hUc']; exact one_ne_zero
  have c0' : IsCut (antiT L) (w + 1) :=
    isCut_antiT_of L (by omega) (by
      rw [show m + 1 - (w + 1) = M * p by omega]
      exact cM)
  have hagree := unitU_blk_agree (H := jtSeries) L (w := w) (by omega) c0
  have hagree' := unitU_blk_agree (H := jtSeries) (antiT L) (w := w) (by omega) c0'
  have key (s : ℕ) (hs1 : 1 ≤ s) (hsM : s < M) (cL : IsCut L (s * p))
      (cR : IsCut L (s * p + (w + 1))) :
      (∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
        kOp (blk L (s * p) (s * p) (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) i j =
          kOp (blk L 0 0 (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) i j) ∧
      (∀ i j : Fin (w + 1), j ≠ Fin.last w →
        kOp (blk L (s * p) (s * p) (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) i j =
          kOp (blk L (m - w) (m - w) (w + 1)) (unitU m L jtSeries)
            (unitU m (antiT L) jtSeries) i j) := by
    have h1 : (s + 1) * p ≤ M * p := Nat.mul_le_mul_right p hsM
    rw [Nat.add_mul, one_mul] at h1
    have hw : s * p + (w + 1) ≤ m + 1 := by omega
    obtain ⟨i1, -, -, i4⟩ := hsrcIncl_of_slotWords PF hSW hp hN hs1 hsM hw _ _ hL
    refine ⟨?_, ?_⟩
    · intro i hi j
      exact kblock_first_row hL h0 hw cL cR c0
        (unitU m L jtSeries) (unitU m (antiT L) jtSeries) hagree i1.1 i1.2 i hi j
    · intro i j hj
      exact kblock_last_col hL' h0' (a := s * p) (a' := m + 1 - (s * p + (w + 1))) (by omega)
        cL cR c0' (unitU m L jtSeries) (unitU m (antiT L) jtSeries) hagree' i4.1 i4.2 i j hj
  have hg0 : coeff 0 (unitU m (antiT L) jtSeries * (jtSeries * unitU m L jtSeries)) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, hUc', hUc, constantCoeff_jtSeries]
    ring
  have cornerT (K : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) :
      (K * mulMat w (unitU m (antiT L) jtSeries * (jtSeries * unitU m L jtSeries))) 0
        (Fin.last w) = K 0 (Fin.last w) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
    · rw [mulMat_apply, ite_eq_left le_rfl, Nat.sub_self, hg0, mul_one]
    · intro c _ hc
      have hc' : (c : ℕ) ≠ w := fun h => hc (Fin.ext (by simpa using h))
      have hcl := c.isLt
      rw [mulMat_apply, ite_eq_right (by simp; omega), mul_zero]
    · simp
  have headK (s : ℕ) (hsM : s < M) (cL : IsCut L (s * p)) (cR : IsCut L (s * p + (w + 1))) :
      blk (projOp m L jtSeries) (s * p) (s * p) (w + 1) =
        kOp (blk L (s * p) (s * p) (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) *
          mulMat w (unitU m (antiT L) jtSeries * (jtSeries * unitU m L jtSeries)) := by
    have h1 : (s + 1) * p ≤ M * p := Nat.mul_le_mul_right p hsM
    rw [Nat.add_mul, one_mul] at h1
    have hw : s * p + (w + 1) ≤ m + 1 := by omega
    have ea := blk_projOpOf_eq_kOp_mul L jtSeries (unitU m L jtSeries)
      (unitU m (antiT L) jtSeries) hw cL cR n1 n2
    rw [blk_kOp L _ _ n1 hw cL cR] at ea
    exact ea
  have hKsub : kOp (blk L (s * p) (s * p) (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) -
      kOp (blk L (t * p) (t * p) (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) =
      (kOp (blk L (s * p) (s * p) (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) 0
          (Fin.last w) -
        kOp (blk L (t * p) (t * p) (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) 0
          (Fin.last w)) • Matrix.single (0 : Fin (w + 1)) (Fin.last w) (1 : LambdaField) := by
    obtain ⟨a1, a2⟩ := key s hs1 hsM csL csR
    obtain ⟨b1, b2⟩ := key t ht1 htM ctL ctR
    ext i j
    by_cases hi : i = 0
    · by_cases hj : j = Fin.last w
      · subst hi; subst hj
        simp
      · subst hi
        rw [Matrix.sub_apply, a2 0 j hj, b2 0 j hj, sub_self, Matrix.smul_apply,
          Matrix.single_apply, if_neg (fun h => hj h.2.symm), smul_zero]
    · rw [Matrix.sub_apply, a1 i hi j, b1 i hi j, sub_self, Matrix.smul_apply,
        Matrix.single_apply, if_neg (fun h => hi h.1.symm), smul_zero]
  rw [headK s hsM csL csR, headK t htM ctL ctR, ← Matrix.sub_mul, hKsub, Matrix.smul_mul]
  have hS : Matrix.single (0 : Fin (w + 1)) (Fin.last w) (1 : LambdaField) *
      mulMat w (unitU m (antiT L) jtSeries * (jtSeries * unitU m L jtSeries)) =
      Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → LambdaField)
        (fun k : Fin (w + 1) => coeff (w - (k : ℕ)) (valueV m L jtSeries *
          unitU m (antiT L) jtSeries)) := by
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
    · have hcl := c.isLt
      rw [mulMat_apply, if_pos (by simp; omega), Matrix.vecMulVec_apply]
      have hc : ((Fin.last w : Fin (w + 1)) : ℕ) - (c : ℕ) = w - (c : ℕ) := by simp
      rw [hc, show valueV m L jtSeries * unitU m (antiT L) jtSeries =
        unitU m (antiT L) jtSeries * (jtSeries * unitU m L jtSeries) by
          change jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries = _
          ring]
      by_cases hr : r = 0
      · subst hr; simp [Matrix.single_apply]
      · simp [Matrix.single_apply, Pi.single_apply, hr, Ne.symm hr]
    · intro k _ hk
      rw [Matrix.single_apply, if_neg (fun h => hk h.2.symm), zero_mul]
    · simp
  rw [hS, cornerT, cornerT]

/-- The head differences for a profile of any number of rows: a single row has zero heads. -/
theorem source_head_sub_any {n p M w : ℕ} (PF : Profile n) (hp2 : 2 ≤ p) (hM : 2 ≤ M)
    (hwp : w < p) (hN : Prof.span PF = M * p + w)
    (hV : (diagramVariesSet PF.cells p).card ≤ 2)
    (hcL : ∀ s, 1 ≤ s → s ≤ M → heightB PF.cells (s * p - 1) = 1)
    (hcR : ∀ s, s < M → heightB PF.cells (s * p + w) = 1)
    {s t : ℕ} (hs1 : 1 ≤ s) (hsM : s < M) (ht1 : 1 ≤ t) (htM : t < M) :
    blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (s * p) (s * p) (w + 1) -
        blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (t * p) (t * p)
          (w + 1) =
      (blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (s * p) (s * p)
            (w + 1) 0 (Fin.last w) -
        blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (t * p) (t * p)
            (w + 1) 0 (Fin.last w)) •
        Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → LambdaField)
          (fun k : Fin (w + 1) => coeff (w - (k : ℕ))
            (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries *
              unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)) := by
  cases n with
  | zero =>
    have hz : Prof.properPaddedInverse PF = 0 := by
      ext c i
      exact (Prof.isPaddedInverse_properPaddedInverse PF).row_eq_zero c (by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro a
        exact a.elim0) i
    have hq : projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries = 0 := by
      rw [projOp_eq, hz]
      simp
    rw [hq]
    ext i j
    simp [SkewRestorationClock.Operators.blk, SkewRestorationClock.Operators.ext]
  | succ r =>
    have hspan : span PF.cells = M * p + w := by
      rw [Prof.span_cells (P := PF)]
      exact hN
    obtain ⟨R, C, hSW⟩ := slotWords_of_varies PF.isConnectedSkew_cells hp2 hM hwp hspan hV
    have cutL (j : ℕ) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
        IsCut (Prof.properPaddedInverse PF) (j * p) := by
      have hmul := Nat.mul_le_mul_right p hjM
      exact isCut_of_height PF (Nat.mul_pos hj1 (by omega)) (by omega) (hcL j hj1 hjM)
    have cutR (j : ℕ) (hjM : j < M) :
        IsCut (Prof.properPaddedInverse PF) (j * p + (w + 1)) := by
      have hmul := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hjM)
      rw [Nat.succ_mul] at hmul
      exact isCut_of_height PF (by omega) (by omega) (by simpa using hcR j hjM)
    exact source_head_sub PF hSW (by omega) hN (by simpa using cutR 0 (by omega))
      (cutL M (by omega) le_rfl) hs1 hsM ht1 htM (cutL s hs1 hsM.le) (cutR s hsM)
      (cutL t ht1 htM.le) (cutR t htM)

/-- The unit series of the reflected board is that of the half-turn profile. -/
theorem unitU_antiT_eq_rotate {n : ℕ} (P : Profile n) :
    unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries =
      unitU (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries := by
  have hm : Prof.span P.rotate = Prof.span P := operator_span_rotate P
  have hc : ∀ {u v : ℕ} (e : u = v) (L : Matrix (Fin (u + 1)) (Fin (u + 1)) LambdaField),
      unitU v (e ▸ L) jtSeries = unitU u L jtSeries := by
    intro u v e L
    subst e
    rfl
  rw [← proper_padded_inverse_rotate P]
  exact hc hm _

/-- The weight is the same for both readings. -/
theorem headWeight_rotate {n : ℕ} (P : Profile n) (w : ℕ) :
    headWeight P.rotate w = headWeight P w := by
  unfold headWeight
  rw [Profile.rotate_rotate]
  funext k
  congr 1
  change jtSeries * unitU _ _ jtSeries * unitU _ _ jtSeries =
    jtSeries * unitU _ _ jtSeries * unitU _ _ jtSeries
  ring

/-- **Source stationarity (forward reading).**  Any two internal heads of the source of a ribbon
chart differ by the difference of their corners times `Π_0 = e ρ` for the weight of `headWeight`. -/
theorem ribbon_source_head_sub {F : Diagram} {χ : Chart} {p w : ℕ}
    (hF : IsConnectedSkew F) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) (hw : χ.ω.width = w)
    {s t : ℕ} (hs1 : 1 ≤ s) (hsM : s < span χ.D) (ht1 : 1 ≤ t) (htM : t < span χ.D) :
    ribbonActualHead (cellProfile F).2 p w s - ribbonActualHead (cellProfile F).2 p w t =
      (ribbonActualHead (cellProfile F).2 p w s 0 (Fin.last w) -
        ribbonActualHead (cellProfile F).2 p w t 0 (Fin.last w)) •
        ClosedPath.scalarOutput (headWeight (cellProfile F).2 w) := by
  obtain ⟨-, hp2, hM, hwp, -⟩ := chart_numerics hp.symm hχ
  have hN : Prof.span (cellProfile F).2 = span χ.D * p + w := by
    rw [diagram_profile_operator_span F hF,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  obtain ⟨v, hv⟩ := hF.exists_translate_cells
  have hV := varies_le_two_of_chartOf (⟨hχ, hp⟩ : SkewRestorationClock.IsProperLegalOfPitch χ p) hch
    (cellProfile F).2.isConnectedSkew_cells v hv
  have hcL : ∀ s, 1 ≤ s → s ≤ span χ.D → heightB (cellProfile F).2.cells (s * p - 1) = 1 := by
    intro s hs1 hsM
    have hc := ribbon_band_cut_transfer hF hF rfl hχ hch hp ribbon (s - 1) (by omega)
    rw [show s - 1 + 1 = s by omega] at hc
    rw [diagram_profile_height F hF]
    exact hc.2.1
  have hcR : ∀ s, s < span χ.D → heightB (cellProfile F).2.cells (s * p + w) = 1 := by
    intro s hsM
    have hc := ribbon_band_cut_transfer hF hF rfl hχ hch hp ribbon s hsM
    rw [hw] at hc
    rw [diagram_profile_height F hF]
    exact hc.1.1
  have h := source_head_sub_any (cellProfile F).2 hp2 hM (hw ▸ hwp) hN hV hcL hcR hs1 hsM ht1 htM
  have e := unitU_antiT_eq_rotate (cellProfile F).2
  rw [e] at h
  unfold ribbonActualHead ClosedPath.scalarOutput headWeight
  exact h

/-- **Source stationarity (half-turn reading).**  The same statement for the half-turn board, with
the same weight. -/
theorem ribbon_source_head_sub_rotate {F : Diagram} {χ : Chart} {p w : ℕ}
    (hF : IsConnectedSkew F) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) (hw : χ.ω.width = w)
    {s t : ℕ} (hs1 : 1 ≤ s) (hsM : s < span χ.D) (ht1 : 1 ≤ t) (htM : t < span χ.D) :
    ribbonActualHead (cellProfile (rotate F)).2 p w s -
        ribbonActualHead (cellProfile (rotate F)).2 p w t =
      (ribbonActualHead (cellProfile (rotate F)).2 p w s 0 (Fin.last w) -
        ribbonActualHead (cellProfile (rotate F)).2 p w t 0 (Fin.last w)) •
        ClosedPath.scalarOutput (headWeight (cellProfile F).2 w) := by
  have hpR : χ.rotate.period = p := chart_turn_period hp
  have hwR : χ.rotate.ω.width = w := (MarkedInner.width_rotate χ.ω).trans hw
  have spanR : span χ.rotate.D = span χ.D := span_rotate
  have ribbonR (j : ℕ) (hj : j < span χ.rotate.D) : heightB χ.rotate.D j = 1 := by
    rw [spanR] at hj
    change heightB (rotate χ.D) j = 1
    rw [heightB_rotate_reflect hχ.1 hj]
    exact ribbon _ (by omega)
  have h := ribbon_source_head_sub (isConnectedSkew_rotate hF) hχ.rotate
    (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR (s := s) (t := t) hs1 (by rw [spanR]; exact hsM)
    ht1 (by rw [spanR]; exact htM)
  rw [cellProfile_rotate hF] at h ⊢
  dsimp only at h ⊢
  rw [headWeight_rotate] at h
  exact h

end SkewRestorationTensor
