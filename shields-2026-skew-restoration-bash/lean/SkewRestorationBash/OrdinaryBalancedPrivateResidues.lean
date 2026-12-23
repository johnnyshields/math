/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedPrivateCorners
import SkewRestorationBash.CentralPlacedGeometry
import SkewRestorationBash.MixedProductBirthRecurrence
import SkewCornerDescent.Matrix.ComponentDenominators

/-!
# Residues of actual private inverse entries

Use the original local ring at the selected connected prime. Distinct
components may use raws higher than the selected span; their true determinants,
not a low-generator surrogate, are regular denominators in this ring.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCornerDescent.Matrix
open SkewAreaInduction (profileBetaDiagram profileBetaDiagram_span
  connectedBetaProfile native_beta_words)
open SkewRibbonPeriod (betaX betaY)
open SkewRibbonRecognition.Comparison (jtMatrix det_jtMatrix_zero cornerIdx cornerIdx_coe dh)
open SkewCoframeRigidity.Coframe
  (CohField rowPos colPos rowPos_cast colPos_cast row_zero_eq colPos_pos)

variable {N w r : ℕ}

/-- A placed canonical positive component gives both complete physical words
on its closed interval, not just its extremal flags or its determinant. -/
theorem ordinary_placed_private_words (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    {a b : ℕ} (ha : 0 < a)
    (h : PlacedPositiveComponent (profileBetaDiagram (cellProfile D.diagram).2) a b) :
    ∃ (U : Diagram), IsConnectedSkew U ∧ span U = b - a ∧ b < N + 1 ∧
      HasPhysicalSquareCutBefore D.diagram a ∧ HasPhysicalSquareCutBefore D.diagram (b + 1) ∧
      ∀ k ≤ b - a, Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
        Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k := by
  let P₀ := (cellProfile D.diagram).2
  let D₀ := profileBetaDiagram P₀
  obtain ⟨m, E, hEc, hEn, hab, cut₀, cut₁, e, er, ec⟩ := h
  let P := connectedBetaProfile E hEn hEc
  let U := P.cells
  have hU : IsConnectedSkew U := P.isConnectedSkew_cells
  have hE : profileBetaDiagram P = E := placed_profile_beta_eq E hEn hEc
  have hs : span U = b - a := by
    have hS := profileBetaDiagram_span P
    rw [hE] at hS
    change SkewCoframeRigidity.Coframe.span E = span U at hS
    omega
  have hRow (i : Fin (cellProfile D.diagram).1) : (rowPos D₀ i : ℤ) = P₀.xi i.succ := by
    change (rowPos D₀ i : ℤ) = D₀.row i.succ
    rw [rowPos_cast, show D₀.col (Fin.last _) = 0 from P₀.zeta_last, sub_zero]
  have hCol (i : Fin (cellProfile D.diagram).1) : (colPos D₀ i : ℤ) = P₀.zeta i.castSucc := by
    change (colPos D₀ i : ℤ) = D₀.col i.castSucc
    rw [colPos_cast, show D₀.col (Fin.last _) = 0 from P₀.zeta_last, sub_zero]
  have hb : b < N + 1 := by
    have hrow : (rowPos D₀ (e 0).val : ℤ) = a + E.row 0 := er 0
    rw [row_zero_eq E hEn] at hrow
    have hj := whole_proper_row_int P₀ D.top (e 0).val
    change (((wholeProperRows P₀ D.top (e 0).val).val : ℕ) : ℤ) = P₀.xi (e 0).val.succ at hj
    rw [← hRow] at hj
    have hval : (wholeProperRows P₀ D.top (e 0).val).val = b := by omega
    exact hval ▸ (wholeProperRows P₀ D.top (e 0).val).isLt
  refine ⟨U, hU, hs, hb, cut₀, cut₁, ?_⟩
  intro k hk
  let x := a + k
  have hx : x ≤ b := by dsimp only [x]; omega
  have hx₁ : 0 < x := by dsimp only [x]; omega
  have hxN : (x : ℤ) < (span D.diagram : ℤ) := by
    rw [SkewRibbonPeriod.span_eq_xi_zero hD, D.top]
    exact_mod_cast hx.trans_lt hb
  have hr₀ : (x : ℤ) ∈ betaX D.diagram ↔ ∃ i, (rowPos D₀ i : ℤ) = x := by
    rw [betaX]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      refine Fin.cases ?_ (fun j hj => ⟨j, (hRow j).trans hj⟩) i hi
      intro hzero
      have ht : P₀.xi 0 = (span D.diagram : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hD).symm
      exact (ne_of_gt hxN (ht.symm.trans hzero)).elim
    · rintro ⟨i, hi⟩
      exact ⟨i.succ, (hRow i).symm.trans hi⟩
  have hc₀ : (x : ℤ) ∈ betaY D.diagram ↔ ∃ i, (colPos D₀ i : ℤ) = x := by
    rw [betaY]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      refine Fin.lastCases ?_ (fun j hj => ⟨j, (hCol j).trans hj⟩) i hi
      rw [P₀.zeta_last]
      exact fun hzero => (by omega : False).elim
    · rintro ⟨i, hi⟩
      exact ⟨i.castSucc, (hCol i).symm.trans hi⟩
  have hr₁ : (k : ℤ) ∈ betaX U ↔ ∃ i, E.row i = k := by
    change (k : ℤ) ∈ betaX P.cells ↔ _
    rw [betaX, cellProfile_cells]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change (∃ i, (profileBetaDiagram P).row i = k) ↔ _
    rw [hE]
  have hc₁ : (k : ℤ) ∈ betaY U ↔ ∃ i, E.col i = k := by
    change (k : ℤ) ∈ betaY P.cells ↔ _
    rw [betaY, cellProfile_cells]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change (∃ i, (profileBetaDiagram P).col i = k) ↔ _
    rw [hE]
  have place (j : Fin (cellProfile D.diagram).1) (hj : a ≤ colPos D₀ j)
      (hj' : colPos D₀ j ≤ b) : ∃ i, (e i).val = j := by
    let z : {j : Fin (cellProfile D.diagram).1 // a ≤ colPos D₀ j ∧
        colPos D₀ j ≤ a + SkewCoframeRigidity.Coframe.span E} := ⟨j, hj, by simpa only [← hab]⟩
    exact ⟨e.symm z, congrArg Subtype.val (e.apply_symm_apply z)⟩
  have hrr : (x : ℤ) ∈ betaX D.diagram ↔ (k : ℤ) ∈ betaX U := by
    rw [hr₀, hr₁]
    constructor
    · rintro ⟨j, hj⟩
      have hj₀ : a ≤ rowPos D₀ j := by dsimp only [x] at hj; omega
      have hj₁ : rowPos D₀ j < b + 1 := by omega
      obtain ⟨i, rfl⟩ := place j (by exact le_of_not_gt (fun hb =>
        (not_lt_of_ge hj₀) ((cut₀ j).mpr hb))) (by exact Nat.lt_succ_iff.mp ((cut₁ j).mp hj₁))
      exact ⟨i, by
        have h : (rowPos D₀ (e i).val : ℤ) = a + E.row i := er i
        dsimp only [x] at hj; omega⟩
    · rintro ⟨i, hi⟩
      exact ⟨(e i).val, by
        have h : (rowPos D₀ (e i).val : ℤ) = a + E.row i := er i
        rw [h, hi]; simp [x]⟩
  have hcc : (x : ℤ) ∈ betaY D.diagram ↔ (k : ℤ) ∈ betaY U := by
    rw [hc₀, hc₁]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := place j (by dsimp only [x] at hj; omega) (by omega)
      exact ⟨i, by
        have h : (colPos D₀ (e i).val : ℤ) = a + E.col i := ec i
        dsimp only [x] at hj; omega⟩
    · rintro ⟨i, hi⟩
      exact ⟨(e i).val, by
        have h : (colPos D₀ (e i).val : ℤ) = a + E.col i := ec i
        rw [h, hi]; simp [x]⟩
  have hkU : (k : ℤ) ≤ span U := by rw [hs]; exact_mod_cast hk
  have hxBits := native_beta_words hD (by positivity : (0 : ℤ) ≤ x) hxN.le
  have hkBits := native_beta_words hU (by positivity : (0 : ℤ) ≤ k) hkU
  have hr := hxBits.1.symm.trans (hrr.trans hkBits.1)
  have hc := hxBits.2.symm.trans (hcc.trans hkBits.2)
  have h₀ := Xw_bit hD (by positivity : (0 : ℤ) ≤ x) hxN.le
  have h₁ := Yw_bit hD (by positivity : (0 : ℤ) ≤ x) hxN.le
  have h₂ := Xw_bit hU (by positivity : (0 : ℤ) ≤ k) hkU
  have h₃ := Yw_bit hU (by positivity : (0 : ℤ) ≤ k) hkU
  change Xw D.diagram (x : ℤ) = Xw U k ∧ Yw D.diagram (x : ℤ) = Yw U k
  exact ⟨by omega, by omega⟩

private theorem physical_original_complete (x : Lambda) :
    positiveRawEmbedding (originalMap x) = completeIntoCohField x := by
  unfold positiveRawEmbedding originalMap
  rw [IsFractionRing.lift_algebraMap]
  rfl

/-- Embed the actual selected local ring into the common original physical raw field. -/
noncomputable def privatePhysicalLocal {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) : c.RegularRing →+* CohField :=
  positiveRawEmbedding.comp c.regularEmbedding

/-- The full selected local ring embeds faithfully, including all independent higher raws. -/
theorem private_physical_local_injective {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) : Function.Injective (privatePhysicalLocal c) :=
  positiveRawEmbedding.injective.comp c.regularEmbedding_injective

/-- A distinct connected component gives a regular inverse entry in the
original local ring; its determinant may contain larger independent raws. -/
theorem ordinary_distinct_private_raw_entry_regular {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (P : Profile r) (hTop : P.xi 0 = (w : ℤ))
    (hne : CornerGluing.cellSchur D hD.1 ≠ P.schur) (i j : Fin (w + 1)) :
    ∃ v : c.RegularRing, privatePhysicalLocal c v = noTailIntrinsicInverse P hTop i j := by
  classical
  let rows := noTailFullRows P hTop
  let cols := noTailFullCols P hTop
  let J := jtMatrix P 0
  let f := completeIntoCohField
  let A := J.map f
  change ∃ v, privatePhysicalLocal c v = embeddedNegativeInverse rows cols A⁻¹ i j
  by_cases hi : i ∈ Set.range cols
  · by_cases hj : j ∈ Set.range rows
    · rcases hi with ⟨u, rfl⟩
      rcases hj with ⟨v, rfl⟩
      obtain ⟨_, y, _, hyP, _, hy⟩ :=
        original_inverse_regular_denominator hD (SkewRibbonPeriod.toCornerProfile P) hne u v
      have hJy : J.det = y := (det_jtMatrix_zero P).trans hyP.symm
      have hdet : ¬ CornerGluing.cellSchur D hD.1 ∣ J.det := by rwa [hJy]
      let b : c.selectedIdeal.primeCompl := ⟨J.det, fun hn => hdet ((c.mem_selectedIdeal _).mp hn)⟩
      refine ⟨-IsLocalization.mk' c.RegularRing (J.adjugate u v) b, ?_⟩
      rw [embedded_entry_at_flags, map_neg]
      apply congrArg Neg.neg
      change positiveRawEmbedding (c.regularEmbedding (IsLocalization.mk' c.RegularRing _ b)) = _
      rw [c.regularEmbedding_fraction, map_div₀, physical_original_complete,
        physical_original_complete]
      have hd : A.det = f J.det := (f.map_det J).symm
      have ha : A.adjugate = f.mapMatrix J.adjugate := (f.map_adjugate J).symm
      change f (J.adjugate u v) / f J.det = _
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hd, ha]
      change f (J.adjugate u v) / f J.det = (f J.det)⁻¹ * f (J.adjugate u v)
      rw [div_eq_mul_inv, mul_comm]
    · refine ⟨0, ?_⟩
      rw [map_zero, embedded_entry_zero rows cols A⁻¹ i j (Or.inr hj)]
  · refine ⟨0, ?_⟩
    rw [map_zero, embedded_entry_zero rows cols A⁻¹ i j (Or.inl hi)]

/-- A connected profile with the genuine selected prime has its actual monic
corner parameter, normalized by the physical highest-raw cofactor. -/
theorem ordinary_selected_private_monic {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (P : Profile r) (hP : CornerGluing.cellSchur D hD.1 = P.schur) :
    privatePhysicalLocal c (selectedBirthMonic c) = noTailPanelMonic P := by
  have hIdx : cornerIdx P = c.top := by
    have hs := congrArg polynomialSpan hP
    rw [← cellSchur_cells P, SkewRibbonPeriod.cellSchur_eq_corner P.isConnectedSkew_cells,
      CornerGluing.polynomialSpan_cellSchur hD,
      CornerGluing.polynomialSpan_cellSchur
        (show CornerGluing.IsConnectedSkew P.cells from P.isConnectedSkew_cells), ← c.span_eq] at hs
    apply PNat.coe_injective
    have hc : ((cornerIdx P : ℕ+) : ℤ) = P.xi 0 := cornerIdx_coe P
    have ht := SkewRibbonPeriod.span_eq_xi_zero P.isConnectedSkew_cells
    rw [cellProfile_cells] at ht
    change (span P.cells : ℤ) = P.xi 0 at ht
    have hsp : CornerGluing.span P.cells = span P.cells := rfl
    omega
  have hC : dh c.top P.schur = c.coefficient := by
    rw [← hP, c.prime_eq]
    simp [dh, affineCoordinate, MvPolynomial.pderiv_eq_zero_of_notMem_vars c.top_notMem_coefficient,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars c.top_notMem_remainder]
  change positiveRawEmbedding (c.regularEmbedding (selectedBirthMonic c)) = _
  rw [selected_birth_monic_embedding, map_div₀, physical_original_complete,
    physical_original_complete, hP, noTailPanelMonic, hIdx, hC]

/-- This corner is the actual extremal inverse entry of a complete placed
copy of the selected prime. Both literal words and both cuts are retained. -/
def OrdinaryPlacedPrivatePrime (H : NoTailRead N) (i j : Fin (N + 1)) (π : Lambda) : Prop :=
  ∃ U : Diagram, IsConnectedSkew U ∧ SkewGluing.cellSchur U = π ∧
    j.val = i.val + span U ∧ HasPhysicalSquareCutBefore H.diagram i.val ∧
      HasPhysicalSquareCutBefore H.diagram (j.val + 1) ∧
      ∀ k ≤ span U, Xw H.diagram ((i.val + k : ℕ) : ℤ) = Xw U k ∧
        Yw H.diagram ((i.val + k : ℕ) : ℤ) = Yw U k

private theorem private_selected_monic_ne_zero {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) : privatePhysicalLocal c (selectedBirthMonic c) ≠ 0 := by
  change positiveRawEmbedding (c.regularEmbedding (selectedBirthMonic c)) ≠ 0
  rw [selected_birth_monic_embedding, map_div₀]
  exact div_ne_zero
    ((map_ne_zero_iff _ positiveRawEmbedding.injective).2
      ((map_ne_zero_iff _ originalMap_injective).2 (CornerGluing.irreducible_cellSchur hD).ne_zero))
    ((map_ne_zero_iff _ positiveRawEmbedding.injective).2
      ((map_ne_zero_iff _ originalMap_injective).2 c.coefficient_ne_zero))

private theorem private_placed_start {H : NoTailRead N} {a b : ℕ}
    (h : PlacedPositiveComponent (profileBetaDiagram (cellProfile H.diagram).2) a b) : 0 < a := by
  obtain ⟨m, E, _, hEn, _, _, _, e, _, hc⟩ := h
  have hl : E.col (Fin.last m) = 0 := hEn
  have hcol := hc (Fin.last m)
  have hp := colPos_pos (profileBetaDiagram (cellProfile H.diagram).2) (e (Fin.last m)).val
  omega

open scoped Classical in
/-- At the selected positive span the residue is `−1` exactly at a genuine
placed selected corner, and zero elsewhere. This is for the literal raw
inverse; the common-gauge extremal comparison transfers its differences. -/
theorem ordinary_private_raw_span_residue {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (H : NoTailRead N) (hH : IsConnectedSkew H.diagram)
    (i j : Fin (N + 1)) (hi : 0 < i.val) (hij : j.val = i.val + CornerGluing.span D) :
    ∃ z : c.RegularRing, privatePhysicalLocal c z =
        privatePhysicalLocal c (selectedBirthMonic c) * ordinaryPrivateRaw H i j ∧
      c.regularResidue z =
        if OrdinaryPlacedPrivatePrime H i j (CornerGluing.cellSchur D hD.1) then -1 else 0 := by
  classical
  let e := privatePhysicalLocal c
  let δ := selectedBirthMonic c
  have hlt : i.val < j.val := by
    have hp := span_pos (show SkewGluing.IsConnectedSkew D from hD)
    have hq : CornerGluing.span D = span D := rfl
    omega
  by_cases hs : OrdinaryPlacedPrivatePrime H i j (CornerGluing.cellSchur D hD.1)
  · obtain ⟨U, hU, hπ, hLast, cL, cR, hWords⟩ := id hs
    have hj := j.isLt
    have hW : i.val + (span U + 1) ≤ N + 1 := by omega
    have ht : (cellProfile U).2.xi 0 = (span U : ℤ) :=
      (SkewRibbonPeriod.span_eq_xi_zero hU).symm
    have hRead := ordinary_private_raw_connected_window H hH hi hW cL
      (by rwa [show i.val + (span U + 1) = j.val + 1 by omega]) hU rfl ht hWords
    have hFirst : strideWindow hW 0 = i := Fin.ext (Nat.add_zero _)
    have hEnd : strideWindow hW (Fin.last (span U)) = j := Fin.ext hLast.symm
    have hR := congrArg (fun M : Matrix (Fin (span U + 1)) (Fin (span U + 1)) CohField =>
      M 0 (Fin.last (span U))) hRead
    change ordinaryPrivateRaw H (strideWindow hW 0) (strideWindow hW (Fin.last (span U))) =
      noTailIntrinsicInverse (cellProfile U).2 ht 0 (Fin.last (span U)) at hR
    have hP : CornerGluing.cellSchur D hD.1 = (cellProfile U).2.schur :=
      hπ.symm.trans (cellSchur_of_isConnectedSkew hU)
    rw [hFirst, hEnd, no_tail_intrinsic_top, ← ordinary_selected_private_monic c _ hP] at hR
    refine ⟨-1, ?_, by rw [ite_eq_left hs, map_neg, map_one]⟩
    rw [hR, map_neg, map_one, mul_neg, mul_inv_cancel₀ (private_selected_monic_ne_zero c)]
  · have hReg : ∃ z : c.RegularRing, e z = ordinaryPrivateRaw H i j := by
      by_cases hPos : ordinaryPositiveSeat H.diagram i.val
      · obtain ⟨a, b, hai, hib, hPlaced⟩ := hPos
        have ha := private_placed_start hPlaced
        obtain ⟨U, hU, hSpan, hb, cL, cR, hWords⟩ :=
          ordinary_placed_private_words H hH ha hPlaced
        by_cases hjb : j.val ≤ b
        · have hne : CornerGluing.cellSchur D hD.1 ≠ (cellProfile U).2.schur := by
            intro h
            have hp : CornerGluing.cellSchur D hD.1 = SkewGluing.cellSchur U :=
              h.trans (cellSchur_of_isConnectedSkew hU).symm
            have hSpan' := congrArg polynomialSpan hp
            rw [SkewRibbonPeriod.cellSchur_eq_corner hU,
              CornerGluing.polynomialSpan_cellSchur hD,
              CornerGluing.polynomialSpan_cellSchur
                (show CornerGluing.IsConnectedSkew U from hU)] at hSpan'
            have hsU : CornerGluing.span U = span U := rfl
            have hia : i.val = a := by omega
            have hjb' : j.val = b := by omega
            apply hs
            refine ⟨U, hU, hp.symm, by omega, ?_, ?_, ?_⟩
            · simpa only [hia] using cL
            · simpa only [hjb'] using cR
            · simpa only [hia, hSpan] using hWords
          let v := b - a
          have hW : a + (v + 1) ≤ N + 1 := by dsimp only [v]; omega
          have hR : a + (v + 1) = b + 1 := by dsimp only [v]; omega
          have ht : (cellProfile U).2.xi 0 = (v : ℤ) := by
            rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hSpan]
          let u₀ : Fin (v + 1) := ⟨i.val - a, by dsimp only [v]; omega⟩
          let u₁ : Fin (v + 1) := ⟨j.val - a, by dsimp only [v]; omega⟩
          have h₀ : strideWindow hW u₀ = i := Fin.ext (by change a + (i.val - a) = i.val; omega)
          have h₁ : strideWindow hW u₁ = j := Fin.ext (by change a + (j.val - a) = j.val; omega)
          have hRead := ordinary_private_raw_connected_window H hH ha hW cL
            (by rwa [hR]) hU hSpan ht hWords
          have hEntry := congrArg (fun M : Matrix (Fin (v + 1)) (Fin (v + 1)) CohField =>
            M u₀ u₁) hRead
          change ordinaryPrivateRaw H (strideWindow hW u₀) (strideWindow hW u₁) =
            noTailIntrinsicInverse (cellProfile U).2 ht u₀ u₁ at hEntry
          rw [h₀, h₁] at hEntry
          obtain ⟨z, hz⟩ := ordinary_distinct_private_raw_entry_regular c _ ht hne u₀ u₁
          exact ⟨z, hz.trans hEntry.symm⟩
        · have hZero := ordinary_private_raw_cut H cR i j (by omega) (by omega)
          exact ⟨0, (map_zero e).trans hZero.symm⟩
      · have hCut := (ordinary_seat_cuts_of_not_positive H.diagram i.val hPos).2
        have hZero := ordinary_private_raw_cut H hCut i j (by omega) (by omega)
        exact ⟨0, (map_zero e).trans hZero.symm⟩
    obtain ⟨z, hz⟩ := hReg
    exact ⟨δ * z, by rw [map_mul, hz], by
      rw [ite_eq_right hs, map_mul, selected_birth_monic_residue, zero_mul]⟩

end SkewRestorationBash
