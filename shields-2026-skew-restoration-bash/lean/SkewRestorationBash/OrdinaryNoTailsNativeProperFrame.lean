/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsMarkedStationarity

/-!
# The same proper native marked inverse in every source window

The complete source native panel and its genuine zero deletion have the
same regular proper inverse in the original cap gauge. The zero deletion
is compared by both physical flag lists; it is not inferred from its zero
corner alone.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Seat" => Fin (w + 1)
local notation "Mat" K => Matrix Seat Seat K

/-- Lower-field normalized proper inverse of a connected mark after deleting
its actual extreme row and column. The argument is the true cap sequence. -/
noncomputable def noTailNativeRegular {r : ℕ} (P : Profile r) (hP : P.xi 0 = (w : ℤ))
    (g : ℕ → Low) (hg : g 0 = 1) : Mat Low :=
  (noTailBorderParts (livePhysicalLowerLetters w) (noTailPanelRows P hP) (noTailPanelCols P hP)
    (noTailProperLower P hP)⁻¹ (toeplitzGaugeUnit (w + 1) hg)).1

private theorem no_tail_native_regular_extrema {r : ℕ} (P : Profile r)
    (hP : P.xi 0 = (w : ℤ)) :
    noTailPanelRows P hP (Sum.inr ()) = Fin.last w ∧ noTailPanelCols P hP (Sum.inr ()) = 0 := by
  constructor
  · change noTailFullRows P hP ((finSuccEquiv r).symm none) = _
    rw [finSuccEquiv_symm_none]
    apply Fin.ext
    change (P.xi 0).toNat = w
    rw [hP, Int.toNat_natCast]
  · change noTailFullCols P hP (finSuccEquivLast.symm none) = _
    rw [finSuccEquivLast_symm_none]
    apply Fin.ext
    change (P.zeta (Fin.last r)).toNat = 0
    rw [P.zeta_last]
    rfl

private theorem no_tail_native_proper_labels {r : ℕ} (P : Profile r) (hP : P.xi 0 = (w : ℤ))
    (i : Fin r) : ((noTailPanelRows P hP (Sum.inl i)).val : ℤ) = P.xi i.succ ∧
      ((noTailPanelCols P hP (Sum.inl i)).val : ℤ) = P.zeta i.castSucc := by
  constructor
  · change ((noTailFullRows P hP ((finSuccEquiv r).symm (some i))).val : ℤ) = _
    rw [finSuccEquiv_symm_some]
    exact Int.toNat_of_nonneg (P.xi_pos _).le
  · change ((noTailFullCols P hP (finSuccEquivLast.symm (some i))).val : ℤ) = _
    rw [finSuccEquivLast_symm_some]
    exact Int.toNat_of_nonneg (P.zeta_nonneg _)

private def noTailNativeProperRows {r : ℕ} (P : Profile r) (hP : P.xi 0 = (w : ℤ)) :
    Fin r ↪ Seat := Function.Embedding.inl.trans (noTailPanelRows P hP)

private def noTailNativeProperCols {r : ℕ} (P : Profile r) (hP : P.xi 0 = (w : ℤ)) :
    Fin r ↪ Seat := Function.Embedding.inl.trans (noTailPanelCols P hP)

private theorem no_tail_native_proper_ranges {U : Diagram} (hU : IsConnectedSkew U)
    (hUw : span U = w) (hP : (cellProfile U).2.xi 0 = (w : ℤ)) (i : Seat) :
    (i ∈ Set.range (noTailNativeProperRows (cellProfile U).2 hP) ↔
      i.val < w ∧ Xw U i.val = 1) ∧
    (i ∈ Set.range (noTailNativeProperCols (cellProfile U).2 hP) ↔
      0 < i.val ∧ Yw U i.val = 1) := by
  let P := (cellProfile U).2
  let r := noTailNativeProperRows P hP
  let c := noTailNativeProperCols P hP
  have hI : (i.val : ℤ) ≤ span U := by rw [hUw]; exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hb := native_beta_words hU (by positivity : (0 : ℤ) ≤ i.val) hI
  have hr (j : Fin (cellProfile U).1) : ((r j).val : ℤ) = P.xi j.succ :=
    (no_tail_native_proper_labels P hP j).1
  have hc (j : Fin (cellProfile U).1) : ((c j).val : ℤ) = P.zeta j.castSucc :=
    (no_tail_native_proper_labels P hP j).2
  constructor
  · constructor
    · rintro ⟨j, hj⟩
      have h := hr j
      rw [hj] at h
      have hd := P.xi_strictAnti (Fin.succ_pos j)
      rw [hP, ← h] at hd
      exact ⟨by exact_mod_cast hd, hb.1.mp (Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, h.symm⟩)⟩
    · rintro ⟨hi, hx⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hb.1.mpr hx)
      revert hj
      refine Fin.cases ?_ (fun j hj => ?_) j
      · intro hj
        change P.xi 0 = (i.val : ℤ) at hj
        rw [hP] at hj
        omega
      · exact ⟨j, Fin.ext (Int.ofNat_inj.mp ((hr j).trans hj))⟩
  · constructor
    · rintro ⟨j, hj⟩
      have h := hc j
      rw [hj] at h
      have hd := P.zeta_strictAnti (Fin.castSucc_lt_last j)
      rw [P.zeta_last, ← h] at hd
      exact ⟨by exact_mod_cast hd,
        hb.2.mp (Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, h.symm⟩)⟩
    · rintro ⟨hi, hy⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hb.2.mpr hy)
      revert hj
      refine Fin.lastCases ?_ (fun j hj => ?_) j
      · intro hj
        change P.zeta (Fin.last _) = (i.val : ℤ) at hj
        rw [P.zeta_last] at hj
        omega
      · exact ⟨j, Fin.ext (Int.ofNat_inj.mp ((hc j).trans hj))⟩

private theorem no_tail_native_proper_low_map {r : ℕ} (P : Profile r) (hP : P.xi 0 = (w : ℤ)) :
    (noTailProperLower P hP).map (noTailLowerEmbedding w) =
      (physicalRawMatrix (w + 1)).submatrix (noTailNativeProperRows P hP) (noTailNativeProperCols P hP) := by
  let a := livePhysicalLowerLetters w
  let e := noTailTopEval w
  let f := noTailLowerEmbedding w
  have hf : e.comp Polynomial.C = f := by
    ext x
    change positiveRawEmbedding (markedCapRawEval w (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap Low PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters w) x)
  apply Matrix.ext
  intro i j
  let x := (noTailNativeProperRows P hP) i
  let y := (noTailNativeProperCols P hP) j
  have hy' := (no_tail_native_proper_labels P hP j).2
  have hy : 0 < y.val := by
    have hd := P.zeta_strictAnti (Fin.castSucc_lt_last j)
    rw [P.zeta_last] at hd
    change (y.val : ℤ) = P.zeta j.castSucc at hy'
    exact_mod_cast (show (0 : ℤ) < y.val by rw [hy']; exact hd)
  have hx := x.isLt
  have hne : x.val - y.val ≠ w := by omega
  change f (Shields.toeplitzLower a (w + 1) x y) = physicalRawMatrix (w + 1) x y
  rw [← no_tail_full_eval w, Matrix.map_apply, ← hf]
  change e (C (Shields.toeplitzLower a (w + 1) x y)) = e (affineHeadRaw w a x y)
  by_cases h : y.val ≤ x.val
  · simp only [Shields.toeplitzLower_apply, affineHeadRaw, ite_eq_left h,
      ite_eq_right hne]
  · simp only [Shields.toeplitzLower_apply, affineHeadRaw, ite_eq_right h, map_zero]

private theorem no_tail_native_const_eval (w : ℕ) :
    (noTailTopEval w).comp Polynomial.C = noTailLowerEmbedding w := by
  ext x
  change positiveRawEmbedding (markedCapRawEval w (Polynomial.C x)) =
    positiveRawEmbedding ((algebraMap (markedCapLowerField w) PhysicalCoframeField) x)
  exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters w) x)

/-- A full live source occurrence has the same proper native regular matrix
for any occurrence location. The remaining coefficient is its entire
border in the true cap gauge. -/
theorem ordinary_no_tail_live_native_regular {N a : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (hw : 0 < w)
    (h : a + (w + 1) ≤ N + 1) (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (hCap : HasPhysicalSquareCutBefore D.diagram (w + 1)) (hVac : NoTailVacant D.diagram w)
    {U : Diagram} (hU : IsConnectedSkew U) (hspan : span U = w) (hP : (cellProfile U).2.xi 0 = (w : ℤ))
    (hWord : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k)
    (α : Low) (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2)
    (hG : noTailLowerGauge D.diagram w α 0 = 1) :
    ∃ V : Mat Low,
      D.Q.submatrix (strideWindow h) (strideWindow h) =
        (noTailNativeRegular (cellProfile U).2 hP (noTailLowerGauge D.diagram w α) hG).map
          (noTailLowerEmbedding w) + (noTailTopEval w (X - C α))⁻¹ • V.map (noTailLowerEmbedding w) := by
  let Q := (cellProfile U).2
  let b := livePhysicalLowerLetters w
  let rows := noTailPanelRows Q hP
  let cols := noTailPanelCols Q hP
  let B := (noTailProperLower Q hP)⁻¹
  let e := noTailTopEval w
  let J := (affineHeadRaw w b).submatrix rows cols
  let β := liveSchurRoot b rows cols B
  let G := toeplitzGaugeUnit (w + 1) hG
  have he : Function.Injective e :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  obtain ⟨hR, hx⟩ := ordinary_no_tail_intrinsic_anchor Q hP hw
  change embeddedNegativeInverse rows cols (J.map e)⁻¹ = noTailIntrinsicInverse Q hP at hR
  change e (X - C β) = noTailPanelMonic Q at hx
  have hb : (Shields.toeplitzLower b (w + 1)).submatrix
      (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1 :=
    Matrix.mul_nonsing_inv _ (no_tail_proper_lower_unit Q hP hw)
  obtain ⟨hr, hc⟩ := no_tail_native_regular_extrema Q hP
  have hh := ordinary_no_tail_affine_border e he b rows cols hr hc B G hb
  dsimp only at hh
  rw [show e.comp Polynomial.C = noTailLowerEmbedding w from no_tail_native_const_eval w, hR, hx, ← hα] at hh
  have hRead := ordinary_no_tail_actual_panel_inverse D hD ha h c₀ c₁ hU hspan hP hWord
  obtain ⟨_, hGauge⟩ := ordinary_no_tail_gauge_lower D (by omega) hCap hVac α
  dsimp only at hGauge hRead
  rw [hGauge, hh] at hRead
  refine ⟨-(noTailBorderParts b rows cols B G).2, ?_⟩
  rw [Matrix.map_neg _ (map_neg _), smul_neg]
  simpa only [noTailNativeRegular, ← sub_eq_add_neg] using hRead

private theorem no_tail_native_zero_original_flags {N : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (i : Fin (N + 1)) (hi : 0 < i.val) :
    let P := (cellProfile D.diagram).2
    (i ∈ Set.range (wholeProperRows P D.top) ↔ Xw D.diagram i.val = 1) ∧
      (i ∈ Set.range (wholeProperCols P D.top) ↔ Yw D.diagram i.val = 1) := by
  intro P
  have hSpan := (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
  have hPos : (0 : ℤ) < i.val := by exact_mod_cast hi
  have hLe : (i.val : ℤ) < span D.diagram := by rw [hSpan]; exact_mod_cast i.isLt
  obtain ⟨hX, hY⟩ := native_beta_words hD hPos.le hLe.le
  constructor
  · rw [← hX]
    constructor
    · rintro ⟨j, rfl⟩
      exact Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, (whole_proper_row_int P D.top j).symm⟩
    · intro hx
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
      revert hj
      refine Fin.cases ?_ (fun j hj => ?_) j
      · intro h
        change P.xi 0 = (i.val : ℤ) at h
        rw [D.top] at h
        have hi' : (i.val : ℤ) < ((N + 1 : ℕ) : ℤ) := by exact_mod_cast i.isLt
        omega
      · exact ⟨j, Fin.ext (Int.ofNat_inj.mp ((whole_proper_row_int P D.top j).trans hj))⟩
  · rw [← hY]
    constructor
    · rintro ⟨j, rfl⟩
      exact Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, (whole_proper_col_int P D.top j).symm⟩
    · intro hy
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
      revert hj
      refine Fin.lastCases ?_ (fun j hj => ?_) j
      · intro h
        change P.zeta (Fin.last _) = (i.val : ℤ) at h
        rw [P.zeta_last] at h
        omega
      · exact ⟨j, Fin.ext (Int.ofNat_inj.mp ((whole_proper_col_int P D.top j).trans hj))⟩

private theorem no_tail_native_zero_original_cut {N a : ℕ} (D : NoTailRead N)
    (h : HasPhysicalSquareCutBefore D.diagram a) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D.diagram).2 D.top i).val)
      (fun i => (wholeProperCols (cellProfile D.diagram).2 D.top i).val) a := by
  let P := (cellProfile D.diagram).2
  let E := profileBetaDiagram P
  intro i
  have hr := SkewCoframeRigidity.Coframe.rowPos_cast E i
  have hc := SkewCoframeRigidity.Coframe.colPos_cast E i
  change (SkewCoframeRigidity.Coframe.rowPos E i : ℤ) =
    wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  change (SkewCoframeRigidity.Coframe.colPos E i : ℤ) =
    wholeProperColFlags P i - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hr hc
  have hr' := Int.ofNat_inj.mp ((whole_proper_row_int P D.top i).trans hr.symm)
  have hc' := Int.ofNat_inj.mp ((whole_proper_col_int P D.top i).trans hc.symm)
  change (wholeProperRows P D.top i).val < a ↔ (wholeProperCols P D.top i).val < a
  rw [hr', hc']
  exact h i

/-- The actual native zero window or true initial cap is exactly the regular
part of its full native mark. Both literal retained lists are identified
before comparing the complete inverses. The actual exterior column zero
is omitted by the whole proper convention. -/
theorem ordinary_no_tail_zero_native_regular {N a : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (hw : 0 < w)
    (h : a + (w + 1) ≤ N + 1) (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (hCap : HasPhysicalSquareCutBefore D.diagram (w + 1)) (hVac : NoTailVacant D.diagram w)
    {U : Diagram} (hU : IsConnectedSkew U) (hspan : span U = w)
    (hP : (cellProfile U).2.xi 0 = (w : ℤ))
    (hWord : ∀ i : Seat, 0 < a + i.val →
      (Xw D.diagram ((a + i.val : ℕ) : ℤ) = 1 ↔ i.val < w ∧ Xw U i.val = 1) ∧
      (Yw D.diagram ((a + i.val : ℕ) : ℤ) = 1 ↔ 0 < i.val ∧ Yw U i.val = 1))
    (α : Low) (hG : noTailLowerGauge D.diagram w α 0 = 1) :
    D.Q.submatrix (strideWindow h) (strideWindow h) =
      (noTailNativeRegular (cellProfile U).2 hP (noTailLowerGauge D.diagram w α) hG).map
        (noTailLowerEmbedding w) := by
  let P := (cellProfile D.diagram).2
  let Q := (cellProfile U).2
  let R := wholeProperRows P D.top
  let C₀ := wholeProperCols P D.top
  let B := wholeProperInverse P
  let g := wholeCreationCoefficients P D.top
  let r := noTailNativeProperRows Q hP
  let c := noTailNativeProperCols Q hP
  let C₁ := noTailProperLower Q hP
  let f := noTailLowerEmbedding w
  let G := toeplitzGaugeUnit (w + 1) hG
  have hg : g 0 = 1 := embedded_creation_coefficient_zero R C₀ B (whole_proper_cols_ne_zero P D.top)
  have hL := no_tail_native_zero_original_cut D c₀
  have hR := no_tail_native_zero_original_cut D c₁
  obtain ⟨hAB, hBA⟩ := whole_proper_inverse_laws P D.top
  obtain ⟨_, rr, cc, BB, _, hBB, hrr, hcc, hRaw⟩ :=
    empty_window_native h R C₀ B hAB hBA hL hR
  have flags (i : Seat) : (i ∈ Set.range rr ↔ i ∈ Set.range r) ∧
      (i ∈ Set.range cc ↔ i ∈ Set.range c) := by
    have hr := no_tail_native_proper_ranges hU hspan hP i
    by_cases hi : 0 < a + i.val
    · have hh := no_tail_native_zero_original_flags D hD (strideWindow h i) hi
      have hx : Xw D.diagram ((strideWindow h i).val : ℤ) =
          Xw D.diagram ((a + i.val : ℕ) : ℤ) := rfl
      have hy : Yw D.diagram ((strideWindow h i).val : ℤ) =
          Yw D.diagram ((a + i.val : ℕ) : ℤ) := rfl
      rw [hx, hy] at hh
      exact ⟨(hrr i).trans (hh.1.trans ((hWord i hi).1.trans hr.1.symm)),
        (hcc i).trans (hh.2.trans ((hWord i hi).2.trans hr.2.symm))⟩
    · have hz : i = 0 := Fin.ext (by change i.val = 0; omega)
      subst i
      have h₀ : strideWindow h (0 : Seat) = 0 := by
        apply Fin.ext
        change a + 0 = 0
        exact Nat.eq_zero_of_not_pos hi
      have hNrow : (0 : Fin (N + 1)) ∉ Set.range R := by
        rintro ⟨k, hk⟩
        have hv := whole_proper_row_int P D.top k
        change ((R k).val : ℤ) = P.xi k.succ at hv
        rw [hk, Fin.val_zero, Nat.cast_zero] at hv
        exact (ne_of_gt (P.xi_pos k.succ)) hv.symm
      have hNcol : (0 : Fin (N + 1)) ∉ Set.range C₀ :=
        fun ⟨k, hk⟩ => whole_proper_cols_ne_zero P D.top k hk
      have hd := hrr 0
      have he := hcc 0
      rw [h₀] at hd he
      have hxr := hr.1.trans (by
        simp only [Fin.val_zero, Nat.cast_zero, Xw_zero, zero_ne_one, and_false] :
          ((0 : Seat).val < w ∧ Xw U ((0 : Seat).val : ℤ) = 1) ↔ False)
      have hxc := hr.2.trans (by simp only [Fin.val_zero, Nat.lt_irrefl, false_and] :
          (0 < (0 : Seat).val ∧ Yw U ((0 : Seat).val : ℤ) = 1) ↔ False)
      exact ⟨((hd.trans (iff_false_intro hNrow)).trans hxr.symm),
        ((he.trans (iff_false_intro hNcol)).trans hxc.symm)⟩
  have hMap : C₁.map f = (physicalRawMatrix (w + 1)).submatrix r c :=
    no_tail_native_proper_low_map Q hP
  have hUnit : IsUnit C₁.det := no_tail_proper_lower_unit Q hP hw
  have hI : (physicalRawMatrix (w + 1)).submatrix r c * C₁⁻¹.map f = 1 := by
    rw [← hMap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hUnit]
    exact Matrix.map_one f f.map_zero f.map_one
  have hs := embedded_inverse_eq_of_flag_ranges rr cc r c (physicalRawMatrix (w + 1)) BB
    (C₁⁻¹.map f) hBB hI (Set.ext fun i => (flags i).1) (Set.ext fun i => (flags i).2)
  obtain ⟨_, hGauge⟩ := ordinary_no_tail_gauge_lower D (by omega) hCap hVac α
  have hm : (noTailNativeRegular Q hP (noTailLowerGauge D.diagram w α) hG).map f =
      normalizedInverse (Units.map f.mapMatrix.toMonoidHom G)
        (embeddedNegativeInverse r c (C₁⁻¹.map f)) := by
    change ((↑G⁻¹ : Mat Low) * embeddedNegativeInverse r c C₁⁻¹ * (↑G : Mat Low)).map f = _
    rw [Matrix.map_mul, Matrix.map_mul, live_cap_embedded_map]
    rfl
  change (normalizedInverse (toeplitzGaugeUnit (N + 1) hg)
    (embeddedNegativeInverse R C₀ B)).submatrix (strideWindow h) (strideWindow h) = _
  rw [ordinary_normalized_window _ h g hg
    (ordinary_raw_cut_of_square_flags R C₀ B hBA _ hL)
    (ordinary_raw_cut_of_square_flags R C₀ B hBA _ hR), hRaw, hs, hm]
  have hh : toeplitzGaugeUnit (w + 1) hg = Units.map f.mapMatrix.toMonoidHom G := hGauge
  exact congrArg (fun R : (Mat CohField)ˣ => normalizedInverse R
    (embeddedNegativeInverse r c (C₁⁻¹.map f))) hh

end SkewRestorationBash
