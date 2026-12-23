/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsZeroEnds

/-!
# The complete lower-field weak marked window

After the original zero-head observation excludes both endpoint flags,
no entry of the actual retained raw window uses the selected top raw.
The existing proper-end support argument applies to this weak square,
including components and unit flags of any original rank.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Mat" K => Matrix (Fin (w + 1)) (Fin (w + 1)) K

private def no_tail_extend_flag {I S : Type*} (f : I ↪ S) (s : S)
    (hs : s ∉ Set.range f) : I ⊕ Unit ↪ S where
  toFun := Sum.elim f (fun _ => s)
  inj' := by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (f.injective h)
      | inr j => exact (hs ⟨i, h⟩).elim
    | inr i =>
      cases j with
      | inl j => exact (hs ⟨j, h.symm⟩).elim
      | inr j => exact congrArg Sum.inr (Subsingleton.elim i j)

/-- An actual column/row omission in the original closed words excludes that
physical flag from the retained whole board. The coordinate is in the proper
window, not at the removed whole terminal row. -/
theorem ordinary_no_tail_omit_whole_flags {N : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (x : Fin (N + 1)) :
    (Xw D.diagram x.val = 0 → x ∉ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top)) ∧
    (Yw D.diagram x.val = 0 → x ∉ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top)) := by
  let P := (cellProfile D.diagram).2
  have hs : (span D.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
  have hx : (x.val : ℤ) ≤ span D.diagram := by rw [hs]; exact_mod_cast x.isLt.le
  have hw := native_beta_words hD (by positivity : (0 : ℤ) ≤ x.val) hx
  constructor
  · intro h0 he
    obtain ⟨i, hi⟩ := he
    have h := (whole_proper_row_int P D.top i)
    change ((wholeProperRows P D.top i).val : ℤ) = P.xi i.succ at h
    rw [hi] at h
    have hm : (x.val : ℤ) ∈ SkewRibbonPeriod.betaX D.diagram :=
      Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, h.symm⟩
    have hz := hw.1.mp hm
    rw [h0] at hz
    norm_num at hz
  · intro h0 he
    obtain ⟨i, hi⟩ := he
    have h := (whole_proper_col_int P D.top i)
    change ((wholeProperCols P D.top i).val : ℤ) = P.zeta i.castSucc at h
    rw [hi] at h
    have hm : (x.val : ℤ) ∈ SkewRibbonPeriod.betaY D.diagram :=
      Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, h.symm⟩
    have hz := hw.2.mp hm
    rw [h0] at hz
    norm_num at hz

private theorem no_tail_weak_flags_cut {N a : ℕ} (D : NoTailRead N)
    (h : HasPhysicalSquareCutBefore D.diagram a) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D.diagram).2 D.top i).val)
      (fun i => (wholeProperCols (cellProfile D.diagram).2 D.top i).val) a := by
  let P := (cellProfile D.diagram).2
  let E := profileBetaDiagram P
  intro i
  have hr := rowPos_cast E i
  have hc := colPos_cast E i
  change (rowPos E i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  change (colPos E i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hr hc
  have hR : (wholeProperRows P D.top i).val = rowPos E i :=
    Int.ofNat_inj.mp ((whole_proper_row_int P D.top i).trans hr.symm)
  have hC : (wholeProperCols P D.top i).val = colPos E i :=
    Int.ofNat_inj.mp ((whole_proper_col_int P D.top i).trans hc.symm)
  change (wholeProperRows P D.top i).val < a ↔ (wholeProperCols P D.top i).val < a
  rw [hR, hC]
  exact h i

private theorem no_tail_weak_entry_map (i j : Fin (w + 1)) (hj : j ≠ 0) :
    noTailLowerEmbedding w (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1) i j) =
      physicalRawMatrix (w + 1) i j := by
  have het : (noTailTopEval w).comp Polynomial.C = noTailLowerEmbedding w := by
    ext x
    change positiveRawEmbedding (markedCapRawEval w (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap Low PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters w) x)
  rw [← no_tail_full_eval w, Matrix.map_apply, ← het]
  change noTailTopEval w (C (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1) i j)) =
    noTailTopEval w (affineHeadRaw w (livePhysicalLowerLetters w) i j)
  have hj' : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
  have hi := i.isLt
  have hne : i.val - j.val ≠ w := by omega
  by_cases h : j.val ≤ i.val
  · simp only [Shields.toeplitzLower_apply, affineHeadRaw,
      ite_eq_left h, ite_eq_right hne]
  · simp only [Shields.toeplitzLower_apply, affineHeadRaw,
      ite_eq_right h, map_zero]

/-- A zero original window with both true extreme flags absent has its
entire actual normalized inverse over the lower field. Its first row and
last column vanish in the original moving gauge. -/
theorem ordinary_no_tail_weak_regular_window {N a : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram)
    (h : a + (w + 1) ≤ N + 1) (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (hCap : HasPhysicalSquareCutBefore D.diagram (w + 1)) (hVac : NoTailVacant D.diagram w)
    (hY : 0 < a → Yw D.diagram (a : ℤ) = 0) (hX : Xw D.diagram ((a + w : ℕ) : ℤ) = 0)
    (α : Low) :
    ∃ C₀ : Mat Low, D.Q.submatrix (strideWindow h) (strideWindow h) = C₀.map (noTailLowerEmbedding w) ∧
      (∀ j, C₀ 0 j = 0) ∧ ∀ i, C₀ i (Fin.last w) = 0 := by
  classical
  let P := (cellProfile D.diagram).2
  let r := wholeProperRows P D.top
  let c := wholeProperCols P D.top
  let A := wholeProperInverse P
  let g := wholeCreationCoefficients P D.top
  have hg : g 0 = 1 := embedded_creation_coefficient_zero r c A (whole_proper_cols_ne_zero P D.top)
  obtain ⟨hAB, hBA⟩ := whole_proper_inverse_laws P D.top
  have hL := no_tail_weak_flags_cut D c₀
  have hR := no_tail_weak_flags_cut D c₁
  obtain ⟨s, rows, cols, B, hRB, hBR, hrows, hcols, hRaw⟩ :=
    empty_window_native h r c A hAB hBA hL hR
  have hC₀ : (0 : Fin (w + 1)) ∉ Set.range cols := by
    intro hc
    have he : (strideWindow h (0 : Fin (w + 1))).val = a := by
      change a + 0 = a
      exact Nat.add_zero a
    by_cases ha : 0 < a
    · have hm := (ordinary_no_tail_omit_whole_flags D hD (strideWindow h 0)).2
      have hy : Yw D.diagram ((strideWindow h (0 : Fin (w + 1))).val : ℤ) = 0 := by
        rw [he]
        exact hY ha
      exact hm hy ((hcols 0).mp hc)
    · have hz : strideWindow h (0 : Fin (w + 1)) = 0 :=
        Fin.ext (he.trans (Nat.eq_zero_of_not_pos ha))
      obtain ⟨k, hk⟩ := (hcols 0).mp hc
      exact whole_proper_cols_ne_zero P D.top k (hk.trans hz)
  have hR₀ : Fin.last w ∉ Set.range rows := by
    intro hr
    have hm := (ordinary_no_tail_omit_whole_flags D hD (strideWindow h (Fin.last w))).1
    exact hm hX ((hrows (Fin.last w)).mp hr)
  let lo := Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)
  let C₁ := lo.submatrix rows cols
  let f := noTailLowerEmbedding w
  have hEq : C₁.map f = (physicalRawMatrix (w + 1)).submatrix rows cols := by
    ext i j
    exact no_tail_weak_entry_map (rows i) (cols j) (fun hj => hC₀ ⟨j, hj⟩)
  have hUnit : IsUnit C₁.det := by
    rw [isUnit_iff_ne_zero]
    intro hz
    apply (isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_left_inverse hBR))
    rw [← hEq, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hz, map_zero]
  have hInv : C₁⁻¹.map f = B := by
    rw [← SkewRibbonRecognition.Comparison.map_nonsing_inv_of_isUnit f C₁ hUnit, hEq]
    exact Matrix.inv_eq_left_inv hBR
  obtain ⟨hc, hGauge⟩ := ordinary_no_tail_gauge_lower D (by omega) hCap hVac α
  let z := noTailLowerGauge D.diagram w α
  let G := toeplitzGaugeUnit (w + 1) hc
  let P₀ := embeddedNegativeInverse rows cols C₁⁻¹
  let Q₀ := normalizedInverse G P₀
  have hLift : Q₀.map f = normalizedInverse (Units.map f.mapMatrix.toMonoidHom G)
      (embeddedNegativeInverse rows cols B) := by
    change (((↑G⁻¹ : Mat Low) * P₀ * (↑G : Mat Low)) : Mat Low).map f =
      (↑(Units.map f.mapMatrix.toMonoidHom G)⁻¹ : Mat CohField) *
        embeddedNegativeInverse rows cols B * (↑(Units.map f.mapMatrix.toMonoidHom G) : Mat CohField)
    rw [Matrix.map_mul, Matrix.map_mul, live_cap_embedded_map, hInv]
    rfl
  have hRead : D.Q.submatrix (strideWindow h) (strideWindow h) = Q₀.map f := by
    change (normalizedInverse (toeplitzGaugeUnit (N + 1) hg)
      (embeddedNegativeInverse r c A)).submatrix (strideWindow h) (strideWindow h) = _
    rw [ordinary_normalized_window _ h g hg
      (ordinary_raw_cut_of_square_flags r c A hBA _ hL)
      (ordinary_raw_cut_of_square_flags r c A hBA _ hR), hRaw, hLift]
    exact congrArg (fun G : (Mat CohField)ˣ => normalizedInverse G
      (embeddedNegativeInverse rows cols B)) hGauge
  let R := no_tail_extend_flag rows (Fin.last w) hR₀
  let C₂ := no_tail_extend_flag cols 0 hC₀
  have hEnds := ordinary_no_tail_regular_ends (livePhysicalLowerLetters w) z hc R C₂ C₁⁻¹ rfl rfl
  exact ⟨Q₀, hRead, hEnds.1, hEnds.2.1⟩

end SkewRestorationBash
