/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralBandLaurent
import SkewRestorationClock.PrefixSquare
import SkewRestorationClock.PureCellFreeGrid

/-!
# Actual native central diagonals

The high cell is kept closed while its whole-pole output is normalized.
Only then is the central diagonal restricted. At the two ends the original
synchronization identifies the complete retained cap flags in each read.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock

open SkewCoframeRigidity.Coframe (CohField rowPos colPos)
open SkewCoframeRigidity.FixedCap (letterField)
open SkewAreaInduction (profileBetaDiagram profileBetaDiagram_connected physicalCoframe
  cellPhysicalCoframe nativeCut_of_hwd_pred)
open SkewGluing SkewRibbonPeriod

noncomputable section

private theorem native_lower_prefix_action {n p : ℕ}
    (U : Matrix (Fin n) (Fin n) CohField) (hU : U.IsLowerTriangular)
    (x y : Fin n → CohField) (hxy : ∀ j, j.val < p → x j = y j)
    (i : Fin n) (hi : i.val < p) : (U *ᵥ x) i = (U *ᵥ y) i := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < p
  · rw [hxy j hj]
  · have hij : i < j := show i.val < j.val from hi.trans_le (Nat.le_of_not_gt hj)
    rw [hU hij, zero_mul, zero_mul]

private theorem native_lower_toeplitz {n : ℕ} (f : ℕ → CohField) :
    (Shields.toeplitzLower f n).IsLowerTriangular := by
  intro i j hij
  have hi : i.val < j.val := hij
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt hi)]

private theorem native_lower_window {N c d : ℕ} (U : Matrix (Fin N) (Fin N) CohField)
    (hU : U.IsLowerTriangular) (h : c + d ≤ N) :
    (U.submatrix (strideWindow h) (strideWindow h)).IsLowerTriangular := by
  intro i j hij
  apply hU
  change c + i.val < c + j.val
  exact Nat.add_lt_add_left (show i.val < j.val from hij) c

private theorem native_window_own_first_col {N c S : ℕ} (h : c + (S + 1) ≤ N + 1)
    (C : PhysicalCoframeCap N) :
    ((C.gauge : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField).submatrix
      (strideWindow h) (strideWindow h) *ᵥ Pi.single 0 1) = fun i => C.coefficients i.val := by
  rw [Matrix.mulVec_single_one]
  funext i
  change Shields.toeplitzLower C.coefficients (N + 1) (strideWindow h i) (strideWindow h 0) = _
  rw [Shields.toeplitzLower_apply]
  change (if c ≤ c + i.val then C.coefficients (c + i.val - c) else 0) = _
  rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The central diagonal of a full child is the proper native diagonal in
the whole's own local gauge. The whole-pole output is not a hypothesis:
its vanishing on the central coordinates follows from the measured own
first coframe band, with the right tensor input retained throughout. -/
theorem native_central_diagonal_inside_cell {N c S a d : ℕ}
    (h : c + (S + 1) ≤ N + 1) (hw : a + d ≤ S + 1) (ha : 0 < a)
    (C : PhysicalCoframeCap N) (R L : PowerSeries CohField) (χ : CohField)
    (cell : CellBorderWindow (l := a + d) h C.negativeInverse R L χ)
    (hlo : HasPhysicalInverseCut cell.proper a)
    (hown : ∀ j < a + d, C.coefficients j = PowerSeries.coeff j R) :
    let e := strideWindow h ∘ strideWindow hw
    let U := (↑C.gauge⁻¹ : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField)
    let V := (C.gauge : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField)
    C.normalized.submatrix e e =
      U.submatrix e e * cell.proper.submatrix (strideWindow hw) (strideWindow hw) *
        V.submatrix e e := by
  let U := (↑C.gauge⁻¹ : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField)
  let V := (C.gauge : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField)
  let Uc := U.submatrix (strideWindow h) (strideWindow h)
  let Vc := V.submatrix (strideWindow h) (strideWindow h)
  have hV : V.IsLowerTriangular := native_lower_toeplitz C.coefficients
  have hU : U.IsLowerTriangular := native_lower_toeplitz (Shields.recipCoeff C.coefficients)
  let G := regularWindowGauge h C.gauge hV
  have hUV : Uc * Vc = 1 := G.inv_val
  let e₀ : Fin (S + 1) → CohField := Pi.single 0 1
  let x := coframeColumn S R
  have hprefix (j : Fin (S + 1)) (hj : j.val < a + d) : x j = (Vc *ᵥ e₀) j := by
    have hv := congrFun (native_window_own_first_col h C) j
    exact (hown j.val hj).symm.trans hv.symm
  have hzero (i : Fin d) : (Uc *ᵥ x) (strideWindow hw i) = 0 := by
    have hi : (strideWindow hw i).val < a + d := by
      change a + i.val < a + d
      exact Nat.add_lt_add_left i.isLt a
    have hone := native_lower_prefix_action Uc (native_lower_window U hU h) x (Vc *ᵥ e₀)
      hprefix (strideWindow hw i) hi
    rw [hone, Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]
    have hne : strideWindow hw i ≠ 0 := by
      intro he
      have hh := congrArg Fin.val he
      change a + i.val = 0 at hh
      omega
    change (Pi.single (0 : Fin (S + 1)) (1 : CohField) : Fin (S + 1) → CohField)
      (strideWindow hw i) = 0
    simp [hne]
  exact central_block_inside_full_child U C.negativeInverse V h hw cell.proper χ⁻¹ x
    (coframeRow S L) hU hV cell.before cell.after cell.border hlo cell.private_cut hzero

/-- The actual proper inverse is low on its entire earlier output block.
The part of such a row above the private cut is zero; its remaining
entries are those of the actual earlier raw square. -/
theorem native_proper_anchor_lower_rows_low {I : Type*} [Fintype I] [DecidableEq I]
    {S p : ℕ} (rows cols : I ↪ Fin (S + 1)) (B : Matrix I I CohField)
    (hAB : (physicalRawMatrix (S + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (S + 1)).submatrix rows cols = 1)
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) p) :
    ∀ i j : Fin (S + 1), i.val < p → embeddedNegativeInverse rows cols B i j ∈ letterField p := by
  classical
  let A := (physicalRawMatrix (S + 1)).submatrix rows cols
  let r := fun i => (rows i).val
  let J := BeforeCut r p
  let L := letterField p
  let A₀ := A.toSquareBlockProp (fun i => r i < p)
  have hA₀ (i j : J) : A₀ i j ∈ L :=
    raw_short_mem (rows i.val) (cols j.val) ((Nat.sub_le _ _).trans_lt i.property)
  have hU : IsUnit A := ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  have hi := central_two_block_negative_inverse rows cols p hcut hU
  have hb : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
  have hupper := physical_embedded_inverse_has_cut rows cols B p hcut hAB hBA
  intro i j hlow
  by_cases hj : j.val < p
  · by_cases hic : i ∈ Set.range cols
    · obtain ⟨k, rfl⟩ := hic
      by_cases hjr : j ∈ Set.range rows
      · obtain ⟨l, rfl⟩ := hjr
        let x : J := ⟨k, (hcut k).mpr hlow⟩
        let y : J := ⟨l, hj⟩
        have hfirst := congrArg (fun M : Matrix (J ⊕ FromCut r p) (J ⊕ FromCut r p) CohField =>
          M (Sum.inl x) (Sum.inl y)) hi
        change -A⁻¹ k l = -A₀⁻¹ x y at hfirst
        rw [hb] at hfirst
        rw [embedded_entry_at_flags, hfirst]
        exact L.neg_mem (subfield_inverse_entries L A₀ hA₀ x y)
      · rw [embedded_entry_zero rows cols B _ _ (Or.inr hjr)]
        exact L.zero_mem
    · rw [embedded_entry_zero rows cols B _ _ (Or.inl hic)]
      exact L.zero_mem
  · rw [hupper i j hlow (Nat.le_of_not_gt hj)]
    exact L.zero_mem

/-- The occupied first grid has the full affine first band in the true
monic coordinate. The supplied witness is the original placed child
constructed by `actual_placed_cell_border_window`; the proper-low rows
and omission of the selected raw are both produced here. -/
theorem native_occupied_first_band {D : Diagram} {N p S : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (hTop : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hpS : p ≤ S) (h : p + (S + 1) ≤ N + 1)
    (ha : HasPhysicalSquareCutBefore D p) (hb : HasPhysicalSquareCutBefore D (p + (S + 1)))
    (rows cols : (I ⊕ Unit) ↪ Fin (S + 1))
    (hr : rows (Sum.inr ()) = Fin.last S) (hc : cols (Sum.inr ()) = 0)
    (B : Matrix I I CohField)
    (hAB : (physicalRawMatrix (S + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (hBA : B * (physicalRawMatrix (S + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) = 1)
    (hcut : HasSquareCutBefore (fun i => (rows (Sum.inl i)).val)
      (fun i => (cols (Sum.inl i)).val) p)
    (χ : CohField) (hχ0 : χ ≠ 0) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 hTop
    let H := physicalRawMatrix (S + 1)
    let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
    let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
    let R := windowSeries (placedAnchorOutput cols B b)
    let L := windowSeries (fun i => placedAnchorInput rows B v i.rev)
    anchorSchur B b v (H (rows (Sum.inr ())) (cols (Sum.inr ()))) = χ →
    (∃ w : CellBorderWindow (l := p) h C.negativeInverse R L χ,
      w.proper = embeddedNegativeInverse (Function.Embedding.inl.trans rows)
        (Function.Embedding.inl.trans cols) B) →
    CentralFirstBandAffine C p S χ := by
  dsimp only
  intro hχ hw
  obtain ⟨cell, he⟩ := hw
  obtain ⟨⟨γ, hγ, hγeq⟩, hnum⟩ := actual_anchor_laurent_data S (hp.trans_le hpS)
    rows cols hr hc B hAB
  rw [hχ] at hγeq
  apply whole_central_first_band_affine_occupied hTop hp hpS h ha hb χ γ hγeq hγ hχ0
    _ _ cell ?_ hnum
  rw [he]
  exact native_proper_anchor_lower_rows_low _ _ B hAB hBA hcut

/-- Literal complete retained flags of one original end from its synchronized
directed coframe. The native square is applied to two copies of the same
physical prefix, not to a guessed second end. -/
theorem native_directed_prefix_flags_of_sync {D Y : Diagram} {p : ℕ}
    (_hD : IsConnectedSkew D) (_hY : IsConnectedSkew Y) (hp : 0 < p)
    (hcutD : HasPhysicalSquareCutBefore D p) (hcutY : HasPhysicalSquareCutBefore Y p)
    (hs : TruncEq p (cellPhysicalCoframe Y) (cellCoframeBeforeCut D p)) :
    ∀ k < p,
      (k ∈ Set.range (rowPos (profileBetaDiagram (cellProfile D).2)) ↔
        k ∈ Set.range (rowPos (profileBetaDiagram (cellProfile Y).2))) ∧
      (k ∈ Set.range (colPos (profileBetaDiagram (cellProfile D).2)) ↔
        k ∈ Set.range (colPos (profileBetaDiagram (cellProfile Y).2))) := by
  let d := profileBetaDiagram (cellProfile D).2
  let y := profileBetaDiagram (cellProfile Y).2
  let l := p - 1
  have hl : l + 1 = p := by dsimp [l]; omega
  have hd : d.Connected := profileBetaDiagram_connected _
  have hy : y.Connected := profileBetaDiagram_connected _
  have hc : HasSquareCutBefore (rowPos y) (colPos y) (l + 1) := by
    rw [hl]
    exact hcutY
  have hco : TruncEq p (cellPhysicalCoframe D) (cellPhysicalCoframe Y) := fun k hk =>
    (physical_coframe_coeff_eq_before_cut hd hcutD hk).trans (hs k hk).symm
  have hprod : ∀ k < l + 1, (physicalCoframe d * physicalCoframe d).coeff k =
      (physicalCoframe y * physicalCoframe y).coeff k := by
    intro k hk
    exact (TruncEq.mul hco hco) k (hl ▸ hk)
  have hnorm : SkewCoframeRigidity.IsNorm d := (cellProfile D).2.zeta_last
  obtain ⟨_, _, hr⟩ := native_prefix_square hd hd hy hnorm hnorm hc hprod
  intro k hk
  have hx := hr k (hl.symm ▸ hk)
  exact ⟨hx.1, hx.2.1⟩

/-- Both true original ends are literal native prefixes, in their own
directed readings. The second equality uses the synchronized reflected
coframe of the same actual child, not an assumed equal opposite cap. -/
theorem pure_cell_native_both_endpoint_flags {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hd : SkewAreaInduction.HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C)) :
    let p := η.period.toNat
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), cellSchur Y = cellSchur η.E ∧
      (∀ k < p,
        (k ∈ Set.range (rowPos (profileBetaDiagram (cellProfile H).2)) ↔
          k ∈ Set.range (rowPos (profileBetaDiagram (cellProfile Y).2))) ∧
        (k ∈ Set.range (colPos (profileBetaDiagram (cellProfile H).2)) ↔
          k ∈ Set.range (colPos (profileBetaDiagram (cellProfile Y).2)))) ∧
      (∀ k < p,
        (k ∈ Set.range (rowPos (profileBetaDiagram (cellProfile (rotate H)).2)) ↔
          k ∈ Set.range (rowPos (profileBetaDiagram (cellProfile (rotate Y)).2))) ∧
        (k ∈ Set.range (colPos (profileBetaDiagram (cellProfile (rotate H)).2)) ↔
          k ∈ Set.range (colPos (profileBetaDiagram (cellProfile (rotate Y)).2)))) := by
  dsimp only
  let p := η.period.toNat
  have hp : 0 < p := by
    have hc : (p : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    have hh := hη.period_pos
    omega
  obtain ⟨Y, hYm, hYschur, _, _, _, hforward, hback, _, _⟩ :=
    pure_cell_synchronization_of_discrete hη hq hC hC2 hd hne hH hwhole
  have hY := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hYm
  obtain ⟨hspan, hleft, hright⟩ := pure_cell_original_end_heights hη hq hC
    (two_le_span_of_two_le_card hC hC2) hH hwhole
  have hL : HasPhysicalSquareCutBefore H p := nativeCut_of_hwd_pred hH hp hspan hleft
  have hR : HasPhysicalSquareCutBefore (rotate H) p :=
    nativeCut_of_hwd_pred (isConnectedSkew_rotate hH) hp (by rwa [span_rotate]) hright
  have hLY : HasPhysicalSquareCutBefore Y p :=
    (legal_coequal_cell_central_squares hη hq hY hYschur).2
  have hYr := isConnectedSkew_rotate hY
  have hRY : HasPhysicalSquareCutBefore (rotate Y) p :=
    (legal_coequal_cell_central_squares hη hq hYr
      ((SkewGluing.cellSchur_rotate Y).trans hYschur)).2
  exact ⟨Y, hYm, hYschur, native_directed_prefix_flags_of_sync hH hY hp hL hLY hforward,
    native_directed_prefix_flags_of_sync (isConnectedSkew_rotate hH) hYr hp hR hRY hback⟩

end

end SkewRestorationClock
