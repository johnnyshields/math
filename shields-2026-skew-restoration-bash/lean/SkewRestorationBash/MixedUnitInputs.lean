/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedUnitBirth
import SkewRestorationBash.MixedUnitCapCount
import SkewRestorationBash.MixedUnitPairCount
import SkewRestorationBash.MixedUnitCapHead
import SkewRestorationBash.Exit.MixedAllLiveExclusion

/-!
# The chart inputs of the offset-zero exclusion

`mixed_unit_excluded_of_data_cap` proves `MixedUnitExcluded` from five facts about the chart.  Four
of them are derived here, and one remains open:

* **`hlink`, derived.**  The stride link at index zero is `connection_stride_of_bands` at offset
  zero (`mixed_unit_stride_link_of_bands`: the first-row connection difference at every interior
  stride is the first-row entry `(Z - Z')_{0,0}` of the band decomposition, whatever the rank of the
  caps).  With the band decomposition of the all-live mate that entry is the unit coordinate of the
  cap log-gradient (`mixed_all_live_gradient_link`): `mixed_all_live_unit_hlink`.
* **`hr`, derived.**  The cap totals of the unit starts of the mate and of the source agree:
  `unit_cap_count_sum_eq`, with the grid cuts of the chart.
* **`hL`, derived.**  The window data of the unit starts of the two source readings: the reflection
  of the first private windows (`unit_priv_of_grid`, from the translation of the unit pattern
  through the periodic words of the source) and the two head relations of the unit starts
  (`unit_cap_head_relation_of_grid`), assembled by `unit_source_lists_of_grid`.
* **`hPair`, derived from `hL`.**  The cap totals at the precisions `w + 1` and `p` give the equal
  private totals of the two readings of the mate and of the source, the last private window of a
  reading is the first of the other, and the two private counts of the source agree by the
  reflection `hL.priv`: `unit_pair_count_eq`.
* **`hDiag`, open.**  The diagonal increments of adjacent private windows are the increments of
  the scalar-unit occupancy: the positive private components are stationary on the diagonal.

`mixed_unit_excluded_of_chart` is `mixed_unit_excluded_of_data_cap` at the cap log-gradient of an
all-live chart, with `hlink`, `hr`, `hL` and `hPair` discharged, and
`mixed_all_live_unit_excluded_of_inputs` assembles `MixedAllLiveUnitExcluded` from the band
decomposition and `MixedAllLiveUnitDiagonal`, the one open fact stated over the charts.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The stride link at offset `0`, rank-free. -/
theorem mixed_unit_stride_link_of_bands {N p w M : ℕ} (D D' : NoTailRead N)
    (Z Z' Ucor : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (e : ℕ → CohField)
    (hfit : ∀ k, 0 < k → k < M → k * p + (w + 1) ≤ N + 1)
    (hcut : ∀ k, 0 < k → k < M →
      HasPhysicalSquareCutBefore D.diagram (k * p + w + 1) ∧
        HasPhysicalSquareCutBefore D'.diagram (k * p + w + 1))
    (hband : ∀ k, 0 < k → k < M →
      oneTailBand D p w k = Z - e k • Ucor + X k ∧ oneTailBand D' p w k = Z' - e k • Ucor - X k)
    (hup : ∀ j ≤ M, ∀ x y : Fin (w + 1), x ≤ y → X j x y = 0)
    {d0 : CohField} (h0 : (Z - Z') 0 0 = d0) :
    ∀ k, 0 < k → k < M →
      noTailConnection D (k * p) 0 0 - noTailConnection D' (k * p) 0 0 = d0 := by
  intro k hk hkM
  have h := connection_stride_of_bands D D' Z Z' Ucor X e hfit hcut hband hup k hk hkM 0
  rw [h]
  simp only [Nat.zero_le, dite_true]
  exact h0


/-- **The stride link at offset `0` for the all-live mate.**  With the band decomposition of the
all-live mate, the first-row connection difference at every interior stride is the unit coordinate
of the cap log-gradient. -/
theorem mixed_all_live_unit_hlink {H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hM3 : 3 ≤ span χ.D)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    {Z Z' A U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField}
    {X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField}
    (hU : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → U a b = 0)
    (hA : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0)
    (h0f : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0 = Z - A)
    (hj : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
          Z - (1 : CohField) • U + X k ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
          Z' - (1 : CohField) • U - X k)
    (hX : ∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0) :
    ∀ k, 0 < k → k < span χ.D →
      noTailConnection (oneTailOriginalRead H hH hNH false) (k * χ.ω.period.toNat) 0 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (k * χ.ω.period.toNat) 0 0 =
        capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard
          ⟨0, by omega⟩ := by
  classical
  obtain ⟨hM, hw0, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hFTop := cells_top_of_span hF hNF
  obtain ⟨hstat, -, hupper⟩ :=
    mixedAllLiveBands_of_data hχ hW hc hI hph hF hNF hH hs hNH hAL hM3 hU hA h0f hj hX
  have hfit : ∀ k, 0 < k → k < span χ.D →
      k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro k hk hkM
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hcut : ∀ k, 0 < k → k < span χ.D →
      HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH false).diagram
          (k * χ.ω.period.toNat + χ.ω.width + 1) ∧
        HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram
          (k * χ.ω.period.toNat + χ.ω.width + 1) := fun k hk hkM => ⟨cH.2 k hkM, cHr.2 k hkM⟩
  have hg := mixed_all_live_gradient_link hχ hW hc hI hph hF hNF hFTop hH hs hNH hAL (by omega)
    hstat hupper hd₀ hd₁ ⟨0, by omega⟩
  have hZ : (Z - Z') 0 ⟨0, by omega⟩ =
      capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard ⟨0, by omega⟩ := by
    rw [← hg, (hj 1 one_pos (by omega)).1, (hj 1 one_pos (by omega)).2]
    simp only [Matrix.sub_apply, Matrix.add_apply, one_smul]
    rw [hX 1 (by omega) 0 ⟨0, by omega⟩ (Fin.zero_le _)]
    ring
  exact mixed_unit_stride_link_of_bands (p := χ.ω.period.toNat) (w := χ.ω.width)
    (M := span χ.D) (oneTailOriginalRead H hH hNH false) (oneTailOriginalRead H hH hNH true)
    Z Z' U X (fun _ => (1 : CohField)) hfit hcut hj hX hZ


/-- **The open chart fact of the offset-zero exclusion on the all-live shape.**  For every all-live
chart, mate and band cut, the diagonal increments of adjacent private windows are the increments of
the scalar-unit occupancy (`hDiag`): the positive private components are stationary on the
diagonal.  **Not proved.** -/
def MixedAllLiveUnitDiagonal : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (_hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hM3 : 3 ≤ span χ.D)
    (_hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (_hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
    ∀ j, j + 1 < span χ.D → ∀ i : Fin (χ.ω.period.toNat - χ.ω.width - 1),
      (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.width + 1 + (j + 1) * χ.ω.period.toNat) (χ.ω.period.toNat - χ.ω.width - 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.width + 1 + j * χ.ω.period.toNat) (χ.ω.period.toNat - χ.ω.width - 1)) i i =
        ((privateSelectedIncrement (unitSeat H χ.ω.period.toNat χ.ω.width) j i : ℤ) :
          CohField)

/-- **The offset-zero exclusion on a chart, from the band decomposition and the diagonal
stationarity.**  `mixed_unit_excluded_of_data_cap` at the cap log-gradient of the all-live mate, with
the stride link, the cap totals, the window data of the source and the paired private count
derived. -/
theorem mixed_unit_excluded_of_chart {H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hM3 : 3 ≤ span χ.D)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    {Z Z' A U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField}
    {X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField}
    (hU : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → U a b = 0)
    (hA : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0)
    (h0f : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0 = Z - A)
    (hj : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
          Z - (1 : CohField) • U + X k ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
          Z' - (1 : CohField) • U - X k)
    (hX : ∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0)
    (hDiag : ∀ j, j + 1 < span χ.D → ∀ i : Fin (χ.ω.period.toNat - χ.ω.width - 1),
      (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.width + 1 + (j + 1) * χ.ω.period.toNat) (χ.ω.period.toNat - χ.ω.width - 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.width + 1 + j * χ.ω.period.toNat) (χ.ω.period.toNat - χ.ω.width - 1)) i i =
        ((privateSelectedIncrement (unitSeat H χ.ω.period.toNat χ.ω.width) j i : ℤ) :
          CohField))
    :
    MixedUnitExcluded χ.ω χ.D H hH hNH
      (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q) := by
  classical
  obtain ⟨hM, hw0, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcFr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  have hwN : χ.ω.width ≤ N := by
    have : 1 ≤ span χ.D * χ.ω.period.toNat := Nat.mul_pos (by omega) (by omega)
    omega
  have hr := unit_cap_count_sum_eq hF hH hs.symm hwN hNF hNH hd₀ hcF hd₁ hcFr
  have hgrid := balanced_grid_data_of_mixed_chart hχ hW hc hI hph hH hs hNF hNH
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hL := unit_source_lists_of_grid hgrid.toOrdinarySourceGrid hF
    (unit_cap_head_relation_of_grid hω hχ.1.1 hgrid.toOrdinarySourceGrid hF)
  have hPair := unit_pair_count_eq hF hH hs.symm hNF hNH hN hwp hM cF cFr cH cHr
    (unit_priv_len_rotate hL)
  exact mixed_unit_excluded_of_data_cap hH hNH hd₀ hd₁ _ (fun q => rfl) hF hs hgrid
    (mixed_all_live_unit_hlink hχ hW hc hI hph hF hNF hH hs hNH hAL hM3 hd₀ hd₁ hU hA h0f hj hX)
    hDiag hL hr hPair

/-- **The unit exclusion on the all-live shape, from the band decomposition and the diagonal
stationarity.** -/
theorem mixed_all_live_unit_excluded_of_inputs (hD : MixedAllLiveDecomposition)
    (hin : MixedAllLiveUnitDiagonal) : MixedAllLiveUnitExcluded := by
  intro H χ N hχ hW hc hI s t hph hF hNF hH hs hNH hAL hM3 hd₀ hd₁
  obtain ⟨Z, Z', A, A', U, X, hU, hA, -, h0f, -, hj, hX⟩ :=
    hD hχ hW hc hI hph hF hNF hH hs hNH hAL hM3
  exact mixed_unit_excluded_of_chart hχ hW hc hI hph hF hNF hH hs hNH hAL hM3 hd₀ hd₁ hU hA h0f
    hj hX (hin hχ hW hc hI hph hF hNF hH hs hNH hAL hM3 hd₀ hd₁)

end SkewRestorationBash
