/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowSourceHg
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowInputs

/-!
# The cap multiplier of the source from its single tensor

The first series of the residue of the occupied head of the source agrees through degree `w`
with the cap multiplier of the source cap, in either reading.  The occupied corner has the value
`-1/chi`, which makes the first series have constant coefficient one.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

local notation "Kphys" => PhysicalCoframeField

/-- A cleared residue at an occupied corner `-1/chi` has corner entry `-1`. -/
theorem cleared_corner_neg_one {w : ℕ} (hw : 0 < w) {α : markedCapLowerField w}
    {Q : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {V : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)}
    (hcl : HasClearedLiveMatrix (markedCapRawEval w) α Q V)
    (hc : (Q.map positiveRawEmbedding) 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹) :
    V 0 (Fin.last w) = -1 := by
  have hinj : Function.Injective (noTailTopEval w) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hχ : noTailTopEval w (X - C α) ≠ 0 := fun h0 =>
    Polynomial.X_sub_C_ne_zero α (hinj (by rw [h0, map_zero]))
  obtain ⟨N, d, hd, hN, hρ⟩ := ordinary_no_tail_cleared_residue_at_original_raw hcl
  have h1 := congrFun (congrFun hN 0) (Fin.last w)
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1
  have hc' : positiveRawEmbedding (Q 0 (Fin.last w)) = -(noTailTopEval w (X - C α))⁻¹ := hc
  rw [hc'] at h1
  have h2 : noTailTopEval w (N 0 (Fin.last w)) = noTailTopEval w (-d) := by
    rw [h1, map_neg]
    field_simp
  have h3 : N 0 (Fin.last w) = -d := hinj h2
  have h4 := congrFun (congrFun hρ 0) (Fin.last w)
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, coe_evalRingHom] at h4
  rw [h3, eval_neg] at h4
  have : d.eval α * (V 0 (Fin.last w) + 1) = 0 := by linear_combination -h4
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hd
  · linear_combination h

set_option maxHeartbeats 800000 in
-- The comparison runs through the exported window data.
/-- **The cap multiplier of the source at an occupied pin**, for a read diagram with its grid
cuts.  TODO-COPIED flag blocks from `ordinary_one_tail_source_live_reference`. -/
theorem sourceHgCore {ω : MarkedInner} {M N : ℕ} {H W : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hcorner : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹)
    (right left : PowerSeries (markedCapLowerField ω.width))
    (hleft : PowerSeries.constantCoeff (left *
      (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width)))
      = 1)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q
      (-coframeTensor ω.width ((↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width))
          * right)
        (left * (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width)))))
    (hWc : IsConnectedSkew W) (hWw : span W = ω.width)
    (hwords : ∀ k : ℕ, k ≤ ω.width →
      Xw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ))
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile W).2)
    (I : OneTailClosedFlags W ω.width) (s : Fin (ω.width + 1))
    (hI : I.OmitsRow (OneTailActualCap.ofCut H ω.width hcap).physicalBoard s) :
    PowerSeries.trunc (ω.width + 1)
      (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width)) =
      PowerSeries.trunc (ω.width + 1) right := by
  have hinj : Function.Injective (noTailTopEval ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hχ : noTailTopEval ω.width (X - C α) ≠ 0 := fun h0 =>
    Polynomial.X_sub_C_ne_zero α (hinj (by rw [h0, map_zero]))
  have hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0 := by
    rw [hcorner]; exact neg_ne_zero.mpr (inv_ne_zero hχ)
  have hG0 := liveCapGaugeResidue_const (OneTailActualCap.ofCut H ω.width hcap) α
  set G : (PowerSeries (markedCapLowerField ω.width))ˣ :=
    liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut H ω.width hcap).no_zero with hG
  have hGi0 : PowerSeries.constantCoeff (↑G⁻¹ : PowerSeries (markedCapLowerField ω.width)) = 1 := by
    have h := congrArg PowerSeries.constantCoeff (Units.inv_mul G)
    rw [map_mul, hG0, mul_one, map_one] at h
    exact h
  have hcorner' := cleared_corner_neg_one hw hcl (by rw [hQ]; exact hcorner)
  have hright : PowerSeries.constantCoeff right = 1 := by
    have h := hcorner'
    simp only [Matrix.neg_apply, coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow,
      Fin.rev_last, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hGi0,
      one_mul] at h
    have h2 : PowerSeries.constantCoeff right * PowerSeries.constantCoeff
        (left * (G : PowerSeries (markedCapLowerField ω.width))) = 1 := by
      rw [map_mul]; linear_combination -h
    rw [map_mul] at h2 hleft
    rw [hleft, mul_one] at h2
    exact h2
  have hm : (OneTailActualCap.ofCut H ω.width hcap).rows.map Fin.valEmbedding ⊆
      insert ω.width (SkewCoframeRigidity.Coframe.rowSet (profileBetaDiagram (cellProfile W).2)) := by
    rw [← I.full_row_labels hWc hWw,
      show (OneTailActualCap.ofCut H ω.width hcap).rows = I.rows.erase s from hI.2.1]
    intro x hx
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨i, Finset.mem_of_mem_erase hi, he⟩
  have hc : SkewCoframeRigidity.Coframe.colSet (profileBetaDiagram (cellProfile W).2) ⊆
      (OneTailActualCap.ofCut H ω.width hcap).cols.map Fin.valEmbedding := by
    rw [← I.proper_column_labels,
      show (OneTailActualCap.ofCut H ω.width hcap).cols = I.cols.erase 0 from hI.2.2]
  obtain ⟨V, Rs, q, hVc, hVw, hRs, hq0, htr, hVwords⟩ :=
    windowRightRealizedCore hw hwp hH hNH hN cH hcap α hj hjM hlive Q hQ right left hright hleft hcl
  have hVW : cellPhysicalCoframe V = cellPhysicalCoframe W :=
    cellPhysicalCoframe_eq_of_words V W hVc hWc hVw hWw (fun k hk => by
      obtain ⟨h1, h2⟩ := hVwords k hk
      obtain ⟨h3, h4⟩ := hwords k hk
      exact ⟨h1.symm.trans h3, h2.symm.trans h4⟩)
  have hp0 := ordinary_one_tail_source_center_at_live_root (OneTailActualCap.ofCut H ω.width hcap)
    hWc hWw α (ordinary_one_tail_physical_root (cellProfile W).2 α hα) hm hc
  rw [htr]
  apply Polynomial.ext
  intro n
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  by_cases hn : n < ω.width + 1
  · rw [if_pos hn, if_pos hn]
    apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
    have h1 := hp0 ⟨n, hn⟩
    have h2 := hRs ⟨n, hn⟩
    rw [hVW] at h2
    exact h1.trans h2.symm
  · rw [if_neg hn, if_neg hn]

/-- **The cap multiplier of the source from its single tensor**, forward reading. -/
theorem source_hg_of_single_tensor {ω : MarkedInner} {D W : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hNF : span (ω.compose D) = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width}
    {g : Bool → (PowerSeries (markedCapLowerField ω.width))ˣ}
    {hJ : j * ω.period.toNat + (ω.width + 1) ≤ N + 1}
    (S : OneTailSingleTensor α g
      (oneTailOriginalRead (ω.compose D) (hω.1.isConnectedSkew_compose hD) hNF)
      ω.period.toNat j hJ false)
    (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (ω.compose D) (ω.width + 1))
    (hg : g false = liveCapGaugeResidue α (OneTailActualCap.ofCut (ω.compose D) ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut (ω.compose D) ω.width hcap).no_zero)
    (hWc : IsConnectedSkew W) (hWw : span W = ω.width)
    (hwords : ∀ k : ℕ, k ≤ ω.width →
      Xw (ω.compose D) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw (ω.compose D) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ))
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile W).2)
    (I : OneTailClosedFlags W ω.width) (s : Fin (ω.width + 1))
    (hI' : I.OmitsRow (OneTailActualCap.ofCut (ω.compose D) ω.width hcap).physicalBoard s) :
    PowerSeries.trunc (ω.width + 1) (g false : PowerSeries (markedCapLowerField ω.width)) =
      PowerSeries.trunc (ω.width + 1) S.right := by
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  have hl := S.live
  have hi := S.input_one
  rw [hg] at hl hi ⊢
  exact sourceHgCore (H := ω.compose D) (W := W) hw hwp hF (hNF) hN cf hcap α hj hjM (S.head false)
    (S.maps_to_original false) S.corners.1 S.right S.left hi hl hWc hWw hwords hα I s hI'

/-- The cap multiplier of the source from its single tensor, turned reading. -/
theorem source_hg_of_single_tensor_turned {ω : MarkedInner} {D W : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hNF : span (ω.compose D) = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width}
    {g : Bool → (PowerSeries (markedCapLowerField ω.width))ˣ}
    {hJ : j * ω.period.toNat + (ω.width + 1) ≤ N + 1}
    (S : OneTailSingleTensor α g
      (oneTailOriginalRead (ω.compose D) (hω.1.isConnectedSkew_compose hD) hNF)
      ω.period.toNat j hJ true)
    (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (rotate (ω.compose D)) (ω.width + 1))
    (hg : g true = liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate (ω.compose D)) ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut (rotate (ω.compose D)) ω.width hcap).no_zero)
    (hWc : IsConnectedSkew W) (hWw : span W = ω.width)
    (hwords : ∀ k : ℕ, k ≤ ω.width →
      Xw (rotate (ω.compose D)) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw (rotate (ω.compose D)) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ))
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile W).2)
    (I : OneTailClosedFlags W ω.width) (s : Fin (ω.width + 1))
    (hI' : I.OmitsRow (OneTailActualCap.ofCut (rotate (ω.compose D)) ω.width hcap).physicalBoard s) :
    PowerSeries.trunc (ω.width + 1) (g true : PowerSeries (markedCapLowerField ω.width)) =
      PowerSeries.trunc (ω.width + 1) S.right := by
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  have hl := S.live
  have hi := S.input_one
  rw [hg] at hl hi ⊢
  exact sourceHgCore (H := rotate (ω.compose D)) (W := W) hw hwp (isConnectedSkew_rotate hF) (span_rotate.trans hNF) hN cfr hcap α hj hjM (S.head true)
    (S.maps_to_original true) S.corners.1 S.right S.left hi hl hWc hWw hwords hα I s hI'

end SkewRestorationBash
