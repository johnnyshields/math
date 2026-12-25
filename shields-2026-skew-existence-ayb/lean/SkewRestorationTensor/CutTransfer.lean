/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CutTransfer.lean (cited tensor)
import SkewRestorationClock.Words.ChartInner
import SkewRestorationTensor.ComponentCorner
import SkewRestorationTensor.PrefixProjection

/-!
# Paired cuts transfer between Schur mates

The cut transfer in `subsec:proper`: a longest disputed upper crossing is a genuine positive
component corner. Two such reciprocal monics of the same span cannot cancel in the common sum.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
open scoped Matrix

/-- The local terminal-corner law holds for every actual profile. -/
theorem proper_component_corner_law {n : ℕ} (P : Profile n) : ComponentCornerLaw P := by
  intro a b ha hab hb hleft hright hpos
  have hs : span P.cells = Prof.span P := by simpa [Prof.span] using
    (congrArg Int.toNat P.span_cells)
  have hword : ClosedWord (Prof.span P) (wordX P.cells) (wordY P.cells) :=
    hs ▸ closedWord_wordX_wordY P.isConnectedSkew_cells
  obtain ⟨B, hB, hspan, hwords⟩ := exists_diagram_of_positive_component hword ha hab hb
    hleft hright hpos
  exact proper_interval_terminal_corner P ha hab.le hb hleft hright B hB hspan hwords

/-- Absence of an upper crossing in the actual proper projection detects a height-one cut. -/
theorem height_one_of_no_proper_crossings {n p : ℕ} (P : Profile n) (hp : p < Prof.span P)
    (hzero : ∀ r c : Fin (Prof.span P + 1), (r : ℕ) ≤ p → p < (c : ℕ) →
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries r c = 0) :
    heightB P.cells p = 1 := by
  let m := Prof.span P
  have hs : span P.cells = m := by
    simpa [m, Prof.span] using congrArg Int.toNat P.span_cells
  have hword : ClosedWord m (wordX P.cells) (wordY P.cells) :=
    hs ▸ closedWord_wordX_wordY P.isConnectedSkew_cells
  by_contra hne
  have hp0 : 0 < p := by
    by_contra! h
    have he : p = 0 := by omega
    rw [he] at hne
    exact hne hword.height_first
  have hp1 : p + 1 < m := by
    by_contra! h
    have he : p = m - 1 := by omega
    rw [he] at hne
    exact hne hword.height_pred
  let r : Fin (m + 1) := ⟨p, by omega⟩
  let c : Fin (m + 1) := ⟨p + 1, by omega⟩
  have nocut (k : ℕ) (hkr : (r : ℕ) ≤ k) (hkc : k < (c : ℕ)) : heightB P.cells k ≠ 1 := by
    change p ≤ k at hkr
    change k < p + 1 at hkc
    have he : k = p := by omega
    exact he.symm ▸ hne
  obtain ⟨a, b, ha, har, hcb, hb, hleft, hright, hpos, _⟩ :=
    enclosed_positive_component P (r := r) (c := c) hp0 (by change p < p + 1; omega) hp1 nocut
  let i : Fin (m + 1) := ⟨a, by omega⟩
  let j : Fin (m + 1) := ⟨b, by omega⟩
  have hi : (i : ℕ) ≤ p := har
  have hj : p < (j : ℕ) := by change p < b; change p + 1 ≤ b at hcb; omega
  have hij : i < j := Fin.lt_def.mpr (by omega)
  have hcorner := proper_component_corner_law P i j ha hij hb hleft hright hpos
  obtain ⟨_, Q, _, hval⟩ := hcorner
  have hχ := Prof.borderChi_properPaddedInverse_ne_zero Q
  rw [borderChi_eq_coeff] at hχ
  have he := proper_inverse_eq_projection_at_maximal_crossing P hi hj
    (fun r' c' hr' hc' _ => hzero r' c' hr' hc')
  exact (inv_ne_zero hχ) (hval.symm.trans (he.trans (hzero i j hi hj)))

/-- Transport the proper projection to a common finite board. -/
noncomputable def properProjectionAt {n m : ℕ} (P : Profile n) (h : Prof.span P = m) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField :=
  h ▸ projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries

private theorem properProjectionAt_eq {n m : ℕ} (P : Profile n) (h : Prof.span P = m) :
    properProjectionAt P h = projOp m (h ▸ Prof.properPaddedInverse P) jtSeries := by
  cases h
  rfl

private theorem crossing_zero_at_of_height {n m p : ℕ} (P : Profile n) (hm : Prof.span P = m)
    (hp : p < m) (hcut : heightB P.cells p = 1) (r c : Fin (m + 1))
    (hr : (r : ℕ) ≤ p) (hc : p < (c : ℕ)) : properProjectionAt P hm r c = 0 := by
  cases hm
  exact proper_proj_crossing_zero P hp hcut hr hc

private theorem height_of_crossing_zero_at {n m p : ℕ} (P : Profile n) (hm : Prof.span P = m)
    (hp : p < m) (hz : ∀ r c : Fin (m + 1), (r : ℕ) ≤ p → p < (c : ℕ) →
      properProjectionAt P hm r c = 0) : heightB P.cells p = 1 := by
  cases hm
  exact height_one_of_no_proper_crossings P hp hz

private theorem corner_at_of_maximal {n m p : ℕ} (P : Profile n) (hm : Prof.span P = m)
    {r c : Fin (m + 1)} (hr : (r : ℕ) ≤ p) (hc : p < (c : ℕ))
    (hne : properProjectionAt P hm r c ≠ 0)
    (far : ∀ i j : Fin (m + 1), (i : ℕ) ≤ p → p < (j : ℕ) →
      (c : ℕ) - r < (j : ℕ) - i → properProjectionAt P hm i j = 0) :
    IsTerminalCorner ((c : ℕ) - r) (properProjectionAt P hm r c) := by
  cases hm
  exact proper_projection_corner_of_component_law (proper_component_corner_law P) hr hc hne far

/-- A cut in both readings transfers to both readings of every Schur-equivalent profile. -/
theorem paired_cut_transfer {n n' p : ℕ} (P : Profile n) (Q : Profile n')
    (hS : P.schur = Q.schur) (hp : p < Prof.span P)
    (hP : heightB P.cells p = 1) (hP' : heightB P.rotate.cells p = 1) :
    heightB Q.cells p = 1 ∧ heightB Q.rotate.cells p = 1 := by
  let m := Prof.span P
  have hPsize : Prof.span P.rotate = m := operator_span_rotate P
  have hQsize : Prof.span Q = m := (operator_span_eq_of_schur_eq P Q hS).symm
  have hQ'size : Prof.span Q.rotate = m := (operator_span_rotate Q).trans hQsize
  let A := properProjectionAt Q hQsize
  let B := properProjectionAt Q.rotate hQ'size
  have equate : properProjectionAt P rfl + properProjectionAt P.rotate hPsize = A + B := by
    simpa only [A, B, properProjectionAt_eq] using (schur_eq_actual_paired_proper P Q hS).2
  have pair (r c : Fin (m + 1)) (hr : (r : ℕ) ≤ p) (hc : p < (c : ℕ)) : A r c + B r c = 0 := by
    have he := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField => M r c)
      equate.symm
    rw [Matrix.add_apply, Matrix.add_apply, crossing_zero_at_of_height P rfl hp hP r c hr hc,
      crossing_zero_at_of_height P.rotate hPsize hp hP' r c hr hc, add_zero] at he
    exact he
  have hzeros := upper_crossings_zero_of_terminal_corners A B pair (by
    intro r c hr hc hmax ha hb
    constructor
    · apply corner_at_of_maximal Q hQsize hr hc ha
      intro i j hi hj hf
      by_contra hn
      exact (Nat.not_le_of_lt hf) (hmax i j hi hj (Or.inl hn))
    · apply corner_at_of_maximal Q.rotate hQ'size hr hc hb
      intro i j hi hj hf
      by_contra hn
      exact (Nat.not_le_of_lt hf) (hmax i j hi hj (Or.inr hn)))
  exact ⟨height_of_crossing_zero_at Q hQsize hp (fun r c hr hc => (hzeros r c hr hc).1),
    height_of_crossing_zero_at Q.rotate hQ'size hp (fun r c hr hc => (hzeros r c hr hc).2)⟩

/-- The half-turn reverses the physical diagonal heights, without the closing zero. -/
theorem heightB_rotate_reflect {B : Diagram} (hB : IsConnectedSkew B) {k : ℕ}
    (hk : k < span B) : heightB (rotate B) k = heightB B (span B - 1 - k) := by
  have hs := span_eq_of_isConnectedSkew hB
  have hr : span B - 1 - k < span B := by omega
  have hr' : k < span (rotate B) := by rwa [span_rotate]
  rw [heightB_eq (isConnectedSkew_rotate hB) hr', heightB_eq hB hr, lowEnd, highEnd, lowEnd,
    highEnd, minContent_rotate hB.2.1]
  have e : -maxContent B + (k : ℤ) = -(minContent B + ((span B - 1 - k : ℕ) : ℤ)) := by
    omega
  rw [e, diagLo_rotate, diagHi_rotate, neg_neg]
  ring

/-- The paired height-one cut transfer on actual diagrams, before or after translation. -/
theorem paired_diagram_cut_transfer {F H : Diagram} {k : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hk : k < span F) (hcut : heightB F k = 1) (hcutR : heightB (rotate F) k = 1) :
    heightB H k = 1 ∧ heightB (rotate H) k = 1 := by
  let P := (cellProfile F).2
  let Q := (cellProfile H).2
  obtain ⟨v, hv⟩ := hF.exists_translate_cells
  obtain ⟨u, hu⟩ := hH.exists_translate_cells
  have hsP : span F = span P.cells := (congrArg span hv).trans (SkewGluing.span_translate v)
  have hsQ : span H = span Q.cells := (congrArg span hu).trans (SkewGluing.span_translate u)
  have hs : span F = span H := span_eq_of_cellSchur_eq hF hH hS
  have hkP : k < span P.cells := by rwa [← hsP]
  have hkQ : k < span Q.cells := by rwa [← hsQ, ← hs]
  have hPv : F = translate v P.cells := hv
  have hQv : H = translate u Q.cells := hu
  have hgauge : P.schur = Q.schur := by
    have hPF : cellSchur F = P.schur :=
      (congrArg cellSchur hPv).trans ((cellSchur_translate v _).trans (cellSchur_cells P))
    have hQH : cellSchur H = Q.schur :=
      (congrArg cellSchur hQv).trans ((cellSchur_translate u _).trans (cellSchur_cells Q))
    exact hPF.symm.trans (hS.trans hQH)
  have hpr : k < Prof.span P := by
    have hspan : span P.cells = Prof.span P := by
      simpa [Prof.span] using congrArg Int.toNat P.span_cells
    omega
  have hPc := isConnectedSkew_rotate P.isConnectedSkew_cells
  have hQc := isConnectedSkew_rotate Q.isConnectedSkew_cells
  have hkPR : k ≤ span (rotate P.cells) := by rw [span_rotate]; exact hkP.le
  have hkQR : k ≤ span (rotate Q.cells) := by rw [span_rotate]; exact hkQ.le
  have hFheight : heightB F k = heightB P.cells k :=
    (congrArg (heightB · k) hPv).trans (heightB_translate P.isConnectedSkew_cells v hkP.le)
  have hHheight : heightB H k = heightB Q.cells k :=
    (congrArg (heightB · k) hQv).trans (heightB_translate Q.isConnectedSkew_cells u hkQ.le)
  have hFR : heightB (rotate F) k = heightB P.rotate.cells k := calc
    _ = heightB (rotate (translate v P.cells)) k := congrArg (fun B => heightB (rotate B) k) hPv
    _ = heightB (rotate P.cells) k := by
      rw [rotate_translate_eq, heightB_translate hPc (-v) hkPR]
    _ = _ := by rw [P.cells_rotate, heightB_translate hPc _ hkPR]
  have hHR : heightB (rotate H) k = heightB Q.rotate.cells k := calc
    _ = heightB (rotate (translate u Q.cells)) k := congrArg (fun B => heightB (rotate B) k) hQv
    _ = heightB (rotate Q.cells) k := by
      rw [rotate_translate_eq, heightB_translate hQc (-u) hkQR]
    _ = _ := by rw [Q.cells_rotate, heightB_translate hQc _ hkQR]
  obtain ⟨hA, hR⟩ := paired_cut_transfer P Q hgauge hpr
    (hFheight.symm.trans hcut) (hFR.symm.trans hcutR)
  exact ⟨hHheight.trans hA, hHR.trans hR⟩

/-- Both edges of each private interval in a ribbon-outer chart remain cuts on the specified
mate, in both readings (`lem:ribbon`). -/
theorem ribbon_band_cut_transfer {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    ∀ j, j < span χ.D →
      (heightB H (j * p + χ.ω.width) = 1 ∧ heightB (rotate H) (j * p + χ.ω.width) = 1) ∧
      (heightB H ((j + 1) * p - 1) = 1 ∧ heightB (rotate H) ((j + 1) * p - 1) = 1) := by
  obtain ⟨_, hp2, hM, hw, _, _, _, _⟩ := chart_numerics hp.symm hχ
  have hN := (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have hsample := (chart_facts hF hχ hch hp rfl hp2 hM hw hN).2.2.2.2
  have samples (j : ℕ) (hj : j < span χ.D) :
      heightB F (j * p + χ.ω.width) = 1 ∧ heightB F ((j + 1) * p - 1) = 1 := by
    have h := hsample j hj
    exact ⟨h.1.symm.trans (ribbon j hj), h.2.1.symm.trans (h.1.symm.trans (ribbon j hj))⟩
  intro j hj
  let i := span χ.D - 1 - j
  have hi : i < span χ.D := by dsimp [i]; omega
  have hsum : (i + 1) * p + j * p = span χ.D * p := by
    rw [← Nat.add_mul]
    congr 1
    dsimp [i]
    omega
  have hsum' : (j + 1) * p + i * p = span χ.D * p := by
    rw [← Nat.add_mul]
    congr 1
    dsimp [i]
    omega
  have hmul := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
  have hpos : 0 < (j + 1) * p := Nat.mul_pos (by omega) (by omega)
  rw [Nat.add_mul, one_mul] at hmul
  have ha : j * p + χ.ω.width < span F := by omega
  have hb : (j + 1) * p - 1 < span F := by omega
  have hA : heightB (rotate F) (j * p + χ.ω.width) = 1 := by
    rw [heightB_rotate_reflect hF ha, show span F - 1 - (j * p + χ.ω.width) =
      (i + 1) * p - 1 by omega]
    exact (samples i hi).2
  have hB : heightB (rotate F) ((j + 1) * p - 1) = 1 := by
    rw [heightB_rotate_reflect hF hb, show span F - 1 - ((j + 1) * p - 1) =
      i * p + χ.ω.width by omega]
    exact (samples i hi).1
  exact ⟨paired_diagram_cut_transfer hF hH hS ha (samples j hj).1 hA,
    paired_diagram_cut_transfer hF hH hS hb (samples j hj).2 hB⟩

end SkewRestorationTensor
