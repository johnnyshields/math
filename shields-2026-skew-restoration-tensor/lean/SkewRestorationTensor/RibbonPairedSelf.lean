/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationTensor.RibbonPairedEdge

/-!
# The self block of the physical derivative on an actual head

Formalizes the low self derivative of `sec:paths` (`eq:self`): for a low driver `f` of degree at
most `w` with `f_0 = 0`, the diagonal block of the physical derivative at the window of an
internal head `i` is `ClosedPath.edge B_i B_i f (B_0 f)`, with sender equal to receiver, where the
first response is the initial head applied to the driver.  The positive-shift edge readout
`proper_edge_motion` does not cover this window, so the self readout is a separate lemma with its own
cut hypotheses: a cut before the window (or the window at zero) and a cut after it.  The four
readings have equal paired sums of self blocks.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
  Matrix

/-- **Self readout.**  The diagonal window block of the derivative along a low positive driver. -/
theorem window_actual_self {n a w : ℕ} (P : Profile n) (fw : Fin (w + 1) → LambdaField)
    (hf0 : fw 0 = 0) (hb : a + w < Prof.span P)
    (hsender : a = 0 ∨ heightB P.cells (a - 1) = 1) (hright : heightB P.cells (a + w) = 1) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ 0 * ofVec w fw)
    blk (matD D Q) a a (w + 1) =
      ClosedPath.edge (blk Q a a (w + 1)) (blk Q a a (w + 1)) fw (blk Q 0 0 (w + 1) *ᵥ fw) := by
  intro Q D
  let u : LambdaField⟦X⟧ := ofVec w fw
  have hf : coeff 0 ((X : LambdaField⟦X⟧) ^ 0 * u) = 0 := by
    simp only [pow_zero, one_mul, u]
    rw [coeff_ofVec_of_lt _ (by omega : 0 < w + 1)]
    exact hf0
  have hm := (proper_motion_of_positive_direction P ((X : LambdaField⟦X⟧) ^ 0 * u) hf).2
  change matD (properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ 0 * u)) Q =
    mulMat (Prof.span P) (drive Q u 0) * Q - Q * mulMat (Prof.span P) (drive Q u 0) +
      Q * mulMat (Prof.span P) ((X : LambdaField⟦X⟧) ^ 0 * u) * (1 - Q) at hm
  have hcuts : EdgeCuts Q u 0 (w + 1) a := by
    refine ⟨fun n hn => absurd hn (Nat.not_lt_zero _), ?_, ?_⟩
    · intro k l hal hla hk
      rcases hsender with ha0 | haCut
      · omega
      · have hk' : k < Prof.span P + 1 := by omega
        have hl' : l < Prof.span P + 1 := by omega
        rw [show ext Q k l = Q ⟨k, hk'⟩ ⟨l, hl'⟩ from ext_fin Q ⟨k, hk'⟩ ⟨l, hl'⟩]
        exact proper_proj_crossing_zero P (p := a - 1) (by omega) haCut (by change k ≤ a - 1; omega)
          (by change a - 1 < l; omega)
    · intro i k hai hia hk
      by_cases hk' : k < Prof.span P + 1
      · have hi : i < Prof.span P + 1 := by omega
        rw [show ext Q i k = Q ⟨i, hi⟩ ⟨k, hk'⟩ from ext_fin Q ⟨i, hi⟩ ⟨k, hk'⟩]
        exact proper_proj_crossing_zero P hb hright (by change i ≤ a + w; omega)
          (by change a + w < k; omega)
      · exact ext_of_ge_right Q (by omega) i
  have he := edge_block Q u hcuts (by omega : a + 0 + (w + 1) ≤ Prof.span P + 1)
  have hT : Tmat u (w + 1) = ClosedPath.multiplication fw := by
    ext i j
    simp only [Tmat, ClosedPath.multiplication, Matrix.of_apply]
    by_cases hij : (j : ℕ) ≤ i
    · rw [if_pos hij, if_pos (Fin.le_def.mpr hij), coeff_ofVec_of_lt fw (by omega)]
    · rw [if_neg hij, if_neg (by rw [Fin.le_def]; exact hij)]
  have hZ : Zmat Q u 0 (w + 1) = ClosedPath.multiplication (blk Q 0 0 (w + 1) *ᵥ fw) := by
    ext i j
    simp only [Zmat, ClosedPath.multiplication, Matrix.of_apply]
    by_cases hij : (j : ℕ) ≤ i
    · have hi := i.isLt
      have hd := window_drive_coeff (s := 0) (r := (i : ℕ) - j) P fw (by omega) (by omega)
      rw [if_pos hij, if_pos (Fin.le_def.mpr hij),
        show (i : ℕ) - j + 0 = 0 + ((i : ℕ) - j) by ring]
      rw [hd]
      simp only [Matrix.mulVec, dotProduct, SkewRestorationClock.Operators.blk, Matrix.of_apply]
      rfl
    · rw [if_neg hij, if_neg (by rw [Fin.le_def]; exact hij)]
  change blk (matD D Q) a a (w + 1) = _
  rw [hm]
  refine he.trans ?_
  rw [hT, hZ]
  unfold ClosedPath.edge
  rfl

set_option maxHeartbeats 800000 in
/-- The self block of one reading of a ribbon mate at head `i`. -/
theorem ribbon_mate_self_window {F H : Diagram} {χ : Chart} {p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = w) (fw : Fin (w + 1) → LambdaField) (hf0 : fw 0 = 0)
    (i : ℕ) (hi : i < span χ.D) :
    let P := (cellProfile H).2
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ 0 * ofVec w fw)
    blk (matD D Q) (i * p) (i * p) (w + 1) =
      ClosedPath.edge (ribbonActualHead P p w i) (ribbonActualHead P p w i) fw
        (ribbonActualHead P p w 0 *ᵥ fw) := by
  intro P Q D
  have hp0 : 0 < p := by
    have h := (chart_numerics hp.symm hχ).2.2.2.1
    omega
  have hspan : Prof.span P = span χ.D * p + w := by
    rw [diagram_profile_operator_span H hH,
      (span_eq_of_cellSchur_eq hF hH hS).symm,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  have hip : i * p < span χ.D * p := Nat.mul_lt_mul_of_pos_right hi hp0
  have hsender : i * p = 0 ∨ heightB P.cells (i * p - 1) = 1 := by
    by_cases hi0 : i = 0
    · left
      simp [hi0]
    · right
      have hc := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hc
      rw [diagram_profile_height H hH]
      exact hc.2.1
  have hc := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
  rw [hw] at hc
  have h := window_actual_self (a := i * p) P fw hf0 (by omega) hsender
    (by rw [diagram_profile_height H hH]; exact hc.1.1)
  simpa only [ribbonActualHead, Nat.zero_mul] using h

/-- **The paired self block.**  The sum over the two readings of the self block at head `i` is the
same for the source and the mate. -/
theorem ribbon_mate_paired_self_window {F H : Diagram} {χ : Chart} {p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = w) (fw : Fin (w + 1) → LambdaField) (hf0 : fw 0 = 0)
    (i : ℕ) (hi : i < span χ.D) :
    ClosedPath.edge (ribbonActualHead (cellProfile F).2 p w i)
        (ribbonActualHead (cellProfile F).2 p w i) fw
        (ribbonActualHead (cellProfile F).2 p w 0 *ᵥ fw) +
      ClosedPath.edge (ribbonActualHead (cellProfile (rotate F)).2 p w i)
        (ribbonActualHead (cellProfile (rotate F)).2 p w i) fw
        (ribbonActualHead (cellProfile (rotate F)).2 p w 0 *ᵥ fw) =
    ClosedPath.edge (ribbonActualHead (cellProfile H).2 p w i)
        (ribbonActualHead (cellProfile H).2 p w i) fw
        (ribbonActualHead (cellProfile H).2 p w 0 *ᵥ fw) +
      ClosedPath.edge (ribbonActualHead (cellProfile (rotate H)).2 p w i)
        (ribbonActualHead (cellProfile (rotate H)).2 p w i) fw
        (ribbonActualHead (cellProfile (rotate H)).2 p w 0 *ᵥ fw) := by
  have hpR : χ.rotate.period = p := chart_turn_period hp
  have hwR : χ.rotate.ω.width = w := (MarkedInner.width_rotate χ.ω).trans hw
  have spanR : span χ.rotate.D = span χ.D := span_rotate
  have ribbonR (j : ℕ) (hj : j < span χ.rotate.D) : heightB χ.rotate.D j = 1 := by
    rw [spanR] at hj
    change heightB (rotate χ.D) j = 1
    rw [heightB_rotate_reflect hχ.1 hj]
    exact ribbon _ (by omega)
  have hSR : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  have hiR : i < span χ.rotate.D := by rw [spanR]; exact hi
  have hs : (cellProfile F).2.schur = (cellProfile H).2.schur := by
    rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH]
    exact hS
  have read := window_paired_pulse_read (cellProfile F).2 (cellProfile H).2 hs
    ((X : LambdaField⟦X⟧) ^ 0 * ofVec w fw) (i * p) (i * p) (w + 1)
  have hF0 := ribbon_mate_self_window hF hF rfl hχ hch hp ribbon hw fw hf0 i hi
  have hFR0 := ribbon_mate_self_window (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hF)
    rfl hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR fw hf0 i hiR
  have hH0 := ribbon_mate_self_window hF hH hS hχ hch hp ribbon hw fw hf0 i hi
  have hHR0 := ribbon_mate_self_window (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hH)
    hSR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR fw hf0 i hiR
  dsimp only at read hF0 hFR0 hH0 hHR0
  rw [cellProfile_rotate hF] at hFR0 ⊢
  rw [cellProfile_rotate hH] at hHR0 ⊢
  dsimp only at hFR0 hHR0 ⊢
  rw [hF0, hFR0, hH0, hHR0] at read
  exact read

end SkewRestorationTensor
