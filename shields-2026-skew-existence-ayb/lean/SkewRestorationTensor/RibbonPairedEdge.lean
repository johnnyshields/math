/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonPairedEdge.lean (cited tensor)
import SkewRestorationTensor.MixedExceptionalDrives
import SkewRestorationTensor.ClosedPath

/-!
# Paired edges of a ribbon mate at every overlap width

Formalizes `eq:edge` of `sec:paths` on the actual heads of a ribbon mate: the block of the physical
derivative `D_{z^p u}` from head `i` to head `i + 1` is `ClosedPath.edge` of the two actual head
blocks, with the first response `b = B_1 u` taken from head one, for every driver `u` of degree at
most the overlap width.  The four readings (source and mate, forward and half-turn) have equal paired
sums of these blocks.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
  Matrix

/-- The drive of a driver of degree at most `w` shifted by `s`: its coefficient at `s + r` is the
`r`-th entry of the product of the head window at `s` with the driver. -/
theorem window_drive_coeff {n s w r : ℕ} (P : Profile n) (uc : Fin (w + 1) → LambdaField)
    (hs : s + w ≤ Prof.span P) (hr : r ≤ w) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    coeff (s + r) (drive Q (ofVec w uc) s) = ∑ k : Fin (w + 1), ext Q (s + r) (s + k) * uc k := by
  classical
  intro Q
  rw [drive, coeff_ofVec_of_lt _ (show s + r < Prof.span P + 1 by omega)]
  simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
  let f : Fin (w + 1) → Fin (Prof.span P + 1) := fun k => ⟨s + k, by omega⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (by
    have := congrArg Fin.val h
    simp only [f] at this
    omega)
  have hc (j : Fin (Prof.span P + 1)) (hj : j ∉ Finset.univ.image f) :
      coeff (j : ℕ) ((X : LambdaField⟦X⟧) ^ s * ofVec w uc) = 0 := by
    rw [coeff_X_pow_mul']
    by_cases h1 : s ≤ (j : ℕ)
    · rw [if_pos h1]
      by_cases h2 : (j : ℕ) - s < w + 1
      · exfalso
        apply hj
        rw [Finset.mem_image]
        exact ⟨⟨(j : ℕ) - s, h2⟩, Finset.mem_univ _, Fin.ext (by simp only [f]; omega)⟩
      · simp only [ofVec, coeff_mk, h2, dite_false]
    · rw [if_neg h1]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
    (fun j _ hj => by rw [hc j hj, mul_zero]), Finset.sum_image (fun a _ b _ h => hf h)]
  apply Finset.sum_congr rfl
  intro k _
  have e1 : coeff (f k : ℕ) ((X : LambdaField⟦X⟧) ^ s * ofVec w uc) = uc k := by
    rw [coeff_X_pow_mul', if_pos (Nat.le_add_right s k)]
    have hk : (f k : ℕ) - s = k := by simp [f]
    rw [hk, coeff_ofVec_of_lt uc k.isLt]
  rw [e1, ext_fin Q ⟨s + r, by omega⟩ (f k)]

/-- Exact pulse readout of a driver of degree at most `w` at a window edge of width `w + 1`. -/
theorem window_actual_edge {n a s w : ℕ} (P : Profile n) (uc : Fin (w + 1) → LambdaField)
    (hs : 0 < s) (hfit : a + s + (w + 1) ≤ Prof.span P + 1)
    (hinput : heightB P.cells (s - 1) = 1)
    (hsender : a = 0 ∨ heightB P.cells (a - 1) = 1)
    (hreceiver : a + s + (w + 1) - 1 < Prof.span P →
      heightB P.cells (a + s + (w + 1) - 1) = 1) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ s * ofVec w uc)
    blk (matD D Q) (a + s) a (w + 1) =
      ClosedPath.edge (blk Q a a (w + 1)) (blk Q (a + s) (a + s) (w + 1)) uc
        (blk Q s s (w + 1) *ᵥ uc) := by
  intro Q D
  have h := proper_edge_motion P (ofVec w uc) hs (by omega : 0 < w + 1) hfit hinput hsender
    hreceiver
  change blk (matD D Q) (a + s) a (w + 1) = _ at h
  rw [h]
  have hT : Tmat (ofVec w uc) (w + 1) = ClosedPath.multiplication uc := by
    ext i j
    simp only [Tmat, ClosedPath.multiplication, Matrix.of_apply]
    by_cases hij : (j : ℕ) ≤ i
    · rw [if_pos hij, if_pos (Fin.le_def.mpr hij), coeff_ofVec_of_lt uc (by omega)]
    · rw [if_neg hij, if_neg (by rw [Fin.le_def]; exact hij)]
  have hZ : Zmat Q (ofVec w uc) s (w + 1) =
      ClosedPath.multiplication (blk Q s s (w + 1) *ᵥ uc) := by
    ext i j
    simp only [Zmat, ClosedPath.multiplication, Matrix.of_apply]
    by_cases hij : (j : ℕ) ≤ i
    · have hi := i.isLt
      have hd := window_drive_coeff (s := s) (r := (i : ℕ) - j) P uc (by omega) (by omega)
      rw [if_pos hij, if_pos (Fin.le_def.mpr hij),
        show (i : ℕ) - j + s = s + ((i : ℕ) - j) by ring, hd]
      simp only [Matrix.mulVec, dotProduct, SkewRestorationClock.Operators.blk, Matrix.of_apply]
      rfl
    · rw [if_neg hij, if_neg (by rw [Fin.le_def]; exact hij)]
  rw [hT, hZ]
  rfl

/-- The four readings of a derivative block of any window width have a common paired sum, with the
direction `properDirection n f` taken on each board. -/
theorem window_paired_pulse_read {n n' : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur) (f : LambdaField⟦X⟧) (a b ℓ : ℕ) :
    let obs := fun {k : ℕ} (R : Profile k) =>
      blk (matD (properDirection (Prof.span R) f)
        (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries)) a b ℓ
    obs P + obs P.rotate = obs Q + obs Q.rotate := by
  intro obs
  have hd := operator_span_eq_of_schur_eq P Q hs
  have hpair := paired_proper_derivative_blocks_eq P Q hs (properDirection (Prof.span P) f) a b ℓ
  dsimp only at hpair
  have e1 : properDirection (Prof.span P.rotate) f = properDirection (Prof.span P) f := by
    rw [operator_span_rotate P]
  have e2 : properDirection (Prof.span Q) f = properDirection (Prof.span P) f := by
    rw [hd]
  have e3 : properDirection (Prof.span Q.rotate) f = properDirection (Prof.span P) f := by
    rw [operator_span_rotate Q, hd]
  simp only [obs]
  rw [e1, e2, e3]
  exact hpair

/-- The physical edge between adjacent heads of a ribbon mate at overlap width `w`, for every
driver of degree at most `w`: it is the edge of the two actual head blocks with the first response
taken from head one. -/
theorem ribbon_mate_edge_window {F H : Diagram} {χ : Chart} {p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = w) (u : Fin (w + 1) → LambdaField) (i : ℕ) (hi : i + 1 ≤ span χ.D) :
    let P := (cellProfile H).2
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ p * ofVec w u)
    blk (matD D Q) ((i + 1) * p) (i * p) (w + 1) =
      ClosedPath.edge (ribbonActualHead P p w i) (ribbonActualHead P p w (i + 1)) u
        (ribbonActualHead P p w 1 *ᵥ u) := by
  intro P Q D
  have hp0 : 0 < p := by
    have h := (chart_numerics hp.symm hχ).2.2.2.1
    omega
  have hM : 2 ≤ span χ.D := (chart_numerics hp.symm hχ).2.2.1
  have hspan : Prof.span P = span χ.D * p + w := by
    rw [diagram_profile_operator_span H hH,
      (span_eq_of_cellSchur_eq hF hH hS).symm,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  have hfit : i * p + p + (w + 1) ≤ Prof.span P + 1 := by
    rw [hspan]
    have hmul := Nat.mul_le_mul_right p hi
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hc0 := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon 0 (by omega)
  have hinput : heightB P.cells (p - 1) = 1 := by
    rw [diagram_profile_height H hH]
    simpa using hc0.2.1
  have hsender : i * p = 0 ∨ heightB P.cells (i * p - 1) = 1 := by
    by_cases hi0 : i = 0
    · left
      simp [hi0]
    · right
      have hc := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (i - 1) (by omega)
      have he : i - 1 + 1 = i := Nat.sub_add_cancel (by omega)
      rw [he] at hc
      rw [diagram_profile_height H hH]
      exact hc.2.1
  have hreceiver : i * p + p + (w + 1) - 1 < Prof.span P →
      heightB P.cells (i * p + p + (w + 1) - 1) = 1 := by
    intro hlt
    have hi' : i + 1 < span χ.D := by
      by_contra hcon
      have : i + 1 = span χ.D := by omega
      rw [hspan] at hlt
      have hmul : (i + 1) * p = span χ.D * p := by rw [this]
      rw [Nat.add_mul, one_mul] at hmul
      omega
    have hc := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (i + 1) hi'
    rw [diagram_profile_height H hH]
    rw [hw, Nat.add_mul, one_mul] at hc
    rw [show i * p + p + (w + 1) - 1 = i * p + p + w by omega]
    exact hc.1.1
  have he := window_actual_edge (a := i * p) (s := p) P u hp0 hfit hinput hsender hreceiver
  simpa [ribbonActualHead, SkewRestorationClock.Operators.blk, Nat.add_mul] using he

/-- The paired physical edge of a ribbon mate, in head coordinates at overlap width `w`: the sum
over the two readings of the actual edge blocks is the same for the source and the mate.  This is
the identity from which the traces of `lem:path` are read. -/
theorem ribbon_mate_paired_edge_window {F H : Diagram} {χ : Chart} {p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = w) (u : Fin (w + 1) → LambdaField) (i : ℕ) (hi : i + 1 ≤ span χ.D) :
    ClosedPath.edge (ribbonActualHead (cellProfile F).2 p w i)
        (ribbonActualHead (cellProfile F).2 p w (i + 1)) u
        (ribbonActualHead (cellProfile F).2 p w 1 *ᵥ u) +
      ClosedPath.edge (ribbonActualHead (cellProfile (rotate F)).2 p w i)
        (ribbonActualHead (cellProfile (rotate F)).2 p w (i + 1)) u
        (ribbonActualHead (cellProfile (rotate F)).2 p w 1 *ᵥ u) =
    ClosedPath.edge (ribbonActualHead (cellProfile H).2 p w i)
        (ribbonActualHead (cellProfile H).2 p w (i + 1)) u
        (ribbonActualHead (cellProfile H).2 p w 1 *ᵥ u) +
      ClosedPath.edge (ribbonActualHead (cellProfile (rotate H)).2 p w i)
        (ribbonActualHead (cellProfile (rotate H)).2 p w (i + 1)) u
        (ribbonActualHead (cellProfile (rotate H)).2 p w 1 *ᵥ u) := by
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
  have hiR : i + 1 ≤ span χ.rotate.D := by rw [spanR]; exact hi
  have hs : (cellProfile F).2.schur = (cellProfile H).2.schur := by
    rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH]
    exact hS
  have read := window_paired_pulse_read (cellProfile F).2 (cellProfile H).2 hs
    ((X : LambdaField⟦X⟧) ^ p * ofVec w u) ((i + 1) * p) (i * p) (w + 1)
  have hF0 := ribbon_mate_edge_window hF hF rfl hχ hch hp ribbon hw u i hi
  have hFR0 := ribbon_mate_edge_window (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hF) rfl hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR
    u i hiR
  have hH0 := ribbon_mate_edge_window hF hH hS hχ hch hp ribbon hw u i hi
  have hHR0 := ribbon_mate_edge_window (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hH) hSR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR
    u i hiR
  dsimp only at read hF0 hFR0 hH0 hHR0
  rw [cellProfile_rotate hF] at hFR0 ⊢
  rw [cellProfile_rotate hH] at hHR0 ⊢
  dsimp only at hFR0 hHR0 ⊢
  rw [hF0, hFR0, hH0, hHR0] at read
  exact read

end SkewRestorationTensor
