/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonPrivateCount.lean (cited tensor)
import SkewRestorationTensor.RibbonPositive
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection

/-!
# Paired private readouts at arbitrary overlap

The actual paired proper projection is stationary on the private windows of a ribbon mate.
This does not assert stationarity of either reading separately.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
open scoped Matrix

/-- The private blocks of the turned source are stationary, including positive overlap. -/
theorem ribbon_source_turned_private_blocks_any_width {F : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F)
    (hp : χ.period = p) (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    let P := (cellProfile F).2.rotate
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    ∀ i < span χ.D,
      blk Q (i * p + χ.ω.width + 1) (i * p + χ.ω.width + 1) (p - χ.ω.width - 1) =
        blk Q (χ.ω.width + 1) (χ.ω.width + 1) (p - χ.ω.width - 1) := by
  have hpr : χ.rotate.period = p := chart_turn_period hp
  have hwr : χ.rotate.ω.width = χ.ω.width := by
    change χ.ω.rotate.width = χ.ω.width
    exact MarkedInner.width_rotate _
  have hrr : ∀ j, j < span χ.rotate.D → heightB χ.rotate.D j = 1 := by
    intro j hj
    change j < span (rotate χ.D) at hj
    rw [span_rotate] at hj
    change heightB (rotate χ.D) j = 1
    rw [heightB_rotate_reflect hχ.1 hj]
    apply ribbon
    omega
  have h := ribbon_source_private_blocks_any_width (isConnectedSkew_rotate hF) hχ.rotate
    (TwoRoots.chart_rotate hχ hch) hpr hrr
  rw [cellProfile_rotate hF] at h
  rw [hwr] at h
  dsimp only
  intro i hi
  apply h i
  change i < span (rotate χ.D)
  rwa [span_rotate]

/-- The sum of the two actual mate private blocks is stationary. -/
theorem ribbon_mate_paired_private_blocks_any_width {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    let Q := (cellProfile H).2
    let read := fun {n : ℕ} (P : Profile n) (i : ℕ) =>
      blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
        (i * p + χ.ω.width + 1) (i * p + χ.ω.width + 1) (p - χ.ω.width - 1)
    ∀ i < span χ.D, read Q i + read Q.rotate i = read Q 0 + read Q.rotate 0 := by
  let P := (cellProfile F).2
  let Q := (cellProfile H).2
  let read := fun {n : ℕ} (R : Profile n) (i : ℕ) =>
    blk (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries)
      (i * p + χ.ω.width + 1) (i * p + χ.ω.width + 1) (p - χ.ω.width - 1)
  have hs : P.schur = Q.schur := by
    rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH]
    exact hS
  have src := ribbon_source_private_blocks_any_width hF hχ hch hp ribbon
  have srcR := ribbon_source_turned_private_blocks_any_width hF hχ hch hp ribbon
  dsimp only
  intro i hi
  have h1 : read P i + read P.rotate i = read Q i + read Q.rotate i :=
    paired_proper_blocks_eq P Q hs _ _ _
  have h0 : read P 0 + read P.rotate 0 = read Q 0 + read Q.rotate 0 :=
    paired_proper_blocks_eq P Q hs _ _ _
  have s : read P i = read P 0 := by simpa [read, P] using src i hi
  have sR : read P.rotate i = read P.rotate 0 := by simpa [read, P] using srcR i hi
  exact h1.symm.trans ((by rw [s, sR] : read P i + read P.rotate i =
    read P 0 + read P.rotate 0).trans h0)

/-- The corresponding paired private trace is stationary. -/
theorem ribbon_mate_paired_private_trace_any_width {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    let Q := (cellProfile H).2
    let read := fun {n : ℕ} (P : Profile n) (i : ℕ) =>
      blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
        (i * p + χ.ω.width + 1) (i * p + χ.ω.width + 1) (p - χ.ω.width - 1)
    ∀ i < span χ.D, Matrix.trace (read Q i) + Matrix.trace (read Q.rotate i) =
      Matrix.trace (read Q 0) + Matrix.trace (read Q.rotate 0) := by
  dsimp only
  intro i hi
  have h := ribbon_mate_paired_private_blocks_any_width hF hH hS hχ hch hp ribbon i hi
  have ht := congrArg Matrix.trace h
  simpa only [Matrix.trace_add] using ht

private theorem interval_cast_eq_block {n a b w : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (he : b - a = w) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField) :
    he ▸ intervalBoard hab hb X = blk X a a (w + 1) := by
  subst w
  ext i j
  change X (intervalSeat hab hb i) (intervalSeat hab hb j) = ext X (a + i.val) (a + j.val)
  exact (ext_fin X (intervalSeat hab hb i) (intervalSeat hab hb j)).symm

private theorem cast_idempotent {a b : ℕ} (e : a = b)
    (A : Matrix (Fin (a + 1)) (Fin (a + 1)) LambdaField) (h : A * A = A) :
    (e ▸ A) * (e ▸ A) = (e ▸ A) := by
  cases e
  exact h

/-- A cut window of the actual proper projection is idempotent. -/
theorem private_cut_block_idempotent {n a ℓ : ℕ} (P : Profile n)
    (ha : 0 < a) (hfit : a + ℓ ≤ Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1)
    (hright : heightB P.cells (a + ℓ - 1) = 1) :
    let B := blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a ℓ
    B * B = B := by
  cases ℓ with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ t =>
    let b := a + t
    have hab : a ≤ b := by dsimp [b]; omega
    have hb : b < Prof.span P := by dsimp [b]; omega
    have hr : heightB P.cells b = 1 := by simpa [b] using hright
    have he := proper_interval_projection_idempotent P ha hab hb hleft hr
    have e : b - a = t := by simp [b]
    have hc := cast_idempotent e _ he
    rw [interval_cast_eq_block hab hb.le e] at hc
    exact hc

/-- An idempotent finite matrix has trace equal to its range dimension. -/
theorem matrix_trace_eq_finrank_of_idempotent {ℓ : ℕ}
    (B : Matrix (Fin ℓ) (Fin ℓ) LambdaField) (hB : B * B = B) :
    Matrix.trace B =
      (Module.finrank LambdaField (LinearMap.range (Matrix.toLin' B)) : LambdaField) := by
  have h : IsIdempotentElem (Matrix.toLin' B) := by
    change (Matrix.toLin' B).comp (Matrix.toLin' B) = Matrix.toLin' B
    rw [← Matrix.toLin'_mul, hB]
  rw [← Matrix.trace_toLin'_eq]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).2 h).trace

/-- The rank of a cut window is the number of actual proper-column seats inside it. -/
theorem proper_cut_interval_rank {n a b : ℕ} (P : Profile n)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells b = 1) :
    let B := intervalBoard hab hb.le
      (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    Module.finrank LambdaField (LinearMap.range (Matrix.toLin' B)) =
      (intervalSelection hab hb.le (Finset.univ.image (Prof.properCol P))).card := by
  let L := Prof.properPaddedInverse P
  let U := unitU (Prof.span P) L jtSeries
  let V := valueV (Prof.span P) L jtSeries
  let A := intervalBoard hab hb.le L
  let B := intervalBoard hab hb.le (projOp (Prof.span P) L jtSeries)
  have hU : PowerSeries.constantCoeff U = 1 :=
    constantCoeff_unitU L jtSeries
      ((Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero 0 (Prof.properPadded_zero_notMem P))
  have hprod : mulMat (b - a) V * mulMat (b - a) U⁻¹ =
      mulMat (b - a) jtSeries := by
    exact mulMat_mul_inv_mul jtSeries U (by rw [hU]; exact one_ne_zero)
  have hB : B * B = B := proper_interval_projection_idempotent P ha hab hb hleft hright
  have htrace := matrix_trace_eq_finrank_of_idempotent B hB
  have hproj : B = mulMat (b - a) U⁻¹ * A * mulMat (b - a) V :=
    proper_interval_projection P ha hab hb hleft hright
  have hsel := (proper_inverse_interval P ha hab hb hleft hright).trace_mul
  have htrace' : Matrix.trace B =
      ((intervalSelection hab hb.le (Finset.univ.image (Prof.properCol P))).card :
        LambdaField) := by
    rw [hproj, Matrix.trace_mul_cycle, hprod, Matrix.trace_mul_comm]
    exact hsel
  rw [htrace] at htrace'
  exact_mod_cast htrace'

/-- In a one-seat cut window the actual rank is the private \(Y\)-bit. -/
theorem proper_single_cut_rank {n a : ℕ} (P : Profile n)
    (ha : 0 < a) (hb : a < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells a = 1) :
    let B := intervalBoard (le_refl a) hb.le
      (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    Module.finrank LambdaField (LinearMap.range (Matrix.toLin' B)) =
      if wordY P.cells a = 1 then 1 else 0 := by
  classical
  have h := proper_cut_interval_rank P ha (le_refl a) hb hleft hright
  have hs (i : Fin (a - a + 1)) :
      intervalSeat (le_refl a) hb.le i ∈ Finset.univ.image (Prof.properCol P) ↔
        wordY P.cells a = 1 := by
    rw [SkewRestorationClock.Domino.mem_properCol_iff]
    have hi : i.val = 0 := by have := i.isLt; omega
    have he : (intervalSeat (le_refl a) hb.le i : Fin (Prof.span P + 1)) =
        ⟨a, by omega⟩ := by
      apply Fin.ext
      change a + i.val = a
      omega
    rw [he]
    have hn : (⟨a, by omega⟩ : Fin (Prof.span P + 1)) ≠ 0 := by
      intro he; have := congrArg Fin.val he; simp only [Fin.val_zero] at this; omega
    simp [hn]
  have hc : (intervalSelection (le_refl a) hb.le
      (Finset.univ.image (Prof.properCol P))).card = if wordY P.cells a = 1 then 1 else 0 := by
    by_cases hy : wordY P.cells a = 1
    · have he : intervalSelection (le_refl a) hb.le
          (Finset.univ.image (Prof.properCol P)) = Finset.univ := by
        ext i
        simp only [intervalSelection, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (hs i).mpr hy
      rw [he]
      simp [hy]
    · have he : intervalSelection (le_refl a) hb.le
          (Finset.univ.image (Prof.properCol P)) = ∅ := by
        ext i
        simp only [intervalSelection, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        exact fun hh => hy ((hs i).mp hh)
      rw [he]
      simp [hy]
  exact h.trans hc

private theorem cast_matrix_rank {a b : ℕ} (e : a = b)
    (A : Matrix (Fin (a + 1)) (Fin (a + 1)) LambdaField) :
    Module.finrank LambdaField (LinearMap.range (Matrix.toLin' (e ▸ A))) =
      Module.finrank LambdaField (LinearMap.range (Matrix.toLin' A)) := by
  cases e
  rfl

/-- The one-seat block has rank equal to its actual private \(Y\)-bit. -/
theorem proper_single_block_rank {n a : ℕ} (P : Profile n)
    (ha : 0 < a) (hb : a < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells a = 1) :
    let B := blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 1
    Module.finrank LambdaField (LinearMap.range (Matrix.toLin' B)) =
      if wordY P.cells a = 1 then 1 else 0 := by
  have e : a - a = 0 := Nat.sub_self a
  have he := interval_cast_eq_block (le_refl a) hb.le e
    (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
  have h := proper_single_cut_rank P ha hb hleft hright
  dsimp only
  rw [← he, cast_matrix_rank]
  exact h

/-- Schur-equal profiles have the same sum of private ranks at a common pair of cuts. -/
theorem paired_cut_rank_eq {n n' a ℓ : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur) (ha : 0 < a)
    (hfitP : a + ℓ ≤ Prof.span P) (hfitQ : a + ℓ ≤ Prof.span Q)
    (pL : heightB P.cells (a - 1) = 1) (pR : heightB P.cells (a + ℓ - 1) = 1)
    (prL : heightB P.rotate.cells (a - 1) = 1)
    (prR : heightB P.rotate.cells (a + ℓ - 1) = 1)
    (qL : heightB Q.cells (a - 1) = 1) (qR : heightB Q.cells (a + ℓ - 1) = 1)
    (qrL : heightB Q.rotate.cells (a - 1) = 1)
    (qrR : heightB Q.rotate.cells (a + ℓ - 1) = 1) :
    let read := fun {k : ℕ} (R : Profile k) =>
      blk (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries) a a ℓ
    Module.finrank LambdaField (LinearMap.range (Matrix.toLin' (read P))) +
      Module.finrank LambdaField (LinearMap.range (Matrix.toLin' (read P.rotate))) =
    Module.finrank LambdaField (LinearMap.range (Matrix.toLin' (read Q))) +
      Module.finrank LambdaField (LinearMap.range (Matrix.toLin' (read Q.rotate))) := by
  let read := fun {k : ℕ} (R : Profile k) =>
    blk (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries) a a ℓ
  have hP := private_cut_block_idempotent P ha hfitP pL pR
  have hPr := private_cut_block_idempotent P.rotate ha (by rwa [operator_span_rotate]) prL prR
  have hQ := private_cut_block_idempotent Q ha hfitQ qL qR
  have hQr := private_cut_block_idempotent Q.rotate ha (by rwa [operator_span_rotate]) qrL qrR
  have he := paired_proper_blocks_eq P Q hs a a ℓ
  have ht := congrArg Matrix.trace he
  simp only [Matrix.trace_add] at ht
  change Matrix.trace (read P) + Matrix.trace (read P.rotate) =
    Matrix.trace (read Q) + Matrix.trace (read Q.rotate) at ht
  rw [matrix_trace_eq_finrank_of_idempotent _ hP,
    matrix_trace_eq_finrank_of_idempotent _ hPr,
    matrix_trace_eq_finrank_of_idempotent _ hQ,
    matrix_trace_eq_finrank_of_idempotent _ hQr, ← Nat.cast_add, ← Nat.cast_add] at ht
  exact_mod_cast ht

/-- Both actual mate private ranks have a stationary sum. -/
theorem ribbon_mate_paired_private_rank_any_width {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    let Q := (cellProfile H).2
    let read := fun {n : ℕ} (P : Profile n) (i : ℕ) =>
      blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
        (i * p + χ.ω.width + 1) (i * p + χ.ω.width + 1) (p - χ.ω.width - 1)
    ∀ i < span χ.D,
      Module.finrank LambdaField (LinearMap.range (Matrix.toLin' (read Q i))) +
        Module.finrank LambdaField (LinearMap.range (Matrix.toLin' (read Q.rotate i))) =
      Module.finrank LambdaField (LinearMap.range (Matrix.toLin' (read Q 0))) +
        Module.finrank LambdaField (LinearMap.range (Matrix.toLin' (read Q.rotate 0))) := by
  let Q := (cellProfile H).2
  let w := χ.ω.width
  let ℓ := p - w - 1
  let read := fun {n : ℕ} (P : Profile n) (i : ℕ) =>
    blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      (i * p + w + 1) (i * p + w + 1) ℓ
  have hn := chart_numerics hp.symm hχ
  have hw : w < p := hn.2.2.2.1
  have hM := hn.2.2.1
  have hspan : Prof.span Q = span χ.D * p + w := by
    rw [diagram_profile_operator_span H hH, ← span_eq_of_cellSchur_eq hF hH hS,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1]
  have idem (i : ℕ) (hi : i < span χ.D) :
      read Q i * read Q i = read Q i ∧ read Q.rotate i * read Q.rotate i = read Q.rotate i := by
    have cuts := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
    have hle := Nat.mul_le_mul_right p (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hle
    have fit : i * p + w + 1 + ℓ ≤ Prof.span Q := by dsimp [ℓ]; omega
    have finish : i * p + w + 1 + ℓ - 1 = (i + 1) * p - 1 := by
      dsimp [ℓ]
      rw [Nat.add_mul, one_mul]
      omega
    have q1 : heightB Q.cells (i * p + w + 1 - 1) = 1 := by
      simpa [Q, w] using (diagram_profile_height H hH (i * p + χ.ω.width)).trans cuts.1.1
    have q2 : heightB Q.cells (i * p + w + 1 + ℓ - 1) = 1 := by
      rw [finish]
      exact (diagram_profile_height H hH _).trans cuts.2.1
    have r1 : heightB Q.rotate.cells (i * p + w + 1 - 1) = 1 := by
      have h := (diagram_profile_height (rotate H) (isConnectedSkew_rotate hH)
        (i * p + χ.ω.width)).trans cuts.1.2
      rw [cellProfile_rotate hH] at h
      simpa [Q, w] using h
    have r2 : heightB Q.rotate.cells (i * p + w + 1 + ℓ - 1) = 1 := by
      rw [finish]
      have h := (diagram_profile_height (rotate H) (isConnectedSkew_rotate hH) _).trans cuts.2.2
      rw [cellProfile_rotate hH] at h
      exact h
    exact ⟨private_cut_block_idempotent Q (by omega) fit q1 q2,
      private_cut_block_idempotent Q.rotate (by omega) (by rwa [operator_span_rotate]) r1 r2⟩
  dsimp only
  intro i hi
  have hi' := idem i hi
  have h0 := idem 0 (by omega)
  have ht := ribbon_mate_paired_private_trace_any_width hF hH hS hχ hch hp ribbon i hi
  change Matrix.trace (read Q i) + Matrix.trace (read Q.rotate i) =
    Matrix.trace (read Q 0) + Matrix.trace (read Q.rotate 0) at ht
  rw [matrix_trace_eq_finrank_of_idempotent _ hi'.1,
    matrix_trace_eq_finrank_of_idempotent _ hi'.2,
    matrix_trace_eq_finrank_of_idempotent _ h0.1,
    matrix_trace_eq_finrank_of_idempotent _ h0.2, ← Nat.cast_add, ← Nat.cast_add] at ht
  exact_mod_cast ht

/-- In a one-seat cut window, equal source bits force both mate bits separately. -/
theorem paired_single_cut_bits {n n' a : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur) (ha : 0 < a)
    (hp : a < Prof.span P) (hq : a < Prof.span Q)
    (pL : heightB P.cells (a - 1) = 1) (pR : heightB P.cells a = 1)
    (prL : heightB P.rotate.cells (a - 1) = 1)
    (prR : heightB P.rotate.cells a = 1)
    (qL : heightB Q.cells (a - 1) = 1) (qR : heightB Q.cells a = 1)
    (qrL : heightB Q.rotate.cells (a - 1) = 1)
    (qrR : heightB Q.rotate.cells a = 1)
    (source : wordY P.rotate.cells a = wordY P.cells a) :
    (wordY Q.cells a = 1 ↔ wordY P.cells a = 1) ∧
      (wordY Q.rotate.cells a = 1 ↔ wordY P.cells a = 1) := by
  classical
  have he := paired_cut_rank_eq P Q hs (ℓ := 1) ha (by omega) (by omega) pL
    (by simpa using pR) prL (by simpa using prR) qL (by simpa using qR) qrL
    (by simpa using qrR)
  dsimp only at he
  rw [proper_single_block_rank P ha hp pL pR,
    proper_single_block_rank P.rotate ha (by rwa [operator_span_rotate]) prL prR,
    proper_single_block_rank Q ha hq qL qR,
    proper_single_block_rank Q.rotate ha (by rwa [operator_span_rotate]) qrL qrR, source] at he
  split_ifs at he with hp' hq' hqr' <;> simp_all

/-- A single position between two height-one cuts carries equal boundary bits. -/
theorem words_eq_at_single_cut (B : Diagram) {a : ℕ} (ha : 0 < a)
    (hl : heightB B (a - 1) = 1) (hr : heightB B a = 1) :
    wordX B a = wordY B a := by
  have h := wordHeight_succ (wordX B) (wordY B) (a - 1)
  have he : a - 1 + 1 = a := by omega
  rw [he] at h
  change wordHeight (wordX B) (wordY B) (a - 1) = 1 at hl
  change wordHeight (wordX B) (wordY B) a = 1 at hr
  omega

/-- For a one-seat private band the source and its turned reading have the same bit. -/
theorem ribbon_source_single_turned_bit {F : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F)
    (hp : χ.period = p) (hlen : p - χ.ω.width - 1 = 1)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    wordY (rotate F) (χ.ω.width + 1) = wordY F (χ.ω.width + 1) := by
  let w := χ.ω.width
  let M := span χ.D
  have hn := chart_numerics hp.symm hχ
  have hw : w < p := hn.2.2.2.1
  have hm : 2 ≤ M := hn.2.2.1
  have hpw : p = w + 2 := by omega
  have hspan : span F = M * p + w :=
    (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have hc := ribbon_band_cut_transfer hF hF rfl hχ hch hp ribbon 0 (by omega)
  have hl : heightB F ((w + 1) - 1) = 1 := by simpa [w] using hc.1.1
  have hr : heightB F (w + 1) = 1 := by
    have hc' := hc.2.1
    simpa [w, hpw] using hc'
  have he := words_eq_at_single_cut F (by omega : 0 < w + 1) hl hr
  have hrep := (chart_private_words hχ hch hp (M - 1) (by omega) (w + 1)
    (by omega) (by omega)).1
  have hreflect : span F - (w + 1) = (M - 1) * p + (w + 1) := by
    have hmulp := Nat.sub_add_cancel (show 1 ≤ M by omega)
    have heq : (M - 1) * p + p = M * p := by
      calc
        _ = (M - 1 + 1) * p := by simp [Nat.add_mul]
        _ = M * p := by rw [hmulp]
    omega
  rw [wordY_rotate hF (by omega), hreflect, hrep, he]

/-- When the private band has one seat, both mate readings recover the source bit in every copy. -/
theorem ribbon_mate_single_private_bits {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (hlen : p - χ.ω.width - 1 = 1)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    ∀ i < span χ.D,
      (wordY H (i * p + χ.ω.width + 1) = 1 ↔
        wordY F (χ.ω.width + 1) = 1) ∧
      (wordY (rotate H) (i * p + χ.ω.width + 1) = 1 ↔
        wordY F (χ.ω.width + 1) = 1) := by
  let w := χ.ω.width
  let M := span χ.D
  let P := (cellProfile F).2
  let Q := (cellProfile H).2
  have hn := chart_numerics hp.symm hχ
  have hw : w < p := hn.2.2.2.1
  have hm : 2 ≤ M := hn.2.2.1
  have hpw : p = w + 2 := by omega
  have hs : P.schur = Q.schur := by
    rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH]
    exact hS
  have hspan : span F = M * p + w :=
    (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have hspanH : span H = M * p + w :=
    (span_eq_of_cellSchur_eq hF hH hS).symm.trans hspan
  have hpr : χ.rotate.period = p := chart_turn_period hp
  have hwr : χ.rotate.ω.width = w := MarkedInner.width_rotate _
  have hrr : ∀ j, j < span χ.rotate.D → heightB χ.rotate.D j = 1 := by
    intro j hj
    change j < span (rotate χ.D) at hj
    rw [span_rotate] at hj
    change heightB (rotate χ.D) j = 1
    rw [heightB_rotate_reflect hχ.1 hj]
    exact ribbon _ (by omega)
  have hsource0 := ribbon_source_single_turned_bit hF hχ hch hp hlen ribbon
  intro i hi
  let a := i * p + w + 1
  have ha : 0 < a := by dsimp [a]; omega
  have hle := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
  rw [Nat.add_mul, one_mul] at hle
  have haF : a < span F := by dsimp [a]; omega
  have haH : a < span H := by dsimp [a]; omega
  have pc := ribbon_band_cut_transfer hF hF rfl hχ hch hp ribbon i hi
  have qc := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
  have last : (i + 1) * p - 1 = a := by dsimp [a]; rw [Nat.add_mul, one_mul]; omega
  have before : a - 1 = i * p + w := by dsimp [a]
  have pL : heightB P.cells (a - 1) = 1 := by
    rw [before]
    exact (diagram_profile_height F hF _).trans pc.1.1
  have pR : heightB P.cells a = 1 := by
    rw [← last]
    exact (diagram_profile_height F hF _).trans pc.2.1
  have prL : heightB P.rotate.cells (a - 1) = 1 := by
    rw [before]
    have h := (diagram_profile_height (rotate F) (isConnectedSkew_rotate hF) _).trans pc.1.2
    rw [cellProfile_rotate hF] at h
    exact h
  have prR : heightB P.rotate.cells a = 1 := by
    rw [← last]
    have h := (diagram_profile_height (rotate F) (isConnectedSkew_rotate hF) _).trans pc.2.2
    rw [cellProfile_rotate hF] at h
    exact h
  have qL : heightB Q.cells (a - 1) = 1 := by
    rw [before]
    exact (diagram_profile_height H hH _).trans qc.1.1
  have qR : heightB Q.cells a = 1 := by
    rw [← last]
    exact (diagram_profile_height H hH _).trans qc.2.1
  have qrL : heightB Q.rotate.cells (a - 1) = 1 := by
    rw [before]
    have h := (diagram_profile_height (rotate H) (isConnectedSkew_rotate hH) _).trans qc.1.2
    rw [cellProfile_rotate hH] at h
    exact h
  have qrR : heightB Q.rotate.cells a = 1 := by
    rw [← last]
    have h := (diagram_profile_height (rotate H) (isConnectedSkew_rotate hH) _).trans qc.2.2
    rw [cellProfile_rotate hH] at h
    exact h
  have py : wordY F a = wordY F (w + 1) := by
    simpa [a, Nat.add_assoc] using
      (chart_private_words hχ hch hp i hi (w + 1) (by omega) (by omega)).2
  have pry : wordY (rotate F) a = wordY (rotate F) (w + 1) := by
    have hh := chart_private_words hχ.rotate (TwoRoots.chart_rotate hχ hch) hpr i
      (by change i < span (rotate χ.D); rwa [span_rotate])
      (w + 1) (by rw [hwr]; omega) (by omega)
    simpa [a, Nat.add_assoc] using hh.2
  have source : wordY P.rotate.cells a = wordY P.cells a := by
    have h1 := (diagram_profile_words (rotate F) (isConnectedSkew_rotate hF) a).2
    rw [cellProfile_rotate hF] at h1
    have h2 := (diagram_profile_words F hF a).2
    exact h1.trans (pry.trans (hsource0.trans (py.symm.trans h2.symm)))
  have hr := paired_single_cut_bits P Q hs ha
    (by rw [diagram_profile_operator_span F hF]; exact haF)
    (by rw [diagram_profile_operator_span H hH]; exact haH)
    pL pR prL prR qL qR qrL qrR source
  have hQ := (diagram_profile_words H hH a).2
  have hQr := (diagram_profile_words (rotate H) (isConnectedSkew_rotate hH) a).2
  rw [cellProfile_rotate hH] at hQr
  have hP := (diagram_profile_words F hF a).2
  rw [hQ, hQr, hP, py] at hr
  exact hr

private theorem single_private_repeat_of_bits {B : Diagram} {p w M : ℕ}
    (hB : IsConnectedSkew B) (hp : 0 < p) (hpw : p = w + 2)
    (hM : 0 < M) (hspan : span B = M * p + w)
    (cuts : ∀ i < M, heightB B (i * p + w) = 1 ∧
      heightB B (i * p + w + 1) = 1)
    (bits : ∀ i < M, wordY B (i * p + w + 1) = 1 ↔ wordY B (w + 1) = 1) :
    ∀ l k, k ≤ span B → w < k % p →
      support (wordX B) (wordY B) l k = support (wordX B) (wordY B) l (k % p) := by
  intro l k hk hr
  have hrp := Nat.mod_lt k hp
  have hr' : k % p = w + 1 := by omega
  have hk' : k = k / p * p + (w + 1) := by
    simpa [hr', Nat.mul_comm] using (Nat.div_add_mod k p).symm
  have hi : k / p < M := by
    by_contra hh
    have hm : M ≤ k / p := by omega
    have hmul := Nat.mul_le_mul_right p hm
    omega
  let i := k / p
  have hi0 : 0 < i * p + w + 1 := by omega
  have hybin := (closedWord_wordX_wordY hB).binary_le (show k ≤ span B from hk)
  have h0bin := (closedWord_wordX_wordY hB).binary_le (show w + 1 ≤ span B by
    have hc := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
    omega)
  have hb := bits i hi
  have hy : wordY B (i * p + w + 1) = wordY B (w + 1) := by
    rw [hk'] at hybin
    have ybin : wordY B (i * p + w + 1) = 0 ∨ wordY B (i * p + w + 1) = 1 := by
      simpa [i, Nat.add_assoc] using hybin.2
    rcases ybin with h1 | h1 <;> rcases h0bin.2 with h0 | h0
    · omega
    · have hh := hb.mpr h0; omega
    · have hh := hb.mp h1; omega
    · omega
  have hx := words_eq_at_single_cut B hi0
    (by simpa using (cuts i hi).1) (cuts i hi).2
  have hx0 := words_eq_at_single_cut B (by omega : 0 < w + 1)
    (by simpa using (cuts 0 hM).1) (by simpa using (cuts 0 hM).2)
  rw [hr', hk']
  change support (wordX B) (wordY B) l (i * p + w + 1) =
    support (wordX B) (wordY B) l (w + 1)
  cases l <;> simp only [support]
  · rw [hx, hy, hx0]
  · exact hy

/-- Both directed private observations hold when the private band has one seat. -/
theorem ribbon_mate_single_private_repeat {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (hlen : p - χ.ω.width - 1 = 1)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    (∀ l k, k ≤ span H → χ.ω.width < k % p →
      support (wordX H) (wordY H) l k = support (wordX H) (wordY H) l (k % p)) ∧
    (∀ l k, k ≤ span (rotate H) → χ.ω.width < k % p →
      support (wordX (rotate H)) (wordY (rotate H)) l k =
        support (wordX (rotate H)) (wordY (rotate H)) l (k % p)) := by
  let w := χ.ω.width
  let M := span χ.D
  have hn := chart_numerics hp.symm hχ
  have hw : w < p := hn.2.2.2.1
  have hM : 0 < M := by have := hn.2.2.1; omega
  have hpw : p = w + 2 := by omega
  have hs : span H = M * p + w :=
    (span_eq_of_cellSchur_eq hF hH hS).symm.trans
      (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have ob := ribbon_mate_single_private_bits hF hH hS hχ hch hp hlen ribbon
  have cuts (i : ℕ) (hi : i < M) :
      (heightB H (i * p + w) = 1 ∧ heightB H (i * p + w + 1) = 1) ∧
      (heightB (rotate H) (i * p + w) = 1 ∧ heightB (rotate H) (i * p + w + 1) = 1) := by
    have hc := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
    have he : (i + 1) * p - 1 = i * p + w + 1 := by
      rw [Nat.add_mul, one_mul, hpw]
      omega
    rw [he] at hc
    exact ⟨⟨hc.1.1, hc.2.1⟩, ⟨hc.1.2, hc.2.2⟩⟩
  constructor
  · apply single_private_repeat_of_bits hH (by omega) hpw hM hs (fun i hi => (cuts i hi).1)
    intro i hi
    have h0 := (ob 0 hM).1
    simp only [Nat.zero_mul, zero_add] at h0
    exact ((ob i hi).1).trans h0.symm
  · apply single_private_repeat_of_bits (isConnectedSkew_rotate hH) (by omega) hpw hM
      (by rwa [span_rotate]) (fun i hi => (cuts i hi).2)
    intro i hi
    have h0 := (ob 0 hM).2
    simp only [Nat.zero_mul, zero_add] at h0
    exact ((ob i hi).2).trans h0.symm

/-- With no private positions, both directed private-repeat assertions are vacuous. -/
theorem ribbon_empty_private_repeat {B : Diagram} {p w : ℕ} (hlen : p - w - 1 = 0)
    (hw : w < p) :
    ∀ l k, k ≤ span B → w < k % p →
      support (wordX B) (wordY B) l k = support (wordX B) (wordY B) l (k % p) := by
  intro l k _ hk
  have hmod := Nat.mod_lt k (by omega : 0 < p)
  omega

/-- Both mate private observations hold when the private band has at most one seat. -/
theorem ribbon_mate_short_private_repeat {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (hlen : p - χ.ω.width - 1 ≤ 1)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    (∀ l k, k ≤ span H → χ.ω.width < k % p →
      support (wordX H) (wordY H) l k = support (wordX H) (wordY H) l (k % p)) ∧
    (∀ l k, k ≤ span (rotate H) → χ.ω.width < k % p →
      support (wordX (rotate H)) (wordY (rotate H)) l k =
        support (wordX (rotate H)) (wordY (rotate H)) l (k % p)) := by
  by_cases hz : p - χ.ω.width - 1 = 0
  · have hw := (chart_numerics hp.symm hχ).2.2.2.1
    exact ⟨ribbon_empty_private_repeat hz hw, ribbon_empty_private_repeat hz hw⟩
  · exact ribbon_mate_single_private_repeat hF hH hS hχ hch hp (by omega) ribbon

end SkewRestorationTensor
