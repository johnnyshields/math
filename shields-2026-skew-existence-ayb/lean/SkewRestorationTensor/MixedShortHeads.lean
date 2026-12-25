/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/MixedShortHeads.lean (cited tensor)
import SkewRestorationTensor.NonspanningShortRibbon

/-! # Width-one pulse edges with spanning senders -/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries

/-- The extra term at a spanning sender uses the actual lower-left receiver
entry and the first off-diagonal coefficient of the drive. -/
theorem short_lower_edge_diagonal_full {K : Type*} [Field K]
    (A B : Matrix (Fin 2) (Fin 2) K) (z₀ z₁ : K) :
    let Z : Matrix (Fin 2) (Fin 2) K := !![z₀, 0; z₁, z₀]
    (A * (1 : Matrix (Fin 2) (Fin 2) K) * (1 - B) + Z * B - A * Z) 1 1 =
      A 1 1 * (1 - B 1 1) + z₀ * (B 1 1 - A 1 1) +
        (z₁ - A 1 0) * B 0 1 := by
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.one_apply]
  ring

/-- In a spanning two-seat padded-inverse gauge, the boundary correction
is retained explicitly instead of being dropped. -/
theorem short_spanning_gauge_edge {K : Type*} [Field K]
    (h u v z₀ z₁ : K) (L A : Matrix (Fin 2) (Fin 2) K)
    (C I : Finset (Fin 2))
    (inv : IsPaddedInverse !![1, 0; h, 1] L C I) (hne : L 0 1 ≠ 0) :
    let B := !![1, 0; u, 1] * L * !![1, 0; v, 1]
    let Z : Matrix (Fin 2) (Fin 2) K := !![z₀, 0; z₁, z₀]
    (A * (1 : Matrix (Fin 2) (Fin 2) K) * (1 - B) + Z * B - A * Z) 1 1 =
      A 1 1 * (1 - u * L 0 1) + z₀ * (u * L 0 1 - A 1 1) +
        (z₁ - A 1 0) * L 0 1 := by
  have hg := short_spanning_gauge h u v L C I inv hne
  dsimp only
  rw [short_lower_edge_diagonal_full]
  rw [hg.1, hg.2.1]

/-- Exact pulse readout for a two-seat cut edge, without a restriction on
its sender's spanning corner. -/
theorem short_actual_edge_bottom_full {n a s : ℕ} (P : Profile n)
    (hs : 0 < s) (hfit : a + s + 2 ≤ Prof.span P + 1)
    (hinput : heightB P.cells (s - 1) = 1)
    (hsender : a = 0 ∨ heightB P.cells (a - 1) = 1)
    (hreceiver : a + s + 1 < Prof.span P →
      heightB P.cells (a + s + 1) = 1) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ s)
    let A := blk Q (a + s) (a + s) 2
    let B := blk Q a a 2
    blk (matD D Q) (a + s) a 2 1 1 =
      A 1 1 * (1 - B 1 1) + ext Q s s * (B 1 1 - A 1 1) +
        (coeff (1 + s) (drive Q 1 s) - A 1 0) * B 0 1 := by
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  let D := properDirection m ((X : LambdaField⟦X⟧) ^ s)
  let A := blk Q (a + s) (a + s) 2
  let B := blk Q a a 2
  have h := proper_edge_motion P (1 : LambdaField⟦X⟧) hs (by omega : 0 < 2) hfit hinput hsender
    (by simpa using hreceiver)
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) LambdaField => M 1 1) h
  have ht : Tmat (1 : LambdaField⟦X⟧) 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Tmat]
  have hd := proper_constant_drive_eq_head P (show s ≤ m by omega)
  have hd' : coeff s (drive Q 1 s) = ext Q s s := by
    rw [ext_fin Q ⟨s, by omega⟩ ⟨s, by omega⟩]
    exact hd
  let z₁ := coeff (1 + s) (drive Q 1 s)
  have hZ : Zmat Q 1 s 2 = !![ext Q s s, 0; z₁, ext Q s s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Zmat, z₁, hd']
  simp only [mul_one] at he
  change blk (matD D Q) (a + s) a 2 1 1 =
    (A * Tmat (1 : LambdaField⟦X⟧) 2 * (1 - B) + Zmat Q 1 s 2 * B -
      A * Zmat Q 1 s 2) 1 1 at he
  rw [ht, hZ] at he
  dsimp only
  rw [he]
  exact short_lower_edge_diagonal_full A B (ext Q s s) z₁

/-- The exact readout applies at every adjacent pair of actual mate heads. -/
theorem short_ribbon_mate_edge_bottom_full {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi : i + 1 < span χ.D) :
    let P := (cellProfile H).2
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ p)
    let A := ribbonActualHead P p 1 (i + 1)
    let B := ribbonActualHead P p 1 i
    blk (matD D Q) ((i + 1) * p) (i * p) 2 1 1 =
      A 1 1 * (1 - B 1 1) + ext Q p p * (B 1 1 - A 1 1) +
        (coeff (1 + p) (drive Q 1 p) - A 1 0) * B 0 1 := by
  let P := (cellProfile H).2
  have hp0 : 0 < p := by
    have h := (chart_numerics hp.symm hχ).2.2.2.1
    omega
  have hspan : Prof.span P = span χ.D * p + 1 := by
    rw [diagram_profile_operator_span H hH,
      (span_eq_of_cellSchur_eq hF hH hS).symm,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  have hfit : i * p + p + 2 ≤ Prof.span P + 1 := by
    rw [hspan]
    have hmul := Nat.mul_le_mul_right p (show i + 1 ≤ span χ.D by omega)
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
  have hc := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (i + 1) hi
  have hreceiver : i * p + p + 1 < Prof.span P →
      heightB P.cells (i * p + p + 1) = 1 := by
    intro _
    rw [diagram_profile_height H hH]
    simpa [hw, Nat.add_mul] using hc.1.1
  have he := short_actual_edge_bottom_full P hp0 hfit hinput hsender hreceiver
  simpa [ribbonActualHead, Nat.add_mul] using he

/-- On a nonspanning sender pair, the actual paired pulse gives the
sum of the two diagonal motions, with no endpoint identification. -/
theorem short_ribbon_nonspanning_edge_motion {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi : i + 1 < span χ.D)
    (hz : ribbonActualHead (cellProfile H).2 p 1 i 0 1 = 0)
    (hzr : ribbonActualHead (cellProfile (rotate H)).2 p 1 i 0 1 = 0) :
    let P := (cellProfile H).2
    let R := (cellProfile (rotate H)).2
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let Qr := projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries
    let x j := ribbonActualHead P p 1 j 1 1
    let y j := ribbonActualHead R p 1 j 1 1
    (x (i + 1) * (1 - x i) + ext Q p p * (x i - x (i + 1))) +
      (y (i + 1) * (1 - y i) + ext Qr p p * (y i - y (i + 1))) = 0 := by
  let P := (cellProfile F).2
  let Q := (cellProfile H).2
  have hpR : χ.rotate.period = p := chart_turn_period hp
  have hwR : χ.rotate.ω.width = 1 := (MarkedInner.width_rotate χ.ω).trans hw
  have spanR : span χ.rotate.D = span χ.D := span_rotate
  have ribbonR (j : ℕ) (hj : j < span χ.rotate.D) : heightB χ.rotate.D j = 1 := by
    rw [spanR] at hj
    change heightB (rotate χ.D) j = 1
    rw [heightB_rotate_reflect hχ.1 hj]
    exact ribbon _ (by omega)
  have hSR : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  have hsrc := short_ribbon_source_corners_of_mate_zero hF hH hS hχ hch hp ribbon hw i
    (by omega) hz hzr
  have hF0 := short_ribbon_source_edge_zero hF hχ hch hp ribbon hw i hi hsrc.1
  have hFR0 := short_ribbon_source_edge_zero (isConnectedSkew_rotate hF) hχ.rotate
    (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR i (by rw [spanR]; exact hi) hsrc.2
  have hH0 := short_ribbon_mate_edge_bottom hF hH hS hχ hch hp ribbon hw i hi hz
  have hHR0 := short_ribbon_mate_edge_bottom (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hH) hSR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR
    ribbonR hwR i (by rw [spanR]; exact hi) hzr
  let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ p)
  have hs : P.schur = Q.schur := by
    rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH]
    exact hS
  have hd := operator_span_eq_of_schur_eq P Q hs
  have hpair := paired_proper_derivative_blocks_eq P Q hs D ((i + 1) * p) (i * p) 2
  have read := congrArg (fun T : Matrix (Fin 2) (Fin 2) LambdaField => T 1 1) hpair
  dsimp only at read hF0 hFR0 hH0 hHR0
  simp only [Matrix.add_apply] at read
  rw [cellProfile_rotate hF] at hFR0
  rw [cellProfile_rotate hH] at hHR0
  dsimp only at hFR0 hHR0
  let pulse (n : ℕ) := properDirection n ((X : LambdaField⟦X⟧) ^ p)
  have hDR : pulse (Prof.span P.rotate) = D := congrArg pulse (operator_span_rotate P)
  have hHQ : pulse (Prof.span Q) = D := congrArg pulse hd.symm
  have hHQR : pulse (Prof.span Q.rotate) = D :=
    (congrArg pulse (operator_span_rotate Q)).trans hHQ
  change blk (matD (pulse (Prof.span P.rotate)) _) _ _ 2 1 1 = _ at hFR0
  change blk (matD (pulse (Prof.span Q)) _) _ _ 2 1 1 = _ at hH0
  change blk (matD (pulse (Prof.span Q.rotate)) _) _ _ 2 1 1 = _ at hHR0
  rw [hDR] at hFR0
  rw [hHQ] at hH0
  rw [hHQR] at hHR0
  let observed {n : ℕ} (R : Profile n) : LambdaField :=
    blk (matD D (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries))
      ((i + 1) * p) (i * p) 2 1 1
  change observed P + observed P.rotate = observed Q + observed Q.rotate at read
  change observed P = 0 at hF0
  change observed P.rotate = 0 at hFR0
  rw [hF0, hFR0, zero_add] at read
  dsimp only
  rw [cellProfile_rotate hH]
  change _ + _ = 0
  rw [← hH0, ← hHR0]
  exact read.symm

/-- The paired motion in the complementary binary sector, expressed in
terms of one reading and the difference of the two drive coefficients. -/
theorem short_binary_edge_formula {K : Type*} [Field K]
    (x x' y y' z z' : K) (h : x + y = 1) (h' : x' + y' = 1) :
    (x' * (1 - x) + z * (x - x')) +
      (y' * (1 - y) + z' * (y - y')) =
        x' + x - 2 * x * x' + (z - z') * (x - x') := by
  have hy : y = 1 - x := by linear_combination h
  have hy' : y' = 1 - x' := by linear_combination h'
  rw [hy, hy']
  ring

/-- An exchange across a zero-motion edge forces one of two explicit
drive differences. -/
theorem short_binary_edge_exchange_obstruction {K : Type*} [Field K]
    (x x' y y' z z' : K)
    (hx : x = 0 ∨ x = 1) (hx' : x' = 0 ∨ x' = 1)
    (h : x + y = 1) (h' : x' + y' = 1)
    (motion : (x' * (1 - x) + z * (x - x')) +
      (y' * (1 - y) + z' * (y - y')) = 0) :
    (x' = x ∧ y' = y) ∨ z - z' = 1 ∨ z' - z = 1 := by
  rw [short_binary_edge_formula x x' y y' z z' h h'] at motion
  rcases hx with hx | hx <;> rcases hx' with hx' | hx'
  · left
    constructor
    · linear_combination hx' - hx
    · linear_combination h' - h - hx' + hx
  · right; left
    rw [hx, hx'] at motion
    linear_combination -motion
  · right; right
    rw [hx, hx'] at motion
    linear_combination -motion
  · left
    constructor
    · linear_combination hx' - hx
    · linear_combination h' - h - hx' + hx

/-- An actual nonspanning sender edge in the complementary sector either
preserves both diagonals or has one of the two exceptional physical drive
differences, including when the receiver spans. -/
theorem short_ribbon_nonspanning_edge_exchange_obstruction
    {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi : i + 1 < span χ.D)
    (hz : ribbonActualHead (cellProfile H).2 p 1 i 0 1 = 0)
    (hzr : ribbonActualHead (cellProfile (rotate H)).2 p 1 i 0 1 = 0)
    (hsum : ribbonActualHead (cellProfile H).2 p 1 i 1 1 +
      ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1 = 1) :
    let P := (cellProfile H).2
    let R := (cellProfile (rotate H)).2
    let z := ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) p p
    let zr := ext (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries) p p
    (ribbonActualHead P p 1 (i + 1) 1 1 = ribbonActualHead P p 1 i 1 1 ∧
      ribbonActualHead R p 1 (i + 1) 1 1 = ribbonActualHead R p 1 i 1 1) ∨
      z - zr = 1 ∨ zr - z = 1 := by
  let x j := ribbonActualHead (cellProfile H).2 p 1 j 1 1
  let y j := ribbonActualHead (cellProfile (rotate H)).2 p 1 j 1 1
  have hb (j : ℕ) (hj : j < span χ.D) : x j = 0 ∨ x j = 1 := by
    by_cases hj0 : j = 0
    · subst j
      exact (short_ribbon_mate_head_cases hF hH hS hχ hch hp ribbon hw 1
        (by omega) (by omega)).1
    · have hc := short_ribbon_mate_head_cases hF hH hS hχ hch hp ribbon hw j
        (by omega) hj
      rcases hc.2 with ⟨_, _, hbit⟩ | ⟨hne, _⟩
      · exact hbit
      · have he := (short_head_positive_rows_iff _ _ _).1
          (short_ribbon_mate_spanning_rows hF hH hS hχ hch hp ribbon hw j
            (by omega) hj hne)
        change ribbonActualHead (cellProfile H).2 p 1 j 1 1 = 0 ∨
          ribbonActualHead (cellProfile H).2 p 1 j 1 1 = 1
        rw [he]
        exact hc.1
  have hnext : x (i + 1) + y (i + 1) = 1 := by
    have h1 := short_ribbon_mate_paired_diagonal_stationary hF hH hS hχ hch hp
      ribbon hw (i + 1) hi
    have h0 := short_ribbon_mate_paired_diagonal_stationary hF hH hS hχ hch hp
      ribbon hw i (by omega)
    exact h1.trans (h0.symm.trans hsum)
  exact short_binary_edge_exchange_obstruction _ _ _ _ _ _
    (hb i (by omega)) (hb (i + 1) hi) hsum hnext
    (short_ribbon_nonspanning_edge_motion hF hH hS hχ hch hp ribbon hw i hi hz hzr)

/-- A nonspanning run has stationary actual diagonals when neither
exceptional physical drive difference occurs.  No boundary stationarity
or reflection hypothesis is used. -/
theorem short_ribbon_nonspanning_run_of_drive
    {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (l r : ℕ) (hr : r < span χ.D)
    (zero : ∀ j, l ≤ j → j < r →
      ribbonActualHead (cellProfile H).2 p 1 j 0 1 = 0 ∧
      ribbonActualHead (cellProfile (rotate H)).2 p 1 j 0 1 = 0)
    (hsum : ribbonActualHead (cellProfile H).2 p 1 l 1 1 +
      ribbonActualHead (cellProfile (rotate H)).2 p 1 l 1 1 = 1)
    (hdrive :
      let P := (cellProfile H).2
      let R := (cellProfile (rotate H)).2
      let z := ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) p p
      let zr := ext (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries) p p
      z - zr ≠ 1 ∧ zr - z ≠ 1) :
    ∀ j, l ≤ j → j ≤ r →
      ribbonActualHead (cellProfile H).2 p 1 j 1 1 =
        ribbonActualHead (cellProfile H).2 p 1 l 1 1 ∧
      ribbonActualHead (cellProfile (rotate H)).2 p 1 j 1 1 =
        ribbonActualHead (cellProfile (rotate H)).2 p 1 l 1 1 := by
  intro j hlj
  induction hlj with
  | refl =>
    intro _
    exact ⟨rfl, rfl⟩
  | @step j hlj ih =>
    intro hjr
    have prior := ih (by omega)
    have hz := zero j hlj (by omega)
    have hs : ribbonActualHead (cellProfile H).2 p 1 j 1 1 +
        ribbonActualHead (cellProfile (rotate H)).2 p 1 j 1 1 = 1 := by
      rw [prior.1, prior.2]
      exact hsum
    have edge := short_ribbon_nonspanning_edge_exchange_obstruction
      hF hH hS hχ hch hp ribbon hw j (by omega) hz.1 hz.2 hs
    rcases edge with edge | he | he
    · exact ⟨edge.1.trans prior.1, edge.2.trans prior.2⟩
    · exact False.elim (hdrive.1 he)
    · exact False.elim (hdrive.2 he)

/-- A nonspanning run ending at a spanning stop inherits the initial
diagonals when the physical drive differences are nonexceptional. -/
theorem short_ribbon_run_to_spanning_stop
    {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (l r : ℕ) (hlr : l ≤ r) (hr0 : 0 < r)
    (hr : r < span χ.D)
    (zero : ∀ j, l ≤ j → j < r →
      ribbonActualHead (cellProfile H).2 p 1 j 0 1 = 0 ∧
      ribbonActualHead (cellProfile (rotate H)).2 p 1 j 0 1 = 0)
    (spanning : ribbonActualHead (cellProfile H).2 p 1 r 0 1 ≠ 0 ∨
      ribbonActualHead (cellProfile (rotate H)).2 p 1 r 0 1 ≠ 0)
    (hsum : ribbonActualHead (cellProfile H).2 p 1 l 1 1 +
      ribbonActualHead (cellProfile (rotate H)).2 p 1 l 1 1 = 1)
    (hdrive :
      let P := (cellProfile H).2
      let R := (cellProfile (rotate H)).2
      let z := ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) p p
      let zr := ext (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries) p p
      z - zr ≠ 1 ∧ zr - z ≠ 1) :
    ∀ j, l ≤ j → j ≤ r →
      ribbonActualHead (cellProfile H).2 p 1 j 1 1 =
        ribbonActualHead (cellProfile H).2 p 1 0 1 1 ∧
      ribbonActualHead (cellProfile (rotate H)).2 p 1 j 1 1 =
        ribbonActualHead (cellProfile (rotate H)).2 p 1 0 1 1 := by
  have run := short_ribbon_nonspanning_run_of_drive hF hH hS hχ hch hp ribbon hw
    l r hr zero hsum hdrive
  have stop := short_ribbon_mate_pair_spanning_stationary hF hH hS hχ hch hp
    ribbon hw r hr0 hr spanning
  have base := run r hlr le_rfl
  intro j hlj hjr
  have here := run j hlj hjr
  exact ⟨here.1.trans (base.1.symm.trans stop.1),
    here.2.trans (base.2.symm.trans stop.2)⟩

end SkewRestorationTensor
