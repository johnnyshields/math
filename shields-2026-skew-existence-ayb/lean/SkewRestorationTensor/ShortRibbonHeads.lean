/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ShortRibbonHeads.lean (cited tensor)
import SkewRestorationTensor.RibbonMateHeads
import SkewRestorationTensor.RibbonPrivateCount

/-! # Two-seat cut heads -/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino PowerSeries
open scoped Matrix

/-- An idempotent two-seat head with zero spanning entry has binary diagonal;
otherwise its diagonal entries add to one.  No triangularity is assumed. -/
theorem short_idempotent_upper_cases {K : Type*} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A * A = A) :
    (A 0 1 = 0 ∧ (A 0 0 = 0 ∨ A 0 0 = 1) ∧
      (A 1 1 = 0 ∨ A 1 1 = 1)) ∨
    (A 0 1 ≠ 0 ∧ A 0 0 + A 1 1 = 1) := by
  have h00 := congrArg (fun B : Matrix (Fin 2) (Fin 2) K => B 0 0) hA
  have h01 := congrArg (fun B : Matrix (Fin 2) (Fin 2) K => B 0 1) hA
  have h11 := congrArg (fun B : Matrix (Fin 2) (Fin 2) K => B 1 1) hA
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  by_cases hz : A 0 1 = 0
  · left
    refine ⟨hz, ?_, ?_⟩
    · have h : A 0 0 * (A 0 0 - 1) = 0 := by rw [hz] at h00; linear_combination h00
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    · have h : A 1 1 * (A 1 1 - 1) = 0 := by rw [hz] at h11; linear_combination h11
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
  · right
    refine ⟨hz, ?_⟩
    have h : (A 0 0 + A 1 1 - 1) * A 0 1 = 0 := by linear_combination h01
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hz)

/-- The two-seat block of an actual projection between cuts has the same
classification. -/
theorem short_cut_head_cases {n a : ℕ} (P : Profile n)
    (ha : 0 < a) (hfit : a + 2 ≤ Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1)
    (hright : heightB P.cells (a + 1) = 1) :
    let A := blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2
    (A 0 1 = 0 ∧ (A 0 0 = 0 ∨ A 0 0 = 1) ∧
      (A 1 1 = 0 ∨ A 1 1 = 1)) ∨
    (A 0 1 ≠ 0 ∧ A 0 0 + A 1 1 = 1) := by
  apply short_idempotent_upper_cases
  apply private_cut_block_idempotent P ha hfit hleft
  simpa using hright

/-- At width one, all positive upper-row observations are exactly the
single terminal diagonal observation. -/
theorem short_head_positive_rows_iff {n : ℕ} (P : Profile n) (p i : ℕ) :
    (∀ r c : Fin 2, 0 < r.val → r ≤ c →
      ribbonActualHead P p 1 i r c = ribbonActualHead P p 1 0 r c) ↔
    ribbonActualHead P p 1 i 1 1 = ribbonActualHead P p 1 0 1 1 := by
  constructor
  · intro h
    exact h 1 1 (by decide) (le_refl _)
  · intro h r c hr hrc
    have hr1 : r = 1 := by apply Fin.ext; have := r.isLt; simp only [Fin.val_one]; omega
    have hc1 : c = 1 := by
      apply Fin.ext
      have := c.isLt
      have := Fin.le_def.mp hrc
      simp only [Fin.val_one]
      omega
    simpa [hr1, hc1] using h

/-- A nonzero spanning entry forces an actual two-seat cut projection to
have rank one. -/
theorem short_cut_head_rank_one {n a : ℕ} (P : Profile n)
    (ha : 0 < a) (hfit : a + 2 ≤ Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1)
    (hright : heightB P.cells (a + 1) = 1)
    (hne : blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2 0 1 ≠ 0) :
    Module.finrank LambdaField (LinearMap.range (Matrix.toLin'
      (blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2))) = 1 := by
  let A := blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2
  have hid : A * A = A := private_cut_block_idempotent P ha hfit hleft (by simpa using hright)
  have hc := short_idempotent_upper_cases A hid
  have hd : A 0 0 + A 1 1 = 1 := by
    rcases hc with ⟨hz, _⟩ | ⟨_, h⟩
    · exact False.elim (hne hz)
    · exact h
  have ht := matrix_trace_eq_finrank_of_idempotent A hid
  rw [Matrix.trace_fin_two, hd] at ht
  exact_mod_cast ht.symm

/-- The initial terminal diagonal is binary when its right edge is a cut.
The scalar row is zero, so no left cut is needed. -/
theorem short_initial_diagonal_binary {n : ℕ} (P : Profile n)
    (hfit : 1 < Prof.span P) (hcut : heightB P.cells 1 = 1) :
    ribbonActualHead P 1 1 0 1 1 = 0 ∨ ribbonActualHead P 1 1 0 1 1 = 1 := by
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  let s : Fin (m + 1) := ⟨1, by omega⟩
  have hz : ∀ j, Q 0 j = 0 := padded_projection_row_zero _ _ _ _
    (Prof.isPaddedInverse_properPaddedInverse P) (Prof.properPadded_zero_notMem P)
    constantCoeff_jtSeries
  have he := congrArg (fun A : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField => A s s)
    (proper_projection_idempotent P)
  change (Q * Q) s s = Q s s at he
  rw [Matrix.mul_apply, Finset.sum_eq_single s] at he
  · have h : Q s s * (Q s s - 1) = 0 := by linear_combination he
    have hb : Q s s = 0 ∨ Q s s = 1 := by
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    change ext Q 1 1 = 0 ∨ ext Q 1 1 = 1
    rw [ext_fin Q s s]
    exact hb
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hjl | hjr
    · have hj0 : j = 0 := by
        apply Fin.ext
        have := Fin.lt_def.mp hjl
        change j.val < 1 at this
        simp only [Fin.val_zero]
        omega
      rw [hj0, hz, mul_zero]
    · have hcross : Q s j = 0 := by
        apply proper_proj_crossing_zero P hfit hcut
        · change 1 ≤ 1
          omega
        · have := Fin.lt_def.mp hjr
          change 1 < j.val at this
          exact this
      rw [hcross, zero_mul]
  · simp

/-- At a nonzero spanning corner, matching the positive row is exactly the
complementary first-diagonal condition. -/
theorem short_nonzero_corner_row_iff {K : Type*} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A * A = A)
    (hne : A 0 1 ≠ 0) (d : K) :
    A 1 1 = d ↔ A 0 0 = 1 - d := by
  have h := short_idempotent_upper_cases A hA
  have hsum : A 0 0 + A 1 1 = 1 := by
    rcases h with ⟨hz, _⟩ | ⟨_, hs⟩
    · exact False.elim (hne hz)
    · exact hs
  constructor <;> intro he <;> rw [he] at hsum <;> linear_combination hsum

/-- Transferred ribbon cuts isolate each positive internal width-one mate
head as an actual idempotent block. -/
theorem short_ribbon_mate_internal_idempotent {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi0 : 0 < i) (hi : i < span χ.D) :
    ribbonActualHead (cellProfile H).2 p 1 i * ribbonActualHead (cellProfile H).2 p 1 i =
      ribbonActualHead (cellProfile H).2 p 1 i := by
  let P := (cellProfile H).2
  have hp0 : 0 < p := by
    have h := (chart_numerics hp.symm hχ).2.2.2.1
    omega
  have hs : Prof.span P = span χ.D * p + 1 := by
    rw [diagram_profile_operator_span H hH,
      (span_eq_of_cellSchur_eq hF hH hS).symm,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  have hprev := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (i - 1) (by omega)
  have hcurr := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
  have hl : heightB P.cells (i * p - 1) = 1 := by
    rw [diagram_profile_height H hH]
    have he : i - 1 + 1 = i := Nat.sub_add_cancel (by omega)
    rw [he] at hprev
    exact hprev.2.1
  have hr : heightB P.cells (i * p + 1) = 1 := by
    rw [diagram_profile_height H hH]
    simpa [hw] using hcurr.1.1
  have hfit : i * p + 2 ≤ Prof.span P := by
    rw [hs]
    have hmul := Nat.mul_lt_mul_of_pos_right hi hp0
    omega
  change blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) (i * p) (i * p) 2 *
      blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) (i * p) (i * p) 2 =
    blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) (i * p) (i * p) 2
  exact private_cut_block_idempotent P (Nat.mul_pos hi0 hp0) hfit hl (by simpa using hr)

/-- At every positive internal width-one mate head, a zero corner gives
binary diagonals; a nonzero corner gives complementary diagonals.  The
initial terminal diagonal is binary in either case. -/
theorem short_ribbon_mate_head_cases {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi0 : 0 < i) (hi : i < span χ.D) :
    let A := ribbonActualHead (cellProfile H).2 p 1 i
    let d := ribbonActualHead (cellProfile H).2 p 1 0 1 1
    (d = 0 ∨ d = 1) ∧
      ((A 0 1 = 0 ∧ (A 0 0 = 0 ∨ A 0 0 = 1) ∧
        (A 1 1 = 0 ∨ A 1 1 = 1)) ∨
       (A 0 1 ≠ 0 ∧ A 0 0 + A 1 1 = 1)) := by
  let P := (cellProfile H).2
  have hs : Prof.span P = span χ.D * p + 1 := by
    rw [diagram_profile_operator_span H hH,
      (span_eq_of_cellSchur_eq hF hH hS).symm,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  have hp0 : 0 < p := by
    have h := (chart_numerics hp.symm hχ).2.2.2.1
    omega
  have hM : 2 ≤ span χ.D := (chart_numerics hp.symm hχ).2.2.1
  have hc := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon 0 (by omega)
  have hcut : heightB P.cells 1 = 1 := by
    rw [diagram_profile_height H hH]
    simpa [hw] using hc.1.1
  have hfit : 1 < Prof.span P := by
    rw [hs]
    have hprod := Nat.mul_pos (by omega : 0 < span χ.D) hp0
    omega
  have hbin := short_initial_diagonal_binary P hfit hcut
  constructor
  · simpa [ribbonActualHead] using hbin
  · exact short_idempotent_upper_cases _ (short_ribbon_mate_internal_idempotent
      hF hH hS hχ hch hp ribbon hw i hi0 hi)

/-- Paired upper equality and even equality of both ordered spanning corners
do not alone determine an individual positive diagonal. -/
theorem short_paired_upper_not_ordered :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℚ,
      A * A = A ∧ B * B = B ∧ C * C = C ∧ D * D = D ∧
      A + B = C + D ∧ A 0 1 = C 0 1 ∧ B 0 1 = D 0 1 ∧
      A 1 1 ≠ C 1 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 0]
  refine ⟨A, B, B, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    | norm_num [A, B, Matrix.add_apply]

/-- The paired actual upper-diagonal equality holds without choosing an
ordering for the two readings. -/
theorem short_ribbon_mate_paired_terminal_diagonal {F H : Diagram} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hS : cellSchur F = cellSchur H) (i : ℕ) :
    ribbonActualHead (cellProfile F).2 p 1 i 1 1 +
      ribbonActualHead (cellProfile (rotate F)).2 p 1 i 1 1 =
    ribbonActualHead (cellProfile H).2 p 1 i 1 1 +
      ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1 := by
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) LambdaField => A 1 1)
    (ribbon_mate_paired_heads (p := p) (w := 1) hF hH hS i)
  simpa only [Matrix.add_apply] using h

/-- For a positive internal head with nonzero corner, the missing positive
row observation is precisely a first-diagonal equation. -/
theorem short_ribbon_mate_nonzero_row_iff {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi0 : 0 < i) (hi : i < span χ.D)
    (hne : ribbonActualHead (cellProfile H).2 p 1 i 0 1 ≠ 0) :
    (∀ r c : Fin 2, 0 < r.val → r ≤ c →
      ribbonActualHead (cellProfile H).2 p 1 i r c =
        ribbonActualHead (cellProfile H).2 p 1 0 r c) ↔
    ribbonActualHead (cellProfile H).2 p 1 i 0 0 =
      1 - ribbonActualHead (cellProfile H).2 p 1 0 1 1 := by
  rw [short_head_positive_rows_iff]
  exact short_nonzero_corner_row_iff _ (short_ribbon_mate_internal_idempotent
    hF hH hS hχ hch hp ribbon hw i hi0 hi) hne _
/-- A nonzero internal mate corner has rank one on the actual cut head. -/
theorem short_ribbon_mate_internal_rank_one {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi0 : 0 < i) (hi : i < span χ.D)
    (hne : ribbonActualHead (cellProfile H).2 p 1 i 0 1 ≠ 0) :
    Module.finrank LambdaField (LinearMap.range
      (Matrix.toLin' (ribbonActualHead (cellProfile H).2 p 1 i))) = 1 := by
  let A := ribbonActualHead (cellProfile H).2 p 1 i
  have hid := short_ribbon_mate_internal_idempotent hF hH hS hχ hch hp ribbon hw i hi0 hi
  have hc := short_idempotent_upper_cases A hid
  have hd : A 0 0 + A 1 1 = 1 := by
    rcases hc with ⟨hz, _⟩ | ⟨_, h⟩
    · exact False.elim (hne hz)
    · exact h
  have ht := matrix_trace_eq_finrank_of_idempotent A hid
  rw [Matrix.trace_fin_two, hd] at ht
  exact_mod_cast ht.symm

/-- For width one, the full head inclusion follows from scalar terminal
diagonal observations in the forward and turned readings. -/
theorem short_ribbon_mate_head_of_diagonals {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1)
    (forward : ∀ i, i < span χ.D →
      ribbonActualHead (cellProfile H).2 p 1 i 1 1 =
        ribbonActualHead (cellProfile H).2 p 1 0 1 1)
    (turned : ribbonActualHead (cellProfile (rotate H)).2 p 1 (span χ.D - 1) 1 1 =
      ribbonActualHead (cellProfile (rotate H)).2 p 1 0 1 1) :
    ∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
      support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p) := by
  apply ribbon_mate_head_of_rows hF hH hS hχ hch hp ribbon
  · intro i hi
    rw [hw]
    exact (short_head_positive_rows_iff _ _ _).2 (forward i hi)
  · rw [hw]
    exact (short_head_positive_rows_iff _ _ _).2 turned

/-- A spanning entry in a two-seat padded inverse forces both weak masks
to be singletons. -/
theorem short_spanning_inverse_shape {K : Type*} [Field K]
    (h : K) (L : Matrix (Fin 2) (Fin 2) K) (C I : Finset (Fin 2))
    (inv : IsPaddedInverse !![1, 0; h, 1] L C I) (hne : L 0 1 ≠ 0) :
    L 0 0 = 0 ∧ L 1 0 = 0 ∧ L 1 1 = 0 ∧ L 0 1 * h = 1 := by
  classical
  have hc0 : (0 : Fin 2) ∈ C := by
    by_contra hn
    exact hne (inv.row_eq_zero 0 hn 1)
  have hi1 : (1 : Fin 2) ∈ I := by
    by_contra hn
    exact hne (inv.col_eq_zero 0 1 hn)
  have hi0 : (0 : Fin 2) ∉ I := by
    intro hm
    have he := inv.mul_apply_right 0 1
    rw [inv.right 0 hm 1 hi1] at he
    have hz : L 0 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using he
    exact hne hz
  have hc1 : (1 : Fin 2) ∉ C := by
    intro hm
    have he := inv.mul_apply_left 0 1
    rw [inv.left 0 hc0 1 hm] at he
    have hz : L 0 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using he
    exact hne hz
  have h00 := inv.col_eq_zero 0 0 hi0
  have h10 := inv.col_eq_zero 1 0 hi0
  have h11 := inv.row_eq_zero 1 hc1 1
  refine ⟨h00, h10, h11, ?_⟩
  have he := inv.mul_apply_left 0 0
  rw [inv.left 0 hc0 0 hc0] at he
  simpa [Matrix.mul_apply, Fin.sum_univ_two, h00] using he

/-- Gauging the spanning two-seat inverse preserves its upper corner and
makes the terminal diagonal the product of that corner with the first
coefficient of the inverse left gauge. -/
theorem short_spanning_gauge {K : Type*} [Field K]
    (h u v : K) (L : Matrix (Fin 2) (Fin 2) K) (C I : Finset (Fin 2))
    (inv : IsPaddedInverse !![1, 0; h, 1] L C I) (hne : L 0 1 ≠ 0) :
    let Q := !![1, 0; u, 1] * L * !![1, 0; v, 1]
    Q 0 1 = L 0 1 ∧ Q 1 1 = u * L 0 1 ∧ L 0 1 * h = 1 := by
  obtain ⟨h00, h10, h11, hh⟩ := short_spanning_inverse_shape h L C I inv hne
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h11, hh]

/-- At an initial cut after seat one, the first inverse-gauge coefficient
is the initial inverse diagonal times the first heat coefficient. -/
theorem short_initial_inverse_gauge_coefficient {n : ℕ} (P : Profile n)
    (hfit : 1 < Prof.span P) (hcut : heightB P.cells 1 = 1) :
    let L := Prof.properPaddedInverse P
    let U := unitU (Prof.span P) L jtSeries
    coeff 1 U⁻¹ = L ⟨1, by omega⟩ ⟨1, by omega⟩ * coeff 1 jtSeries := by
  classical
  let m := Prof.span P
  let L := Prof.properPaddedInverse P
  let U := unitU m L jtSeries
  let s : Fin (m + 1) := ⟨1, by omega⟩
  have hrow : (0 : Fin (m + 1)) ∉ Finset.univ.image (Prof.properRow P) := by
    intro hi
    have hx := ((mem_properRow_iff P 0).mp hi).1
    simp [wordX_zero] at hx
  have hcol : ∀ i, L i 0 = 0 :=
    fun i => (Prof.isPaddedInverse_properPaddedInverse P).col_eq_zero i 0 hrow
  have hU0 : constantCoeff U = 1 := Prof.unitU_zero P
  have hU1 : coeff 1 U = -(L s s * coeff 1 jtSeries) := by
    change coeff 1 (1 - ofVec m (L *ᵥ coeffVec m jtSeries)) = _
    simp only [map_sub, coeff_one, ite_eq_right (by decide : 1 ≠ 0), zero_sub]
    rw [coeff_ofVec_of_lt _ (show 1 < m + 1 by omega)]
    congr 1
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single s]
    · simp [coeffVec, s]
    · intro j _ hj
      by_cases hj0 : j = 0
      · rw [hj0, hcol, zero_mul]
      · have hjgt : 1 < j.val := by
          have hjne : j.val ≠ 1 := fun h => hj (Fin.ext (by simpa [s] using h))
          have hjne0 : j.val ≠ 0 := fun h => hj0 (Fin.ext (by simpa using h))
          have := j.isLt
          omega
        have hz : L ⟨1, by omega⟩ j = 0 :=
          proper_inverse_crossing P hfit hcut s j (by change 1 ≤ 1; omega) hjgt
        rw [hz, zero_mul]
    · simp
  have hp : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel U (by rw [hU0]; exact one_ne_zero)
  have hc := congrArg (coeff 1) hp
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp [Finset.sum_range_succ, hU0, hU1, constantCoeff_inv] at hc
  linear_combination hc

/-- The length-two Toeplitz section of a unit series. -/
theorem short_mulMat_two {K : Type*} [Field K] (f : K⟦X⟧)
    (hf : constantCoeff f = 1) :
    mulMat 1 f = !![1, 0; coeff 1 f, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mulMat_apply, hf]

/-- The initial projection diagonal agrees with its proper-inverse diagonal
when the head is cut after seat one. -/
theorem short_initial_projection_diagonal {n : ℕ} (P : Profile n)
    (hfit : 1 < Prof.span P) (hcut : heightB P.cells 1 = 1) :
    ribbonActualHead P 1 1 0 1 1 =
      Prof.properPaddedInverse P ⟨1, by omega⟩ ⟨1, by omega⟩ := by
  classical
  let m := Prof.span P
  let L := Prof.properPaddedInverse P
  let U := unitU m L jtSeries
  let V := valueV m L jtSeries
  let A := prefixBoard (Nat.le_of_lt hfit) L
  have hrow : (0 : Fin (m + 1)) ∉ Finset.univ.image (Prof.properRow P) := by
    intro hi
    have hx := ((mem_properRow_iff P 0).mp hi).1
    simp [wordX_zero] at hx
  have hA00 : A 0 0 = 0 := (Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero 0
    (Prof.properPadded_zero_notMem P) 0
  have hA01 : A 0 1 = 0 := (Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero 0
    (Prof.properPadded_zero_notMem P) _
  have hA10 : A 1 0 = 0 :=
    (Prof.isPaddedInverse_properPaddedInverse P).col_eq_zero _ 0 hrow
  have hU0 : constantCoeff U = 1 := Prof.unitU_zero P
  have hV0 : constantCoeff V = 1 := by
    change constantCoeff (jtSeries * U) = 1
    rw [map_mul, constantCoeff_jtSeries, hU0, one_mul]
  have hUi : constantCoeff U⁻¹ = 1 := by simp [constantCoeff_inv, hU0]
  have hprefix := proper_projection_prefix P hfit hcut
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) LambdaField => M 1 1) hprefix
  change (projOp m L jtSeries) ⟨1, by omega⟩ ⟨1, by omega⟩ =
    projOp 1 A jtSeries 1 1 at hentry
  have hcoeff : mulMat 1 (unitU 1 A jtSeries)⁻¹ = mulMat 1 U⁻¹ := by
    have he := prefix_unitU_coeff (Nat.le_of_lt hfit) L jtSeries
      (proper_inverse_crossing P hfit hcut)
    have h0 : constantCoeff (unitU 1 A jtSeries) ≠ 0 := by
      rw [constantCoeff_unitU]
      · exact one_ne_zero
      · intro j
        fin_cases j <;> simp_all
    have h1 : constantCoeff U ≠ 0 := by rw [hU0]; exact one_ne_zero
    apply mulMat_congr
    intro k hk
    exact SkewRestorationClock.Domino.coeff_inv_congr h0 h1
      (fun j hj => (he j hj).symm) hk
  have hV : mulMat 1 (valueV 1 A jtSeries) = mulMat 1 V := by
    change mulMat 1 (jtSeries * unitU 1 A jtSeries) = mulMat 1 (jtSeries * U)
    rw [mulMat_mul, mulMat_mul]
    congr 1
    apply mulMat_congr
    intro k hk
    exact (prefix_unitU_coeff (Nat.le_of_lt hfit) L jtSeries
      (proper_inverse_crossing P hfit hcut) k hk).symm
  rw [show projOp 1 A jtSeries = mulMat 1 (unitU 1 A jtSeries)⁻¹ *
    A * mulMat 1 (valueV 1 A jtSeries) from projOp_eq A jtSeries,
    hcoeff, hV, short_mulMat_two _ hUi, short_mulMat_two _ hV0] at hentry
  change ext (projOp m L jtSeries) 1 1 = _
  rw [ext_fin (projOp m L jtSeries) ⟨1, by omega⟩ ⟨1, by omega⟩, hentry]
  have hsimp : (!![1, 0; coeff 1 U⁻¹, 1] * A * !![1, 0; coeff 1 V, 1]) 1 1 = A 1 1 := by
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hA01]
  rw [hsimp]
  rfl

private theorem short_interval_cast_eq_block {n a b w : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (he : b - a = w) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField) :
    he ▸ intervalBoard hab hb X = blk X a a (w + 1) := by
  subst w
  ext i j
  change X (intervalSeat hab hb i) (intervalSeat hab hb j) = ext X (a + i.val) (a + j.val)
  exact (ext_fin X (intervalSeat hab hb i) (intervalSeat hab hb j)).symm

private theorem short_cast_inverse {a b : ℕ} (e : a = b)
    (M L : Matrix (Fin (a + 1)) (Fin (a + 1)) LambdaField)
    (C I : Finset (Fin (a + 1))) (h : IsPaddedInverse M L C I) :
    IsPaddedInverse (e ▸ M) (e ▸ L) (e ▸ C) (e ▸ I) := by
  cases e
  exact h

private theorem short_cast_product {a b : ℕ} (e : a = b)
    (P X L Y : Matrix (Fin (a + 1)) (Fin (a + 1)) LambdaField)
    (h : P = X * L * Y) :
    (e ▸ P) = (e ▸ X) * (e ▸ L) * (e ▸ Y) := by
  cases e
  exact h

private theorem short_cast_mulMat {a b : ℕ} (e : a = b) (f : LambdaField⟦X⟧) :
    (e ▸ mulMat a f) = mulMat b f := by
  cases e
  rfl

/-- A nonzero spanning entry in a two-seat cut head forces its positive
diagonal to equal the initial positive diagonal. -/
theorem short_cut_spanning_diagonal_eq_initial {n a : ℕ} (P : Profile n)
    (ha : 0 < a) (hb : a + 1 < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1)
    (hright : heightB P.cells (a + 1) = 1)
    (hinit : heightB P.cells 1 = 1)
    (hne : blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2 0 1 ≠ 0) :
    blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2 1 1 =
      ribbonActualHead P 1 1 0 1 1 := by
  classical
  let m := Prof.span P
  let L := Prof.properPaddedInverse P
  let U := unitU m L jtSeries
  let V := valueV m L jtSeries
  let hab : a ≤ a + 1 := by omega
  have e : a + 1 - a = 1 := by omega
  let A := blk L a a 2
  let B := blk (projOp m L jtSeries) a a 2
  let C := e ▸ intervalSelection hab hb.le (Finset.univ.image (Prof.properCol P))
  let I := e ▸ intervalSelection hab hb.le (Finset.univ.image (Prof.properRow P))
  have hA : IsPaddedInverse (mulMat 1 jtSeries) A C I := by
    have h := short_cast_inverse e _ _ _ _ (proper_inverse_interval P ha hab hb hleft hright)
    rw [short_cast_mulMat, short_interval_cast_eq_block hab hb.le e] at h
    exact h
  have hB : B = mulMat 1 U⁻¹ * A * mulMat 1 V := by
    have h := short_cast_product e _ _ _ _ (proper_interval_projection P ha hab hb hleft hright)
    rw [short_cast_mulMat, short_cast_mulMat, short_interval_cast_eq_block hab hb.le e,
      short_interval_cast_eq_block hab hb.le e] at h
    exact h
  have hB01 : B 0 1 ≠ 0 := hne
  have hU0 : constantCoeff U = 1 := Prof.unitU_zero P
  have hUi : constantCoeff U⁻¹ = 1 := by simp [constantCoeff_inv, hU0]
  have hV0 : constantCoeff V = 1 := by
    change constantCoeff (jtSeries * U) = 1
    rw [map_mul, constantCoeff_jtSeries, hU0, one_mul]
  rw [short_mulMat_two _ constantCoeff_jtSeries] at hA
  rw [short_mulMat_two _ hUi, short_mulMat_two _ hV0] at hB
  have hcorner : A 0 1 ≠ 0 := by
    intro hz
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) LambdaField => M 0 1) hB
    apply hB01
    rw [he]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hz]
  obtain ⟨_, hg, hh⟩ := short_spanning_gauge (coeff 1 jtSeries) (coeff 1 U⁻¹)
    (coeff 1 V) A _ _ hA hcorner
  have hdiag : B 1 1 = coeff 1 U⁻¹ * A 0 1 := by
    rw [hB]
    exact hg
  have hcoeff := short_initial_inverse_gauge_coefficient P (by omega) hinit
  have hstart := short_initial_projection_diagonal P (by omega) hinit
  change coeff 1 U⁻¹ = L ⟨1, by omega⟩ ⟨1, by omega⟩ * coeff 1 jtSeries at hcoeff
  change ribbonActualHead P 1 1 0 1 1 = L ⟨1, by omega⟩ ⟨1, by omega⟩ at hstart
  have heq : B 1 1 = ribbonActualHead P 1 1 0 1 1 := by
    rw [hdiag, hcoeff, hstart]
    calc
      (L ⟨1, by omega⟩ ⟨1, by omega⟩ * coeff 1 jtSeries) * A 0 1 =
          L ⟨1, by omega⟩ ⟨1, by omega⟩ * (A 0 1 * coeff 1 jtSeries) := by ring
      _ = _ := by rw [hh, mul_one]
  exact heq

/-- Every positive internal width-one mate head with a spanning entry has
the required positive upper rows. -/
theorem short_ribbon_mate_spanning_rows {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi0 : 0 < i) (hi : i < span χ.D)
    (hne : ribbonActualHead (cellProfile H).2 p 1 i 0 1 ≠ 0) :
    ∀ r c : Fin 2, 0 < r.val → r ≤ c →
      ribbonActualHead (cellProfile H).2 p 1 i r c =
        ribbonActualHead (cellProfile H).2 p 1 0 r c := by
  let P := (cellProfile H).2
  have hp0 : 0 < p := by
    have h := (chart_numerics hp.symm hχ).2.2.2.1
    omega
  have hs : Prof.span P = span χ.D * p + 1 := by
    rw [diagram_profile_operator_span H hH,
      (span_eq_of_cellSchur_eq hF hH hS).symm,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  have hprev := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (i - 1) (by omega)
  have hcurr := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
  have hfirst := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon 0 (by omega)
  have hl : heightB P.cells (i * p - 1) = 1 := by
    rw [diagram_profile_height H hH]
    have he : i - 1 + 1 = i := Nat.sub_add_cancel (by omega)
    rw [he] at hprev
    exact hprev.2.1
  have hr : heightB P.cells (i * p + 1) = 1 := by
    rw [diagram_profile_height H hH]
    simpa [hw] using hcurr.1.1
  have hinit : heightB P.cells 1 = 1 := by
    rw [diagram_profile_height H hH]
    simpa [hw] using hfirst.1.1
  have hfit : i * p + 1 < Prof.span P := by
    rw [hs]
    have hmul := Nat.mul_lt_mul_of_pos_right hi hp0
    omega
  have he := short_cut_spanning_diagonal_eq_initial P (Nat.mul_pos hi0 hp0)
    hfit hl hr hinit hne
  apply (short_head_positive_rows_iff _ _ _).2
  simpa [ribbonActualHead] using he

/-- A positive internal mate head with nonzero spanning entry is contained
in the initial head support. -/
theorem short_ribbon_mate_spanning_head {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi0 : 0 < i) (hi : i < span χ.D)
    (hne : ribbonActualHead (cellProfile H).2 p 1 i 0 1 ≠ 0) :
    ∀ l r, r ≤ 1 →
      support (wordX H) (wordY H) l (i * p + r) ≤
        support (wordX H) (wordY H) l r := by
  have hrows := short_ribbon_mate_spanning_rows hF hH hS hχ hch hp ribbon hw i hi0 hi hne
  have h := ribbon_mate_internal_head_of_rows hF hH hS hχ hch hp ribbon i hi (by
    rw [hw]
    exact hrows)
  simpa [hw] using h

/-- Once the paired terminal sum is stationary, the spanning member also
forces the other reading's terminal diagonal to be stationary. -/
theorem short_ribbon_mate_spanning_companion {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi0 : 0 < i) (hi : i < span χ.D)
    (hne : ribbonActualHead (cellProfile H).2 p 1 i 0 1 ≠ 0)
    (hsum : ribbonActualHead (cellProfile H).2 p 1 i 1 1 +
        ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1 =
      ribbonActualHead (cellProfile H).2 p 1 0 1 1 +
        ribbonActualHead (cellProfile (rotate H)).2 p 1 0 1 1) :
    ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1 =
      ribbonActualHead (cellProfile (rotate H)).2 p 1 0 1 1 := by
  have he := (short_head_positive_rows_iff _ _ _).1
    (short_ribbon_mate_spanning_rows hF hH hS hχ hch hp ribbon hw i hi0 hi hne)
  rw [he] at hsum
  exact add_left_cancel hsum

/-- A vanishing spanning corner, together with the two outer cuts, creates
the intermediate cut. -/
theorem short_zero_corner_middle_cut {n a : ℕ} (P : Profile n)
    (ha : 0 < a) (hb : a + 1 < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1)
    (hright : heightB P.cells (a + 1) = 1)
    (hz : blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2 0 1 = 0) :
    heightB P.cells a = 1 := by
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  apply height_one_of_no_proper_crossings P (by omega)
  intro r c hr hc
  by_cases hrl : r.val < a
  · exact proper_proj_crossing_zero P (p := a - 1) (by omega) hleft
      (by omega) (by omega)
  · by_cases hcr : a + 1 < c.val
    · exact proper_proj_crossing_zero P hb hright (by omega) hcr
    · have hr' : r.val = a := by omega
      have hc' : c.val = a + 1 := by omega
      change ext Q (a + 0) (a + 1) = 0 at hz
      have he := ext_fin Q r c
      simp only [hr', hc'] at he
      simp only [Nat.add_zero] at hz
      rw [he] at hz
      exact hz

/-- At consecutive cuts, the actual projection diagonal is the selected
proper-column bit. -/
theorem short_single_cut_diagonal_bit {n s : ℕ} (P : Profile n)
    (hs : 0 < s) (hsm : s < Prof.span P)
    (hleft : heightB P.cells (s - 1) = 1)
    (hright : heightB P.cells s = 1) :
    blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) s s 1 0 0 =
      if wordY P.cells s = 1 then 1 else 0 := by
  let B := blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) s s 1
  have hid : B * B = B := private_cut_block_idempotent P hs (by omega) hleft (by simpa using hright)
  have hrank := proper_single_block_rank P hs hsm hleft hright
  have ht := matrix_trace_eq_finrank_of_idempotent B hid
  rw [hrank] at ht
  simpa [Matrix.trace, Matrix.diag] using ht

/-- In a cut-to-cut width-one interval with zero corner, the terminal
projection diagonal is the terminal proper-column bit. -/
theorem short_zero_corner_terminal_bit {n a : ℕ} (P : Profile n)
    (ha : 0 < a) (hb : a + 1 < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1)
    (hright : heightB P.cells (a + 1) = 1)
    (hz : blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2 0 1 = 0) :
    blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2 1 1 =
      if wordY P.cells (a + 1) = 1 then 1 else 0 := by
  have hc := short_zero_corner_middle_cut P ha hb hleft hright hz
  have h := short_single_cut_diagonal_bit P (s := a + 1) (by omega) hb (by simpa using hc) hright
  simpa [SkewRestorationClock.Operators.blk] using h

/-- A width-one cut head whose support at its terminal seat is bounded
by the initial terminal support has a stationary terminal diagonal. -/
theorem short_cut_diagonal_of_support_bound {n a : ℕ} (P : Profile n)
    (ha : 0 < a) (hb : a + 1 < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1)
    (hright : heightB P.cells (a + 1) = 1)
    (hinit : heightB P.cells 1 = 1)
    (hbound : ∀ l, support (wordX P.cells) (wordY P.cells) l (a + 1) ≤
      support (wordX P.cells) (wordY P.cells) l 1) :
    blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2 1 1 =
      ribbonActualHead P 1 1 0 1 1 := by
  by_cases hz : blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2 0 1 = 0
  · have hc := short_zero_corner_middle_cut P ha hb hleft hright hz
    have hs : span P.cells = Prof.span P := by
      simpa [Prof.span] using congrArg Int.toNat P.span_cells
    have hword : ClosedWord (Prof.span P) (wordX P.cells) (wordY P.cells) :=
      hs ▸ closedWord_wordX_wordY P.isConnectedSkew_cells
    have h0 : heightB P.cells 0 = 1 := hword.height_first
    have hstep0 : heightB P.cells 1 = heightB P.cells 0 +
        (wordY P.cells 1 - wordX P.cells 1) := by
      simpa [heightB] using wordHeight_succ (wordX P.cells) (wordY P.cells) 0
    have hstep : heightB P.cells (a + 1) = heightB P.cells a +
        (wordY P.cells (a + 1) - wordX P.cells (a + 1)) :=
      wordHeight_succ (wordX P.cells) (wordY P.cells) a
    have hy := hbound Label.Y
    have hx := hbound Label.X
    change wordY P.cells (a + 1) ≤ wordY P.cells 1 at hy
    change 1 - wordX P.cells (a + 1) ≤ 1 - wordX P.cells 1 at hx
    have hY : wordY P.cells (a + 1) = wordY P.cells 1 := by omega
    have hi := short_single_cut_diagonal_bit P (s := 1) (by omega) (by omega)
      (by simpa using h0) hinit
    have hj := short_zero_corner_terminal_bit P ha hb hleft hright hz
    have hi' : ribbonActualHead P 1 1 0 1 1 =
        if wordY P.cells 1 = 1 then 1 else 0 := by
      simpa [ribbonActualHead, SkewRestorationClock.Operators.blk] using hi
    rw [hj, hi', hY]
  · exact short_cut_spanning_diagonal_eq_initial P ha hb hleft hright hinit hz

set_option maxHeartbeats 1000000 in
-- The closed-word flag and interval projections use different finite board indices.
/-- The supplied width-one ribbon chart has stationary source terminal
diagonals at every internal head. -/
theorem short_ribbon_source_diagonal_stationary {F : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F)
    (hp : χ.period = p) (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi : i < span χ.D) :
    ribbonActualHead (cellProfile F).2 p 1 i 1 1 =
      ribbonActualHead (cellProfile F).2 p 1 0 1 1 := by
  by_cases hi0 : i = 0
  · subst i
    rfl
  · have hi0' : 0 < i := by omega
    let P := (cellProfile F).2
    have hp1 : 1 < p := by
      have h := (chart_numerics hp.symm hχ).2.2.2.1
      omega
    have hp0 : 0 < p := by omega
    have hs : Prof.span P = span χ.D * p + 1 := by
      rw [diagram_profile_operator_span F hF,
        (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
    have hprev := ribbon_band_cut_transfer hF hF rfl hχ hch hp ribbon (i - 1) (by omega)
    have hcurr := ribbon_band_cut_transfer hF hF rfl hχ hch hp ribbon i hi
    have hfirst := ribbon_band_cut_transfer hF hF rfl hχ hch hp ribbon 0 (by omega)
    have hl : heightB P.cells (i * p - 1) = 1 := by
      rw [diagram_profile_height F hF]
      have he : i - 1 + 1 = i := Nat.sub_add_cancel (by omega)
      rw [he] at hprev
      exact hprev.2.1
    have hr : heightB P.cells (i * p + 1) = 1 := by
      rw [diagram_profile_height F hF]
      simpa [hw] using hcurr.1.1
    have hinit : heightB P.cells 1 = 1 := by
      rw [diagram_profile_height F hF]
      simpa [hw] using hfirst.1.1
    have hfit : i * p + 1 < Prof.span P := by
      rw [hs]
      have hmul := Nat.mul_lt_mul_of_pos_right hi hp0
      omega
    have hbound : ∀ l, support (wordX P.cells) (wordY P.cells) l (i * p + 1) ≤
        support (wordX P.cells) (wordY P.cells) l 1 := by
      intro l
      have hfitle : i * p + 1 ≤ span F := by
        rw [← diagram_profile_operator_span F hF]
        exact hfit.le
      have h := (chart_first_period_upper hχ hch hp).1 l (i * p + 1) hfitle
      have hmod : (i * p + 1) % p = 1 := by simp [Nat.mod_eq_of_lt hp1]
      rw [hmod] at h
      have h1 := support_eq_of_words (diagram_profile_words F hF (i * p + 1)) l
      have h2 := support_eq_of_words (diagram_profile_words F hF 1) l
      rw [h1, h2]
      exact h
    have h := short_cut_diagonal_of_support_bound P (Nat.mul_pos hi0' hp0)
      hfit hl hr hinit hbound
    simpa [ribbonActualHead] using h

/-- The paired actual mate terminal-diagonal sum is stationary at width one. -/
theorem short_ribbon_mate_paired_diagonal_stationary {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi : i < span χ.D) :
    ribbonActualHead (cellProfile H).2 p 1 i 1 1 +
      ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1 =
    ribbonActualHead (cellProfile H).2 p 1 0 1 1 +
      ribbonActualHead (cellProfile (rotate H)).2 p 1 0 1 1 := by
  have hpr : χ.rotate.period = p := chart_turn_period hp
  have hwr : χ.rotate.ω.width = 1 := by
    change χ.ω.rotate.width = 1
    rw [MarkedInner.width_rotate, hw]
  have hrr : ∀ j, j < span χ.rotate.D → heightB χ.rotate.D j = 1 := by
    intro j hj
    change j < span (rotate χ.D) at hj
    rw [span_rotate] at hj
    change heightB (rotate χ.D) j = 1
    rw [heightB_rotate_reflect hχ.1 hj]
    exact ribbon _ (by omega)
  have hi' : i < span χ.rotate.D := by
    change i < span (rotate χ.D)
    rwa [span_rotate]
  have hf := short_ribbon_source_diagonal_stationary hF hχ hch hp ribbon hw i hi
  have hr := short_ribbon_source_diagonal_stationary (isConnectedSkew_rotate hF) hχ.rotate
    (TwoRoots.chart_rotate hχ hch) hpr hrr hwr i hi'
  have he := short_ribbon_mate_paired_terminal_diagonal (p := p) hF hH hS i
  have he0 := short_ribbon_mate_paired_terminal_diagonal (p := p) hF hH hS 0
  rw [hf, hr] at he
  exact he.symm.trans he0

/-- If either actual mate reading spans a width-one internal head, both
readings have stationary terminal diagonals there. -/
theorem short_ribbon_mate_pair_spanning_stationary {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi0 : 0 < i) (hi : i < span χ.D)
    (hne : ribbonActualHead (cellProfile H).2 p 1 i 0 1 ≠ 0 ∨
      ribbonActualHead (cellProfile (rotate H)).2 p 1 i 0 1 ≠ 0) :
    ribbonActualHead (cellProfile H).2 p 1 i 1 1 =
        ribbonActualHead (cellProfile H).2 p 1 0 1 1 ∧
      ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1 =
        ribbonActualHead (cellProfile (rotate H)).2 p 1 0 1 1 := by
  have hsum := short_ribbon_mate_paired_diagonal_stationary hF hH hS hχ hch hp ribbon hw i hi
  rcases hne with hf | hr
  · have hforward := (short_head_positive_rows_iff _ _ _).1
      (short_ribbon_mate_spanning_rows hF hH hS hχ hch hp ribbon hw i hi0 hi hf)
    exact ⟨hforward, by rw [hforward] at hsum; exact add_left_cancel hsum⟩
  · have hpr : χ.rotate.period = p := chart_turn_period hp
    have hwr : χ.rotate.ω.width = 1 := by
      change χ.ω.rotate.width = 1
      rw [MarkedInner.width_rotate, hw]
    have hrr : ∀ j, j < span χ.rotate.D → heightB χ.rotate.D j = 1 := by
      intro j hj
      change j < span (rotate χ.D) at hj
      rw [span_rotate] at hj
      change heightB (rotate χ.D) j = 1
      rw [heightB_rotate_reflect hχ.1 hj]
      exact ribbon _ (by omega)
    have hi' : i < span χ.rotate.D := by
      change i < span (rotate χ.D)
      rwa [span_rotate]
    have hSr : cellSchur (rotate F) = cellSchur (rotate H) := by
      simpa only [cellSchur_rotate] using hS
    have hturned := (short_head_positive_rows_iff _ _ _).1
      (short_ribbon_mate_spanning_rows (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hH)
        hSr hχ.rotate (TwoRoots.chart_rotate hχ hch) hpr hrr hwr i hi0 hi' hr)
    exact ⟨by rw [hturned] at hsum; exact add_right_cancel hsum, hturned⟩

/-- Two binary pairs with equal sums are equal up to exchange. -/
theorem short_binary_pairs_unordered {K : Type*} [Field K] [CharZero K]
    {a b c d : K} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (hs : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num at *

/-- Width-one mate terminal diagonals are stationary as an unordered pair.
An exchange can remain only when both actual corners vanish. -/
theorem short_ribbon_mate_diagonals_unordered {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi0 : 0 < i) (hi : i < span χ.D) :
    let a := ribbonActualHead (cellProfile H).2 p 1 i 1 1
    let b := ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1
    let c := ribbonActualHead (cellProfile H).2 p 1 0 1 1
    let d := ribbonActualHead (cellProfile (rotate H)).2 p 1 0 1 1
    (a = c ∧ b = d) ∨
      (a = d ∧ b = c ∧ ribbonActualHead (cellProfile H).2 p 1 i 0 1 = 0 ∧
        ribbonActualHead (cellProfile (rotate H)).2 p 1 i 0 1 = 0) := by
  by_cases hne : ribbonActualHead (cellProfile H).2 p 1 i 0 1 ≠ 0 ∨
      ribbonActualHead (cellProfile (rotate H)).2 p 1 i 0 1 ≠ 0
  · exact Or.inl
      (short_ribbon_mate_pair_spanning_stationary hF hH hS hχ hch hp ribbon hw i hi0 hi hne)
  · have hz : ribbonActualHead (cellProfile H).2 p 1 i 0 1 = 0 ∧
        ribbonActualHead (cellProfile (rotate H)).2 p 1 i 0 1 = 0 := by push Not at hne; exact hne
    have hpr : χ.rotate.period = p := chart_turn_period hp
    have hwr : χ.rotate.ω.width = 1 := by
      change χ.ω.rotate.width = 1
      rw [MarkedInner.width_rotate, hw]
    have hrr : ∀ j, j < span χ.rotate.D → heightB χ.rotate.D j = 1 := by
      intro j hj
      change j < span (rotate χ.D) at hj
      rw [span_rotate] at hj
      change heightB (rotate χ.D) j = 1
      rw [heightB_rotate_reflect hχ.1 hj]
      exact ribbon _ (by omega)
    have hi' : i < span χ.rotate.D := by
      change i < span (rotate χ.D)
      rwa [span_rotate]
    have hSr : cellSchur (rotate F) = cellSchur (rotate H) := by
      simpa only [cellSchur_rotate] using hS
    have hf := short_ribbon_mate_head_cases hF hH hS hχ hch hp ribbon hw i hi0 hi
    have hr := short_ribbon_mate_head_cases (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hH)
      hSr hχ.rotate (TwoRoots.chart_rotate hχ hch) hpr hrr hwr i hi0 hi'
    have hbf : ribbonActualHead (cellProfile H).2 p 1 i 1 1 = 0 ∨
        ribbonActualHead (cellProfile H).2 p 1 i 1 1 = 1 := by
      rcases hf.2 with ⟨_, _, hb⟩ | ⟨hn, _⟩
      · exact hb
      · exact False.elim (hn hz.1)
    have hbr : ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1 = 0 ∨
        ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1 = 1 := by
      rcases hr.2 with ⟨_, _, hb⟩ | ⟨hn, _⟩
      · exact hb
      · exact False.elim (hn hz.2)
    have hsum := short_ribbon_mate_paired_diagonal_stationary hF hH hS hχ hch hp ribbon hw i hi
    rcases short_binary_pairs_unordered hbf hbr hf.1 hr.1 hsum with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h.2, hz.1, hz.2⟩

/-- Vanishing binary edge motion is directed by the binary first-head
coefficient. -/
theorem short_binary_motion_directed {u v z : ℤ}
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) (hz : z = 0 ∨ z = 1)
    (hm : v * (1 - u) + z * (u - v) = 0) :
    (z = 0 → v ≤ u) ∧ (z = 1 → u ≤ v) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases hz with rfl | rfl <;> norm_num at *

/-- A paired binary chain with stationary sums, zero edge motion and
crossed endpoint coefficients has no transitions. -/
theorem short_binary_paired_chain_stationary (M : ℕ) (x y : ℕ → ℤ)
    (hx : ∀ i ≤ M, x i = 0 ∨ x i = 1)
    (hy : ∀ i ≤ M, y i = 0 ∨ y i = 1)
    (hs : ∀ i ≤ M, x i + y i = x M + y M)
    (ex : ∀ i < M, x (i + 1) * (1 - x i) + y M * (x i - x (i + 1)) = 0) :
    ∀ i ≤ M, x i = x M ∧ y i = y M := by
  have hstepX (i : ℕ) (hi : i < M) :
      (y M = 0 → x (i + 1) ≤ x i) ∧ (y M = 1 → x i ≤ x (i + 1)) :=
    short_binary_motion_directed (hx i (by omega)) (hx (i + 1) (by omega)) (hy M le_rfl) (ex i hi)
  have hantiX (h : y M = 0) : ∀ i j, i ≤ j → j ≤ M → x j ≤ x i := by
    intro i j hij
    induction hij with
    | refl => intro _; exact le_rfl
    | @step j hij ih =>
      intro hj
      exact le_trans ((hstepX j (by omega)).1 h) (ih (by omega))
  have hmonoX (h : y M = 1) : ∀ i j, i ≤ j → j ≤ M → x i ≤ x j := by
    intro i j hij
    induction hij with
    | refl => intro _; exact le_rfl
    | @step j hij ih =>
      intro hj
      exact le_trans (ih (by omega)) ((hstepX j (by omega)).2 h)
  intro i hi
  have hxi := hx i hi
  have hyi := hy i hi
  have hsum := hs i hi
  rcases hx M le_rfl with hxm | hxm <;> rcases hy M le_rfl with hym | hym
  · rw [hxm, hym] at hsum ⊢
    rcases hxi with hxi | hxi <;> rcases hyi with hyi | hyi <;> omega
  · have hbound := hmonoX hym i M hi le_rfl
    rw [hxm, hym] at hsum ⊢
    rcases hxi with hxi | hxi <;> rcases hyi with hyi | hyi <;> omega
  · have hbound := hantiX hym i M hi le_rfl
    rw [hxm, hym] at hsum ⊢
    rcases hxi with hxi | hxi <;> rcases hyi with hyi | hyi <;> omega
  · rw [hxm, hym] at hsum ⊢
    rcases hxi with hxi | hxi <;> rcases hyi with hyi | hyi <;> omega

/-- Every binary edge-motion expression is nonnegative. -/
theorem short_binary_motion_nonnegative {u v z : ℤ}
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) (hz : z = 0 ∨ z = 1) :
    0 ≤ v * (1 - u) + z * (u - v) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases hz with rfl | rfl <;> norm_num

/-- Zero paired edge motion suffices: the two binary contributions cannot
cancel. -/
theorem short_binary_paired_motion_stationary (M : ℕ) (x y : ℕ → ℤ)
    (hx : ∀ i ≤ M, x i = 0 ∨ x i = 1)
    (hy : ∀ i ≤ M, y i = 0 ∨ y i = 1)
    (hs : ∀ i ≤ M, x i + y i = x M + y M)
    (edges : ∀ i < M,
      (x (i + 1) * (1 - x i) + y M * (x i - x (i + 1))) +
      (y (i + 1) * (1 - y i) + x M * (y i - y (i + 1))) = 0) :
    ∀ i ≤ M, x i = x M ∧ y i = y M := by
  apply short_binary_paired_chain_stationary M x y hx hy hs
  intro i hi
  have hp := short_binary_motion_nonnegative (hx i (by omega)) (hx (i + 1) (by omega)) (hy M le_rfl)
  have hq := short_binary_motion_nonnegative (hy i (by omega)) (hy (i + 1) (by omega)) (hx M le_rfl)
  have he := edges i hi
  omega

/-- On two-seat heads, the lower-diagonal edge motion has no extra term
when the sender's spanning corner vanishes. -/
theorem short_lower_edge_diagonal {K : Type*} [Field K]
    (A B : Matrix (Fin 2) (Fin 2) K) (z₀ z₁ : K) (hb : B 0 1 = 0) :
    let Z : Matrix (Fin 2) (Fin 2) K := !![z₀, 0; z₁, z₀]
    (A * (1 : Matrix (Fin 2) (Fin 2) K) * (1 - B) + Z * B - A * Z) 1 1 =
      A 1 1 * (1 - B 1 1) + z₀ * (B 1 1 - A 1 1) := by
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.one_apply, hb]
  ring

/-- The actual pulse edge formula at the positive row of a nonspanning
two-seat sender, under the physical input, sender, and receiver cuts. -/
theorem short_actual_edge_bottom {n a s : ℕ} (P : Profile n)
    (hs : 0 < s) (hfit : a + s + 2 ≤ Prof.span P + 1)
    (hinput : heightB P.cells (s - 1) = 1)
    (hsender : a = 0 ∨ heightB P.cells (a - 1) = 1)
    (hreceiver : a + s + 1 < Prof.span P →
      heightB P.cells (a + s + 1) = 1)
    (hz : blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2 0 1 = 0) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ s)
    let A := blk Q (a + s) (a + s) 2
    let B := blk Q a a 2
    blk (matD D Q) (a + s) a 2 1 1 =
      A 1 1 * (1 - B 1 1) + ext Q s s * (B 1 1 - A 1 1) := by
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
  have hsfit : s ≤ m := by omega
  have hd := proper_constant_drive_eq_head P hsfit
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
  exact short_lower_edge_diagonal A B (ext Q s s) z₁ hz

/-- Consecutive cuts in both readings identify the reflected singleton
diagonals of the actual projections. -/
theorem short_actual_reflected_singleton {n s : ℕ} (P : Profile n)
    (hs : 0 < s) (hsm : s < Prof.span P)
    (hleft : heightB P.cells (s - 1) = 1) (hright : heightB P.cells s = 1)
    (hleft' : heightB P.rotate.cells (Prof.span P - s - 1) = 1)
    (hright' : heightB P.rotate.cells (Prof.span P - s) = 1) :
    blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) s s 1 0 0 =
      blk (projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries)
        (Prof.span P - s) (Prof.span P - s) 1 0 0 := by
  let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
  let R := projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries
  have he := proper_cut_head_reflect P hs hsm hleft hright hleft' hright'
  have hm := operator_span_rotate P
  change ext Q (s + 0) (s + 0) =
    ext R (Prof.span P - s + 0) (Prof.span P - s + 0)
  simp only [Nat.add_zero]
  rw [ext_fin Q ⟨s, by omega⟩ ⟨s, by omega⟩,
    ext_fin R ⟨Prof.span P - s, by omega⟩ ⟨Prof.span P - s, by omega⟩]
  exact he

/-- The paired binary-chain argument applies directly over a field of
characteristic zero, including the actual coefficient field. -/
theorem short_field_binary_paired_motion_stationary {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (x y : ℕ → K)
    (hx : ∀ i ≤ M, x i = 0 ∨ x i = 1)
    (hy : ∀ i ≤ M, y i = 0 ∨ y i = 1)
    (hs : ∀ i ≤ M, x i + y i = x M + y M)
    (edges : ∀ i < M,
      (x (i + 1) * (1 - x i) + y M * (x i - x (i + 1))) +
      (y (i + 1) * (1 - y i) + x M * (y i - y (i + 1))) = 0) :
    ∀ i ≤ M, x i = x M ∧ y i = y M := by
  classical
  let xi : ℕ → ℤ := fun i => if x i = 1 then 1 else 0
  let yi : ℕ → ℤ := fun i => if y i = 1 then 1 else 0
  have hcX (i : ℕ) (hi : i ≤ M) : (xi i : K) = x i := by
    rcases hx i hi with h | h <;> simp [xi, h]
  have hcY (i : ℕ) (hi : i ≤ M) : (yi i : K) = y i := by
    rcases hy i hi with h | h <;> simp [yi, h]
  have hbX (i : ℕ) (_hi : i ≤ M) : xi i = 0 ∨ xi i = 1 := by
    simp only [xi]
    split <;> simp
  have hbY (i : ℕ) (_hi : i ≤ M) : yi i = 0 ∨ yi i = 1 := by
    simp only [yi]
    split <;> simp
  have hsum (i : ℕ) (hi : i ≤ M) : xi i + yi i = xi M + yi M := by
    have h : (xi i : K) + (yi i : K) = (xi M : K) + (yi M : K) := by
      rw [hcX i hi, hcY i hi, hcX M le_rfl, hcY M le_rfl]
      exact hs i hi
    exact_mod_cast h
  have hedge (i : ℕ) (hi : i < M) :
      (xi (i + 1) * (1 - xi i) + yi M * (xi i - xi (i + 1))) +
      (yi (i + 1) * (1 - yi i) + xi M * (yi i - yi (i + 1))) = 0 := by
    have h : ((xi (i + 1) : K) * (1 - (xi i : K)) +
        (yi M : K) * ((xi i : K) - (xi (i + 1) : K))) +
        ((yi (i + 1) : K) * (1 - (yi i : K)) +
        (xi M : K) * ((yi i : K) - (yi (i + 1) : K))) = 0 := by
      rw [hcX (i + 1) (by omega), hcX i (by omega), hcY M le_rfl,
        hcY (i + 1) (by omega), hcY i (by omega), hcX M le_rfl]
      exact edges i hi
    exact_mod_cast h
  intro i hi
  obtain ⟨hxi, hyi⟩ := short_binary_paired_motion_stationary M xi yi hbX hbY hsum hedge i hi
  constructor
  · rw [← hcX i hi, ← hcX M le_rfl, hxi]
  · rw [← hcY i hi, ← hcY M le_rfl, hyi]

/-- When both mate corners vanish, the unordered actual corner identity
forces both source corners to vanish as well, including the initial head. -/
theorem short_ribbon_source_corners_of_mate_zero {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi : i < span χ.D)
    (hz : ribbonActualHead (cellProfile H).2 p 1 i 0 1 = 0)
    (hzr : ribbonActualHead (cellProfile (rotate H)).2 p 1 i 0 1 = 0) :
    ribbonActualHead (cellProfile F).2 p 1 i 0 1 = 0 ∧
      ribbonActualHead (cellProfile (rotate F)).2 p 1 i 0 1 = 0 := by
  by_cases hi0 : i = 0
  · subst i
    exact ⟨ribbon_initial_head_row_zero _ _ _ _, ribbon_initial_head_row_zero _ _ _ _⟩
  · have hu := ribbon_mate_internal_corner_unordered hF hH hS hχ hch hp ribbon
      (by rw [hw]; omega) i (by omega) hi
    rw [hw] at hu
    dsimp only at hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.trans hz, h2.trans hzr⟩
    · exact ⟨h1.trans hzr, h2.trans hz⟩

/-- The width-one pulse edge formula on every adjacent pair of mate heads,
including the initial sender. -/
theorem short_ribbon_mate_edge_bottom {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi : i + 1 < span χ.D)
    (hz : ribbonActualHead (cellProfile H).2 p 1 i 0 1 = 0) :
    let P := (cellProfile H).2
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ p)
    let A := ribbonActualHead P p 1 (i + 1)
    let B := ribbonActualHead P p 1 i
    blk (matD D Q) ((i + 1) * p) (i * p) 2 1 1 =
      A 1 1 * (1 - B 1 1) + ext Q p p * (B 1 1 - A 1 1) := by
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
  have he := short_actual_edge_bottom P hp0 hfit hinput hsender hreceiver hz
  simpa [ribbonActualHead, Nat.add_mul] using he

/-- A nonspanning source sender has zero pulse edge derivative: its
terminal diagonal is stationary and binary. -/
theorem short_ribbon_source_edge_zero {F : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F)
    (hp : χ.period = p) (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi : i + 1 < span χ.D)
    (hz : ribbonActualHead (cellProfile F).2 p 1 i 0 1 = 0) :
    let P := (cellProfile F).2
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ p)
    blk (matD D Q) ((i + 1) * p) (i * p) 2 1 1 = 0 := by
  let P := (cellProfile F).2
  have hm : 2 ≤ span χ.D := (chart_numerics hp.symm hχ).2.2.1
  have hb := (short_ribbon_mate_head_cases hF hF rfl hχ hch hp ribbon hw 1 (by omega) (by omega)).1
  have h0 := short_ribbon_source_diagonal_stationary hF hχ hch hp ribbon hw i (by omega)
  have h1 := short_ribbon_source_diagonal_stationary hF hχ hch hp ribbon hw (i + 1) hi
  have he := short_ribbon_mate_edge_bottom hF hF rfl hχ hch hp ribbon hw i hi hz
  dsimp only at he ⊢
  rw [h0, h1, sub_self, mul_zero, add_zero] at he
  have hzero : ribbonActualHead P p 1 0 1 1 * (1 - ribbonActualHead P p 1 0 1 1) = 0 := by
    rcases hb with hb | hb
    · rw [hb, zero_mul]
    · rw [hb, sub_self, mul_zero]
  exact he.trans hzero

end SkewRestorationTensor
