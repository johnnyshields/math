/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellH8Assembly
import SkewRestorationBash.OrdinaryRegularMarkedWindow
import SkewRestorationBash.OrdinaryConnectedWindowAtlas
import SkewRestorationBash.OrdinaryOneTailEntrance
import SkewRestorationBash.OrdinaryBalancedMarkedWords
import SkewRestorationBash.DoubleFreeHeadPorts

/-!
# Full-span corner return for a pair of free heads

The original paired matrix is compared at one actual full-width pole. In
one direction the residue is zero or the complete connected tensor. Its
corner counts the occurrences, not their individual gauges. For a single
occurrence, subtract the returned native board to recover the other full
weak board, even when that other board is split or nonspanning.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField)
open SkewAreaInduction (PhysicalCoframeField)

noncomputable section

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "Kphys" => PhysicalCoframeField
local notation "PoleMat" => Matrix Seat Seat Kphys
local notation "ResidueMat" => Matrix Seat Seat Low
local notation "Gauge" => (PowerSeries (Polynomial Low))ˣ

/-- One complete weak head, read in ascending physical coordinates on both
lists. A unit is a retained position on each list, not an empty row. -/
structure DoubleFreeHeadBoard (w : ℕ) where
  size : ℕ
  board : BiasBoard w size

/-- Equality of the two entire physical flag ranges. -/
def DoubleFreeHeadBoard.SameFlags (A B : DoubleFreeHeadBoard w) : Prop :=
  Set.range A.board.rows = Set.range B.board.rows ∧
    Set.range A.board.cols = Set.range B.board.cols

private def headPoleWindow (B : DoubleFreeHeadBoard w) (g : Gauge) : PoleMat :=
  secondPoleHead B.board (markedCapRawEval w) g

private def headResidueGauge (α : Low) (g : Gauge) : (PowerSeries Low)ˣ :=
  Units.map (PowerSeries.map (Polynomial.evalRingHom α)).toMonoidHom g

private theorem head_residue_gauge_one (α : Low) (g : Gauge)
    (hg : PowerSeries.constantCoeff (g : PowerSeries (Polynomial Low)) = 1) :
    PowerSeries.constantCoeff (headResidueGauge α g : PowerSeries Low) = 1 := by
  change PowerSeries.constantCoeff (PowerSeries.map (Polynomial.evalRingHom α)
    (g : PowerSeries (Polynomial Low))) = 1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, map_one]

/-- A connected pole receipt tied to the actual two complete head lists. -/
structure DoubleFreeConnectedRead (α : Low) (g : Gauge) (B : DoubleFreeHeadBoard w) where
  size : ℕ
  diagram : BetaDiagram (size + 1)
  pole : ConnectedMarkedPole (w := w) diagram (headResidueGauge α g) α (headPoleWindow B g)
  rows : ∀ x : Seat, x ∈ Set.range B.board.rows ↔ (x.val : ℤ) ∈ Set.range diagram.row
  cols : ∀ x : Seat, x ∈ Set.range B.board.cols ↔ (x.val : ℤ) ∈ Set.range diagram.col

/-- The only two observations needed at a chosen full-width pole. The regular
case is not identified with an empty board. -/
inductive DoubleFreePoleObservation (α : Low) (g : Gauge) (B : DoubleFreeHeadBoard w) : Type
  | regular (clear : HasClearedLiveMatrix (markedCapRawEval w) α (headPoleWindow B g) 0)
  | occupied (read : DoubleFreeConnectedRead α g B)

private theorem head_pole_atlas_numeric_flags {r : ℕ} (f : Fin (r + 1) → Seat)
    (b : Fin (r + 1) → ℤ) (h : ∀ i, b i = ((f i.rev).val : ℤ)) (x : Seat) :
    x ∈ Set.range f ↔ (x.val : ℤ) ∈ Set.range b := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    rw [h, Fin.rev_rev, hi]
  · rintro ⟨i, hi⟩
    exact ⟨i.rev, Fin.ext (by exact_mod_cast (h i).symm.trans hi)⟩

private theorem double_free_connected_of_border {α : Low} {g : Gauge}
    (B : DoubleFreeHeadBoard w) (hw : 0 < w)
    (S : SecondPoleBorderReceipt (w := w) α (headResidueGauge α g) (headPoleWindow B g))
    (hr : Set.range S.board.rows = Set.range B.board.rows)
    (hc : Set.range S.board.cols = Set.range B.board.cols) :
    Nonempty (DoubleFreeConnectedRead α g B) := by
  obtain ⟨D, hR, hC, ⟨P⟩⟩ := ordinary_connected_atlas_of_occupied_window hw S
  refine ⟨⟨S.size, D, P, ?_, ?_⟩⟩
  · intro x
    rw [← hr]
    exact head_pole_atlas_numeric_flags S.board.rows D.row hR x
  · intro x
    rw [← hc]
    exact head_pole_atlas_numeric_flags S.board.cols D.col hC x

/-- The anchored pole observation keeps its literal input flag ranges
through the connected atlas. The chosen gauge polynomial has not been
recovered from the matrix equality. -/
theorem double_free_observation_of_ordered_read {α : Low} {g : Gauge}
    (B : DoubleFreeHeadBoard w) (hw : 0 < w)
    (o : SecondPoleHeadObservation α (headResidueGauge α g)
      (secondPoleHead B.board (noTailTopEval w) g) (headPoleWindow B g))
    (h : o.HasFlagRanges (Set.range B.board.rows) (Set.range B.board.cols)) :
    Nonempty (DoubleFreePoleObservation α g B) := by
  cases o with
  | regular _ hP => exact ⟨.regular hP⟩
  | occupied r l hA hP hr hl hcoe S =>
    have h' : Set.range S.board.rows = Set.range B.board.rows ∧
        Set.range S.board.cols = Set.range B.board.cols := h
    obtain ⟨P⟩ := double_free_connected_of_border B hw S h'.1 h'.2
    exact ⟨.occupied P⟩

/-- A genuine full extreme corner forces an occupied observation and
returns the entire connected atlas of that same weak head. -/
theorem double_free_connected_of_full_corner {α : Low} {g : Gauge}
    (B : DoubleFreeHeadBoard w) (hw : 0 < w)
    (o : SecondPoleHeadObservation α (headResidueGauge α g)
      (secondPoleHead B.board (noTailTopEval w) g) (headPoleWindow B g))
    (h : o.HasFlagRanges (Set.range B.board.rows) (Set.range B.board.cols))
    (hCorner : secondPoleHead B.board (noTailTopEval w) g 0 (Fin.last w) =
      -(noTailTopEval w (Polynomial.X - Polynomial.C α))⁻¹) :
    Nonempty (DoubleFreeConnectedRead α g B) := by
  cases o with
  | regular hA _ => exact (ordinary_spanning_full_corner_excludes_regular hw α hCorner hA).elim
  | occupied r l hA hP hr hl hcoe S =>
    have h' : Set.range S.board.rows = Set.range B.board.rows ∧
        Set.range S.board.cols = Set.range B.board.cols := h
    exact double_free_connected_of_border B hw S h'.1 h'.2

/-- Off the selected full corner the entire normalized head has zero
cleared residue, even if it spans at another root. -/
theorem double_free_off_corner_regular {α : Low} {g : Gauge}
    (B : DoubleFreeHeadBoard w)
    (o : SecondPoleHeadObservation α (headResidueGauge α g)
      (secondPoleHead B.board (noTailTopEval w) g) (headPoleWindow B g))
    (h : secondPoleHead B.board (noTailTopEval w) g 0 (Fin.last w) ≠
      -(noTailTopEval w (Polynomial.X - Polynomial.C α))⁻¹) :
    HasClearedLiveMatrix (markedCapRawEval w) α (headPoleWindow B g) 0 := by
  cases o with
  | regular _ hP => exact hP
  | occupied r l hA hP hr hl hcoe S => exact (h hcoe).elim

private theorem pole_atlas_ranges {r s : ℕ} {D : BetaDiagram (r + 1)}
    {E : BetaDiagram (s + 1)} (h : r = s ∧ HEq D E) :
    Set.range D.row = Set.range E.row ∧ Set.range D.col = Set.range E.col := by
  obtain ⟨hs, he⟩ := h
  subst s
  have hDE : D = E := eq_of_heq he
  rw [hDE]
  exact ⟨rfl, rfl⟩

private theorem pole_same_flags {α : Low} {g : Gauge} {A B : DoubleFreeHeadBoard w}
    (X : DoubleFreeConnectedRead α g A) (Y : DoubleFreeConnectedRead α g B)
    (h : X.size = Y.size ∧ HEq X.diagram Y.diagram) : A.SameFlags B := by
  obtain ⟨hrow, hcol⟩ := pole_atlas_ranges h
  constructor
  · ext x
    exact (X.rows x).trans (hrow ▸ (Y.rows x).symm)
  · ext x
    exact (X.cols x).trans (hcol ▸ (Y.cols x).symm)

private theorem h8_weak_inverse_eq_of_flags {raw : PoleMat} (A B : OrdinaryGapBoard raw)
    (hR : A.rows = B.rows) (hC : A.cols = B.cols) : A.physicalInverse = B.physicalInverse := by
  apply A.solve_unique
  · exact fun _ hi _ => A.output_absent hi
  · exact fun _ hi _ => B.output_absent (hC ▸ hi)
  · intro i hi j
    rw [A.row_equation hi, B.row_equation (hR ▸ hi)]

private theorem h8_inverse_normalization_injective (G : PoleMatˣ) :
    Function.Injective (normalizedInverse G) := by
  intro X Y h
  have he (U : PoleMat) : normalizedInverse G⁻¹ (normalizedInverse G U) = U := by
    change (↑((G⁻¹)⁻¹) : PoleMat) * ((↑G⁻¹ : PoleMat) * U * (↑G : PoleMat)) *
      (↑G⁻¹ : PoleMat) = U
    rw [inv_inv]
    calc
      _ = ((G : PoleMat) * (↑G⁻¹ : PoleMat)) * U *
          ((G : PoleMat) * (↑G⁻¹ : PoleMat)) := by simp only [Matrix.mul_assoc]
      _ = U := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
  simpa only [he] using congrArg (normalizedInverse G⁻¹) h

/-- In one directed gauge, projected equality is equivalent to literal
weak-board equality, without any spanning or residue hypothesis. -/
theorem double_free_window_eq_iff_flags (A B : DoubleFreeHeadBoard w) (g : Gauge) :
    headPoleWindow A g = headPoleWindow B g ↔ A.SameFlags B := by
  obtain ⟨U, hU, hPU⟩ := ordinary_physical_weak_head_of_bias_board A.board g
  obtain ⟨V, hV, hPV⟩ := ordinary_physical_weak_head_of_bias_board B.board g
  change secondPoleHead A.board (markedCapRawEval w) g =
    secondPoleHead B.board (markedCapRawEval w) g ↔ A.SameFlags B
  rw [← hPU, ← hPV]
  constructor
  · intro h
    obtain ⟨hr, hc⟩ := ordinary_board_flags_eq_of_inverse_eq U V
      (h8_inverse_normalization_injective _ h)
    constructor
    · ext x
      exact (hU x).1.symm.trans (by rw [hr]; exact (hV x).1)
    · ext x
      exact (hU x).2.symm.trans (by rw [hc]; exact (hV x).2)
  · rintro ⟨hr, hc⟩
    apply congrArg (normalizedInverse _)
    apply h8_weak_inverse_eq_of_flags
    · exact Finset.ext fun x => (hU x).1.trans (by rw [hr]; exact (hV x).1.symm)
    · exact Finset.ext fun x => (hU x).2.trans (by rw [hc]; exact (hV x).2.symm)

private def DoubleFreePoleObservation.residue {α : Low} {g : Gauge} {B : DoubleFreeHeadBoard w}
    (P : DoubleFreePoleObservation α g B) : ResidueMat :=
  match P with
  | .regular _ => 0
  | .occupied A => -A.pole.tensor

private theorem DoubleFreePoleObservation.cleared {α : Low} {g : Gauge}
    {B : DoubleFreeHeadBoard w} (P : DoubleFreePoleObservation α g B) :
    HasClearedLiveMatrix (markedCapRawEval w) α (headPoleWindow B g) P.residue := by
  cases P with
  | regular h => exact h
  | occupied A => exact A.pole.residue

private theorem double_free_tensor_corner {α : Low} {g : Gauge} {B : DoubleFreeHeadBoard w}
    (A : DoubleFreeConnectedRead α g B)
    (hg : PowerSeries.constantCoeff (g : PowerSeries (Polynomial Low)) = 1) :
    (-A.pole.tensor) 0 (Fin.last w) = -1 := by
  have hUnit := head_residue_gauge_one α g hg
  have hr : PowerSeries.constantCoeff A.pole.right = 1 := by
    apply (algebraMap Low Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      SkewAreaInduction.physicalCoframe_coeff_zero, map_one] using A.pole.right_coeff (0 : Seat)
  have hl : PowerSeries.constantCoeff A.pole.left = 1 := by
    apply (algebraMap Low Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      SkewAreaInduction.physicalCoframe_coeff_zero, map_one] using A.pole.left_coeff (0 : Seat)
  have hi : PowerSeries.constantCoeff (↑(headResidueGauge α g)⁻¹ : PowerSeries Low) = 1 := by
    simpa only [map_mul, hUnit, mul_one, map_one] using
      congrArg (fun P : PowerSeries Low => PowerSeries.constantCoeff P)
        (Units.inv_mul (headResidueGauge α g))
  simp only [ConnectedMarkedPole.tensor, ConnectedMarkedPole.output, ConnectedMarkedPole.input,
    coframeTensor, Matrix.neg_apply, Matrix.vecMulVec_apply, coframeColumn, coframeRow,
    Fin.rev_last, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    hi, hUnit, hr, hl, one_mul]

private theorem double_free_pairs_residue {α : Low} {A B C D : PoleMat} {X Y Z W : ResidueMat}
    (hw : 0 < w) (hA : HasClearedLiveMatrix (markedCapRawEval w) α A X)
    (hB : HasClearedLiveMatrix (markedCapRawEval w) α B Y)
    (hC : HasClearedLiveMatrix (markedCapRawEval w) α C Z)
    (hD : HasClearedLiveMatrix (markedCapRawEval w) α D W) (hPair : A + B = C + D) :
    X + Y = Z + W := by
  have h := cleared_live_matrix_add (markedCapRawEval w) α hA hB
  rw [hPair] at h
  exact cleared_live_matrix_unique (markedCapRawEval w) (marked_cap_raw_eval_injective hw) α h
    (cleared_live_matrix_add (markedCapRawEval w) α hC hD)

/-- The native common gap supplies a common tensor at the chosen full-span
pole. The alternative tables need only be regular at this pole, not
nonspanning. In particular the chosen table can be the zero table. -/
theorem double_free_native_common_tensor {α : Low} {g h : Gauge}
    {L R L' R' : DoubleFreeHeadBoard w} (hw : 0 < w)
    (A : DoubleFreeConnectedRead α g L) (B : DoubleFreeConnectedRead α h R)
    (hL : HasClearedLiveMatrix (markedCapRawEval w) α (headPoleWindow L' g) 0)
    (hR : HasClearedLiveMatrix (markedCapRawEval w) α (headPoleWindow R' h) 0)
    (hSwap : headPoleWindow L g + headPoleWindow R' h =
      headPoleWindow L' g + headPoleWindow R h) : A.pole.tensor = B.pole.tensor := by
  apply neg_injective
  have he := double_free_pairs_residue hw A.pole.residue hR hL B.pole.residue hSwap
  change -A.pole.tensor + (0 : ResidueMat) = 0 + -B.pole.tensor at he
  simpa only [add_zero, zero_add] using he

set_option maxHeartbeats 600000 in
-- The four physical residue matrices are matched at the same independent raw.
/-- Two selected full-span source heads force two actual occurrences. The
common native tensor returns the complete flags of each mate in its own
same-read gauge. -/
theorem double_free_two_full_span_heads {α : Low} {g h : Gauge}
    {A B L R L' R' : DoubleFreeHeadBoard w} (hw : 0 < w)
    (hg : PowerSeries.constantCoeff (g : PowerSeries (Polynomial Low)) = 1)
    (hh : PowerSeries.constantCoeff (h : PowerSeries (Polynomial Low)) = 1)
    (X : DoubleFreePoleObservation α g A) (Y : DoubleFreePoleObservation α h B)
    (U : DoubleFreeConnectedRead α g L) (V : DoubleFreeConnectedRead α h R)
    (hL : HasClearedLiveMatrix (markedCapRawEval w) α (headPoleWindow L' g) 0)
    (hR : HasClearedLiveMatrix (markedCapRawEval w) α (headPoleWindow R' h) 0)
    (hSwap : headPoleWindow L g + headPoleWindow R' h =
      headPoleWindow L' g + headPoleWindow R h)
    (hPair : headPoleWindow A g + headPoleWindow B h = headPoleWindow L g + headPoleWindow R h) :
    A.SameFlags L ∧ B.SameFlags R := by
  have hRes := double_free_pairs_residue hw X.cleared Y.cleared U.pole.residue V.pole.residue hPair
  have hCorner := congrArg (fun M : ResidueMat => M 0 (Fin.last w)) hRes
  change (X.residue + Y.residue) 0 (Fin.last w) =
    (-U.pole.tensor + -V.pole.tensor) 0 (Fin.last w) at hCorner
  rw [Matrix.add_apply, Matrix.add_apply, double_free_tensor_corner U hg,
    double_free_tensor_corner V hh] at hCorner
  cases X <;> cases Y
  · simp only [DoubleFreePoleObservation.residue, Matrix.zero_apply, zero_add] at hCorner
    norm_num at hCorner
  · rename_i _ Y
    simp only [DoubleFreePoleObservation.residue, Matrix.zero_apply, zero_add,
      double_free_tensor_corner Y hh] at hCorner
    norm_num at hCorner
  · rename_i X _
    simp only [DoubleFreePoleObservation.residue, Matrix.zero_apply, add_zero,
      double_free_tensor_corner X hg] at hCorner
    norm_num at hCorner
  · rename_i X Y
    have he := double_free_native_common_tensor hw U V hL hR hSwap
    obtain ⟨h₁, h₂⟩ := ordinary_connected_heads_of_doubled_residue (head_residue_gauge_one α g hg)
      (head_residue_gauge_one α h hh) X.pole Y.pole U.pole V.pole hPair he hw
    exact ⟨pole_same_flags X U h₁, pole_same_flags Y V h₂⟩

set_option maxHeartbeats 650000 in
-- Both placements of the one selected native pole share one complete matrix sum.
/-- One selected full-span source head forces exactly one actual occurrence.
Use the common native gap if it lands in the other direction, then recover
the remaining complete weak flags from exact matrix subtraction. -/
theorem double_free_one_full_span_head {α : Low} {g h : Gauge}
    {A B L R L' R' : DoubleFreeHeadBoard w} (hw : 0 < w)
    (hg : PowerSeries.constantCoeff (g : PowerSeries (Polynomial Low)) = 1)
    (hh : PowerSeries.constantCoeff (h : PowerSeries (Polynomial Low)) = 1)
    (X : DoubleFreePoleObservation α g A) (Y : DoubleFreePoleObservation α h B)
    (U : DoubleFreeConnectedRead α g L) (V : DoubleFreeConnectedRead α h R)
    (hL : HasClearedLiveMatrix (markedCapRawEval w) α (headPoleWindow L' g) 0)
    (hR : HasClearedLiveMatrix (markedCapRawEval w) α (headPoleWindow R' h) 0)
    (hSwap : headPoleWindow L g + headPoleWindow R' h =
      headPoleWindow L' g + headPoleWindow R h)
    (hPair : headPoleWindow A g + headPoleWindow B h = headPoleWindow L g + headPoleWindow R' h) :
    (A.SameFlags L ∧ B.SameFlags R') ∨ (A.SameFlags L' ∧ B.SameFlags R) := by
  have hRes := double_free_pairs_residue hw X.cleared Y.cleared U.pole.residue hR hPair
  have hCorner := congrArg (fun M : ResidueMat => M 0 (Fin.last w)) hRes
  change (X.residue + Y.residue) 0 (Fin.last w) =
    (-U.pole.tensor + (0 : ResidueMat)) 0 (Fin.last w) at hCorner
  rw [Matrix.add_apply, add_zero, double_free_tensor_corner U hg] at hCorner
  cases X <;> cases Y
  · simp only [DoubleFreePoleObservation.residue, Matrix.zero_apply, zero_add] at hCorner
    norm_num at hCorner
  · rename_i hA Y
    have hPair' := hPair.trans hSwap
    have hAtlas := ordinary_connected_head_of_single_residue (head_residue_gauge_one α h hh)
      Y.pole V.pole hA hL (by simpa only [add_comm] using hPair') hw
    have hY := pole_same_flags Y V hAtlas
    have heY := (double_free_window_eq_iff_flags B R h).2 hY
    have heX : headPoleWindow A g = headPoleWindow L' g :=
      add_right_cancel (by simpa only [heY] using hPair')
    exact Or.inr ⟨(double_free_window_eq_iff_flags A L' g).1 heX, hY⟩
  · rename_i X hB
    have hAtlas := ordinary_connected_head_of_single_residue (head_residue_gauge_one α g hg)
      X.pole U.pole hB hR hPair hw
    have hX := pole_same_flags X U hAtlas
    have heX := (double_free_window_eq_iff_flags A L g).2 hX
    have heY : headPoleWindow B h = headPoleWindow R' h :=
      add_left_cancel (by simpa only [heX] using hPair)
    exact Or.inl ⟨hX, (double_free_window_eq_iff_flags B R' h).1 heY⟩
  · rename_i X Y
    simp only [DoubleFreePoleObservation.residue, double_free_tensor_corner X hg,
      double_free_tensor_corner Y hh] at hCorner
    norm_num at hCorner

section Ambient

private theorem double_free_whole_flag_order {D : Diagram} {n : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    let P := (cellProfile D).2
    let r := wholeProperRows P ht
    let c := wholeProperCols P ht
    StrictAnti r ∧ StrictAnti c ∧ (∀ i, c i ≤ r i) := by
  let P := (cellProfile D).2
  let r := wholeProperRows P ht
  let c := wholeProperCols P ht
  change StrictAnti r ∧ StrictAnti c ∧ (∀ i, c i ≤ r i)
  have hr (i : Fin (cellProfile D).1) : ((r i).val : ℤ) = P.xi i.succ :=
    whole_proper_row_int P ht i
  have hc (i : Fin (cellProfile D).1) : ((c i).val : ℤ) = P.zeta i.castSucc :=
    whole_proper_col_int P ht i
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hsucc : i.succ < j.succ := Fin.lt_def.mpr
      (Nat.add_lt_add_right (Fin.lt_def.mp hij) 1)
    have he := P.xi_strictAnti hsucc
    rw [← hr i, ← hr j] at he
    exact Fin.lt_def.mpr (by exact_mod_cast he)
  · intro i j hij
    have he := P.zeta_strictAnti (show i.castSucc < j.castSucc from Fin.lt_def.mpr
      (Fin.lt_def.mp hij))
    rw [← hc i, ← hc j] at he
    exact Fin.lt_def.mpr (by exact_mod_cast he)
  · intro i
    have he := P.zeta_le_xi_succ i
    rw [← hr i, ← hc i] at he
    exact Fin.le_def.mpr (by exact_mod_cast he)

private theorem double_free_actual_flag_cut {D : Diagram} {n k : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h : HasPhysicalSquareCutBefore D k) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 ht i).val)
      (fun i => (wholeProperCols (cellProfile D).2 ht i).val) k := by
  intro i
  change (wholeProperRows (cellProfile D).2 ht i).val < k ↔
    (wholeProperCols (cellProfile D).2 ht i).val < k
  rw [grid_row_coordinates, grid_col_coordinates]
  exact h i

private theorem double_free_original_Q {D : Diagram} {n : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized = emptyRibbonPhysicalQ D ht := by
  let P := (cellProfile D).2
  let r := wholeProperRows P ht
  let c := wholeProperCols P ht
  let U := wholePhysicalCoframeCap P ht
  let V := embeddedNegativeInverse r c (wholeProperInverse P)
  let b := creationColumn V (physicalRawMatrix (n + 1)) (Pi.single 0 1)
  have hV : U.negativeInverse = V := grid_whole_inverse_eq P ht
  let G := toeplitzGaugeUnit (n + 1) (a := columnCoefficients b)
    (embedded_creation_coefficient_zero r c (wholeProperInverse P) (whole_proper_cols_ne_zero P ht))
  have hG : U.gauge = G := by
    apply Units.ext
    change Shields.toeplitzLower (columnCoefficients (creationColumn U.negativeInverse
      (physicalRawMatrix (n + 1)) (Pi.single 0 1))) (n + 1) = _
    rw [hV]
    rfl
  change normalizedInverse U.gauge U.negativeInverse = normalizedInverse G V
  rw [hG, hV]

set_option maxHeartbeats 1050000 in
-- The genuine cap and free square have independently selected proper flag types.
/-- Extract both original ordered weak squares from their true cuts. The
cap used for the polynomial gauge excludes only the true exterior column.
The head square uses the entire actual free band. -/
theorem original_double_free_local_read {D : Diagram} {n a : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h₀ : 0 + (w + 1) ≤ n + 1) (ha : a + (w + 1) ≤ n + 1)
    (cutC : HasPhysicalSquareCutBefore D (w + 1))
    (cutL : HasPhysicalSquareCutBefore D a) (cutR : HasPhysicalSquareCutBefore D (a + (w + 1))) :
    let P := (cellProfile D).2
    ∃ (m k : ℕ) (B : BiasLocalRead w m k),
      (∀ x : Seat,
        (strideWindow h₀ x ∈ Set.range (wholeProperRows P ht) ↔ x ∈ Set.range B.cap.rows) ∧
        (strideWindow h₀ x ∈ Set.range (wholeProperCols P ht) ↔ x ∈ Set.range B.cap.cols)) ∧
      (∀ x : Seat,
        (strideWindow ha x ∈ Set.range (wholeProperRows P ht) ↔ x ∈ Set.range B.head.rows) ∧
        (strideWindow ha x ∈ Set.range (wholeProperCols P ht) ↔ x ∈ Set.range B.head.cols)) ∧
      (wholePhysicalCoframeCap P ht).normalized.submatrix (strideWindow ha) (strideWindow ha) =
        B.normalizedHead ordinaryPhysicalBiasEval := by
  let P := (cellProfile D).2
  let r := wholeProperRows P ht
  let c := wholeProperCols P ht
  obtain ⟨hR, hC, hf⟩ := double_free_whole_flag_order ht
  have z : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) 0 := by
    intro i
    simp
  have cC := double_free_actual_flag_cut ht cutC
  have cL := double_free_actual_flag_cut ht cutL
  have cR := double_free_actual_flag_cut ht cutR
  have cC' : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) (0 + (w + 1)) := by
    simpa only [Nat.zero_add] using cC
  obtain ⟨m, A, hA⟩ := one_tail_matched_weak_window r c hR hC hf h₀ z cC'
  obtain ⟨k, B, hB⟩ := one_tail_matched_weak_window r c hR hC hf ha cL cR
  have hZero : ∀ i, A.cols i ≠ 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := (hA 0).2.mpr ⟨i, hi⟩
    exact whole_proper_cols_ne_zero P ht j (hj.trans (Fin.ext rfl))
  let read : BiasLocalRead w m k := ⟨A, B, hZero⟩
  have hs := whole_proper_inverse_laws P ht
  have hQ := ordinary_driver_window_of_whole_flags r c (wholeProperInverse P)
    (whole_proper_cols_ne_zero P ht) a hs.1 hs.2 h₀ ha cC cL cR read
    (fun x => (hA x).1) (fun x => (hA x).2) (fun x => (hB x).1) (fun x => (hB x).2)
  have he : (emptyRibbonPhysicalQ D ht).submatrix (strideWindow ha) (strideWindow ha) =
      read.normalizedHead ordinaryPhysicalBiasEval := hQ
  exact ⟨m, k, read, hA, hB, (congrArg (fun U : Matrix (Fin (n + 1)) (Fin (n + 1))
    CohField => U.submatrix (strideWindow ha) (strideWindow ha)) (double_free_original_Q ht)).trans he⟩

private theorem double_free_bias_det_unit {k : ℕ} (A : BiasBoard w k) :
    IsUnit (A.integralMatrix.map ordinaryPhysicalBiasEval).det := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
  intro hz
  have h : A.integralMatrix.det = 0 := ordinary_physical_bias_eval_injective
    (hz.trans (map_zero ordinaryPhysicalBiasEval).symm)
  exact A.integralMatrix_det_mod_two (by rw [h, map_zero])

set_option maxHeartbeats 1050000 in
-- The cap creation comparison uses the two measured flag-range equivalences.
/-- Actual creation coefficients through the head width are those of the
literal first cap. This is a same-read statement, before any paired sum. -/
theorem double_free_original_cap_coefficients {D : Diagram} {n k : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h₀ : 0 + (w + 1) ≤ n + 1) (cut : HasPhysicalSquareCutBefore D (w + 1))
    (A : BiasBoard w k)
    (hr : ∀ x : Seat, strideWindow h₀ x ∈ Set.range (wholeProperRows (cellProfile D).2 ht) ↔
      x ∈ Set.range A.rows)
    (hc : ∀ x : Seat, strideWindow h₀ x ∈ Set.range (wholeProperCols (cellProfile D).2 ht) ↔
      x ∈ Set.range A.cols) :
    ∀ i ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients i =
      columnCoefficients (A.capCreation ordinaryPhysicalBiasEval) i := by
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P ht
  let r := wholeProperRows P ht
  let c := wholeProperCols P ht
  let B := wholeProperInverse P
  let V := embeddedNegativeInverse r c B
  let H := physicalRawMatrix (n + 1)
  let r' : Fin k ↪ Seat := ⟨A.rows, A.rows_strict.injective⟩
  let c' : Fin k ↪ Seat := ⟨A.cols, A.cols_strict.injective⟩
  let K := A.integralMatrix.map ordinaryPhysicalBiasEval
  let e := strideWindow h₀
  have hRaw : H.submatrix e e = (biasIntegralRaw w).map ordinaryPhysicalBiasEval :=
    ordinary_physical_raw_window h₀
  have hA : (H.submatrix e e).submatrix r' c' = K := by
    rw [hRaw]
    rfl
  have hB := whole_proper_inverse_laws P ht
  have hL : ordinarySeatCut V 0 := fun _ _ h _ => (Nat.not_lt_zero _ h).elim
  have hR : ordinarySeatCut H (0 + (w + 1)) := by
    intro i j hi hj
    change Shields.toeplitzLower physicalLetters (n + 1) i j = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt (hi.trans_le hj))]
  have hVC : ordinarySeatCut V (w + 1) :=
    ordinary_raw_cut_of_square_flags r c B hB.2 _ (double_free_actual_flag_cut ht cut)
  have hK : K⁻¹ * (H.submatrix e e).submatrix r' c' = 1 := by
    rw [hA]
    exact Matrix.nonsing_inv_mul K (double_free_bias_det_unit A)
  have hV : V.submatrix e e = A.embeddedInverse ordinaryPhysicalBiasEval :=
    ordinary_window_embedded_inverse h₀ r c B r' c' K⁻¹ H hB.1 hK hL hR hr hc
  have hCreate := ordinary_first_window_creation V H h₀ hVC
  change creationColumn V H (Pi.single 0 1) ∘ e =
    creationColumn (V.submatrix e e) (H.submatrix e e) (Pi.single 0 1) at hCreate
  rw [hV, hRaw] at hCreate
  have hC : C.negativeInverse = V := grid_whole_inverse_eq P ht
  intro i hi
  let j : Seat := ⟨i, Nat.lt_succ_of_le hi⟩
  have hj : i < n + 1 := by have := (e j).isLt; change 0 + i < n + 1 at this; omega
  have hindex : e j = (⟨i, hj⟩ : Fin (n + 1)) := Fin.ext (Nat.zero_add i)
  change columnCoefficients (creationColumn C.negativeInverse H (Pi.single 0 1)) i =
    columnCoefficients (A.capCreation ordinaryPhysicalBiasEval) i
  rw [hC, columnCoefficients, columnCoefficients, dite_eq_left hj, dite_eq_left j.isLt, ← hindex]
  exact congrFun hCreate j

/-- The restriction of the actual whole's gauge is its original polynomial
cap gauge through the marked width. The two cap flag ranges were measured
on this reading before applying the shared synchronization. -/
theorem double_free_original_polynomial_gauge {D : Diagram} {n k a : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h₀ : 0 + (w + 1) ≤ n + 1) (ha : a + (w + 1) ≤ n + 1)
    (cut : HasPhysicalSquareCutBefore D (w + 1))
    (A : BiasBoard w k) (ha0 : ∀ i, A.cols i ≠ 0) (S : OneTailActualCap D w)
    (hr : ∀ x : Seat, strideWindow h₀ x ∈ Set.range (wholeProperRows (cellProfile D).2 ht) ↔
      x ∈ Set.range A.rows)
    (hc : ∀ x : Seat, strideWindow h₀ x ∈ Set.range (wholeProperCols (cellProfile D).2 ht) ↔
      x ∈ Set.range A.cols)
    (hsr : Set.range A.rows = Set.range (capFlag S.rows))
    (hsc : Set.range A.cols = Set.range (capFlag S.cols)) :
    (liveGauge w (noTailTopEval w)
      (liveCapPolynomialGauge (livePhysicalLowerLetters w) S.lowerInverse S.no_zero) :
        Matrix Seat Seat CohField) =
      ((wholePhysicalCoframeCap (cellProfile D).2 ht).gauge :
        Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix
          (strideWindow ha) (strideWindow ha) := by
  let C := wholePhysicalCoframeCap (cellProfile D).2 ht
  have h := second_pole_gauge_of_cap_ranges S A ha0 hsr hsc
  rw [h]
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (columnCoefficients (A.capCreation ordinaryPhysicalBiasEval))
    (w + 1) i j = Shields.toeplitzLower C.coefficients (n + 1)
      (strideWindow ha i) (strideWindow ha j)
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  change _ = (if a + j.val ≤ a + i.val then C.coefficients (a + i.val - (a + j.val)) else 0)
  by_cases hij : j.val ≤ i.val
  · rw [ite_eq_left hij, ite_eq_left (Nat.add_le_add_left hij a),
      show a + i.val - (a + j.val) = i.val - j.val by omega]
    exact (double_free_original_cap_coefficients ht h₀ cut A hr hc _
      ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.isLt))).symm
  · rw [ite_eq_right hij, ite_eq_right (show ¬ a + j.val ≤ a + i.val by omega)]

/-- A physical pole-field reading of an actual ordered free square. Its
flags and normalizer are both anchored in the same ambient direction. -/
structure DoubleFreeAmbientRead {D : Diagram} {n a : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (ha : a + (w + 1) ≤ n + 1) where
  head : DoubleFreeHeadBoard w
  gauge : Gauge
  gauge_one : PowerSeries.constantCoeff (gauge : PowerSeries (Polynomial Low)) = 1
  original : secondPoleHead head.board (noTailTopEval w) gauge =
    (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
      (strideWindow ha) (strideWindow ha)
  original_gauge : (liveGauge w (noTailTopEval w) gauge : Matrix Seat Seat CohField) =
    ((wholePhysicalCoframeCap (cellProfile D).2 ht).gauge :
      Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix (strideWindow ha) (strideWindow ha)
  flags : ∀ x : Seat,
    (strideWindow ha x ∈ Set.range (wholeProperRows (cellProfile D).2 ht) ↔
      x ∈ Set.range head.board.rows) ∧
    (strideWindow ha x ∈ Set.range (wholeProperCols (cellProfile D).2 ht) ↔
      x ∈ Set.range head.board.cols)

/-- Construct the original pole-field head and its genuine first-cap
polynomial unit without using the paired sum. -/
theorem original_double_free_ambient_read {D : Diagram} {n a : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h₀ : 0 + (w + 1) ≤ n + 1) (ha : a + (w + 1) ≤ n + 1)
    (cutC : HasPhysicalSquareCutBefore D (w + 1))
    (cutL : HasPhysicalSquareCutBefore D a) (cutR : HasPhysicalSquareCutBefore D (a + (w + 1))) :
    Nonempty (DoubleFreeAmbientRead ht ha) := by
  obtain ⟨m, k, B, hCap, hHead, hQ⟩ := original_double_free_local_read ht h₀ ha cutC cutL cutR
  let A := OneTailActualCap.ofCut D w cutC
  let g := liveCapPolynomialGauge (livePhysicalLowerLetters w) A.lowerInverse A.no_zero
  let Ω : NoTailRead n := ⟨D, ht⟩
  have hCapA := one_tail_original_cap_flag_ranges Ω A cutC h₀
  have hr : Set.range B.cap.rows = Set.range (capFlag A.rows) := by
    ext x
    exact (hCap x).1.symm.trans ((hCapA x).1.trans
      ⟨fun h => ⟨⟨x,h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.property⟩)
  have hc : Set.range B.cap.cols = Set.range (capFlag A.cols) := by
    ext x
    exact (hCap x).2.symm.trans ((hCapA x).2.trans
      ⟨fun h => ⟨⟨x,h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.property⟩)
  have hG := double_free_original_polynomial_gauge ht h₀ ha cutC B.cap B.cap_no_zero A
    (fun x => (hCap x).1) (fun x => (hCap x).2) hr hc
  exact ⟨⟨⟨k, B.head⟩, g, polynomial_cap_gauge_one A,
    (second_pole_original_head_read A B hr hc).trans hQ.symm, hG, hHead⟩⟩

/-- Same-read synchronization through degree `w` identifies the two actual
evaluated cap units. This comparison does not use a sum of normalized
head matrices. -/
theorem double_free_same_read_gauge {D E : Diagram} {n m a b : ℕ}
    {hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hE : (cellProfile E).2.xi 0 = ((m + 1 : ℕ) : ℤ)}
    {ha : a + (w + 1) ≤ n + 1} {hb : b + (w + 1) ≤ m + 1}
    (R : DoubleFreeAmbientRead hD ha) (S : DoubleFreeAmbientRead hE hb)
    (hPrefix : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hD).coefficients k =
      (wholePhysicalCoframeCap (cellProfile E).2 hE).coefficients k) :
    liveGauge w (noTailTopEval w) R.gauge = liveGauge w (noTailTopEval w) S.gauge := by
  apply Units.ext
  rw [R.original_gauge, S.original_gauge]
  apply Matrix.ext
  intro i j
  let C := wholePhysicalCoframeCap (cellProfile D).2 hD
  let G := wholePhysicalCoframeCap (cellProfile E).2 hE
  change Shields.toeplitzLower C.coefficients (n + 1) (strideWindow ha i) (strideWindow ha j) =
    Shields.toeplitzLower G.coefficients (m + 1) (strideWindow hb i) (strideWindow hb j)
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  change (if a + j.val ≤ a + i.val then C.coefficients (a + i.val - (a + j.val)) else 0) =
    (if b + j.val ≤ b + i.val then G.coefficients (b + i.val - (b + j.val)) else 0)
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left (Nat.add_le_add_left h a), ite_eq_left (Nat.add_le_add_left h b),
      show a + i.val - (a + j.val) = i.val - j.val by omega,
      show b + i.val - (b + j.val) = i.val - j.val by omega]
    exact hPrefix _ ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.isLt))
  · rw [ite_eq_right (show ¬ a + j.val ≤ a + i.val by omega),
      ite_eq_right (show ¬ b + j.val ≤ b + i.val by omega)]

/-- Express an already measured original head using the source's polynomial
gauge after the actual finite gauge units have been identified. -/
theorem DoubleFreeAmbientRead.original_in_same_gauge {D : Diagram} {n a : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {ha : a + (w + 1) ≤ n + 1}
    (R : DoubleFreeAmbientRead ht ha) (g : Gauge)
    (h : liveGauge w (noTailTopEval w) g = liveGauge w (noTailTopEval w) R.gauge) :
    secondPoleHead R.head.board (noTailTopEval w) g =
      (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow ha) (strideWindow ha) := by
  have he : secondPoleHead R.head.board (noTailTopEval w) g =
      secondPoleHead R.head.board (noTailTopEval w) R.gauge := by
    unfold secondPoleHead
    rw [h]
  exact he.trans R.original

end Ambient

private theorem double_free_pair_in_pole_field {A B C D : DoubleFreeHeadBoard w} {g h : Gauge}
    (he : secondPoleHead A.board (noTailTopEval w) g + secondPoleHead B.board (noTailTopEval w) h =
      secondPoleHead C.board (noTailTopEval w) g + secondPoleHead D.board (noTailTopEval w) h) :
    headPoleWindow A g + headPoleWindow B h = headPoleWindow C g + headPoleWindow D h := by
  have hm : (headPoleWindow A g).map positiveRawEmbedding +
        (headPoleWindow B h).map positiveRawEmbedding =
      (headPoleWindow C g).map positiveRawEmbedding +
        (headPoleWindow D h).map positiveRawEmbedding := by
    unfold headPoleWindow
    simpa only [second_pole_head_maps] using he
  apply Matrix.ext
  intro i j
  apply positiveRawEmbedding.injective
  simpa only [Matrix.add_apply, Matrix.map_apply, map_add] using
    congrArg (fun Q : Matrix Seat Seat CohField => Q i j) hm

private theorem double_free_read_at_pole (B : DoubleFreeHeadBoard w)
    (hw : 0 < w) (α : Low) (g : Gauge)
    (hg : PowerSeries.constantCoeff (g : PowerSeries (Polynomial Low)) = 1) :
    ∃ o : SecondPoleHeadObservation α (headResidueGauge α g)
      (secondPoleHead B.board (noTailTopEval w) g) (headPoleWindow B g),
      o.HasFlagRanges (Set.range B.board.rows) (Set.range B.board.cols) :=
  second_pole_read_flags_with_ranges hw B.board α g hg

private theorem double_free_select_full_corner (B : DoubleFreeHeadBoard w) (hw : 0 < w)
    (α : Low) (g : Gauge) (hg : PowerSeries.constantCoeff (g : PowerSeries (Polynomial Low)) = 1)
    (hc : secondPoleHead B.board (noTailTopEval w) g 0 (Fin.last w) =
      -(noTailTopEval w (Polynomial.X - Polynomial.C α))⁻¹) :
    Nonempty (DoubleFreeConnectedRead α g B) := by
  obtain ⟨o, ho⟩ := double_free_read_at_pole B hw α g hg
  exact double_free_connected_of_full_corner B hw o ho hc

private theorem double_free_select_off_corner (B : DoubleFreeHeadBoard w) (hw : 0 < w)
    (α : Low) (g : Gauge) (hg : PowerSeries.constantCoeff (g : PowerSeries (Polynomial Low)) = 1)
    (hc : secondPoleHead B.board (noTailTopEval w) g 0 (Fin.last w) ≠
      -(noTailTopEval w (Polynomial.X - Polynomial.C α))⁻¹) :
    HasClearedLiveMatrix (markedCapRawEval w) α (headPoleWindow B g) 0 := by
  obtain ⟨o, _⟩ := double_free_read_at_pole B hw α g hg
  exact double_free_off_corner_regular B o hc

set_option maxHeartbeats 950000 in
-- Both independently measured source bits are retained until the pole multiplicity is allocated.
/-- The full-span return at an original double-free pair. The two source
bits are independent; only one of them needs the selected full-span pole.
The actual alternate native tables may be split, or may span at another
pole. The result places the entire actual flag lists with the same
unordered bit inventory as the original source. -/
theorem double_free_full_span_from_source_bits (hw : 0 < w) (α : Low) (g h : Gauge)
    (hg : PowerSeries.constantCoeff (g : PowerSeries (Polynomial Low)) = 1)
    (hh : PowerSeries.constantCoeff (h : PowerSeries (Polynomial Low)) = 1)
    (A B : DoubleFreeHeadBoard w) (L R : Bool → DoubleFreeHeadBoard w)
    (live f fr : Bool) (hLive : f = live ∨ fr = live)
    (hOnL : secondPoleHead (L live).board (noTailTopEval w) g 0 (Fin.last w) =
      -(noTailTopEval w (Polynomial.X - Polynomial.C α))⁻¹)
    (hOnR : secondPoleHead (R live).board (noTailTopEval w) h 0 (Fin.last w) =
      -(noTailTopEval w (Polynomial.X - Polynomial.C α))⁻¹)
    (hOffL : secondPoleHead (L (!live)).board (noTailTopEval w) g 0 (Fin.last w) ≠
      -(noTailTopEval w (Polynomial.X - Polynomial.C α))⁻¹)
    (hOffR : secondPoleHead (R (!live)).board (noTailTopEval w) h 0 (Fin.last w) ≠
      -(noTailTopEval w (Polynomial.X - Polynomial.C α))⁻¹)
    (hSwap : secondPoleHead (L live).board (noTailTopEval w) g +
        secondPoleHead (R (!live)).board (noTailTopEval w) h =
      secondPoleHead (L (!live)).board (noTailTopEval w) g +
        secondPoleHead (R live).board (noTailTopEval w) h)
    (hPair : secondPoleHead A.board (noTailTopEval w) g +
        secondPoleHead B.board (noTailTopEval w) h =
      secondPoleHead (L f).board (noTailTopEval w) g +
        secondPoleHead (R fr).board (noTailTopEval w) h) :
    (A.SameFlags (L f) ∧ B.SameFlags (R fr)) ∨
      (A.SameFlags (L fr) ∧ B.SameFlags (R f)) := by
  obtain ⟨oa, ha⟩ := double_free_read_at_pole A hw α g hg
  obtain ⟨ob, hb⟩ := double_free_read_at_pole B hw α h hh
  obtain ⟨X⟩ := double_free_observation_of_ordered_read A hw oa ha
  obtain ⟨Y⟩ := double_free_observation_of_ordered_read B hw ob hb
  obtain ⟨U⟩ := double_free_select_full_corner (L live) hw α g hg hOnL
  obtain ⟨V⟩ := double_free_select_full_corner (R live) hw α h hh hOnR
  have hL := double_free_select_off_corner (L (!live)) hw α g hg hOffL
  have hR := double_free_select_off_corner (R (!live)) hw α h hh hOffR
  have hS : headPoleWindow (L live) g + headPoleWindow (R (!live)) h =
      headPoleWindow (L (!live)) g + headPoleWindow (R live) h :=
    double_free_pair_in_pole_field hSwap
  have hP : headPoleWindow A g + headPoleWindow B h =
      headPoleWindow (L f) g + headPoleWindow (R fr) h :=
    double_free_pair_in_pole_field hPair
  have alt (b : Bool) (hn : b ≠ live) : b = !live := by
    cases live <;> cases b <;> simp_all
  by_cases hf : f = live
  · by_cases hfr : fr = live
    · subst f
      subst fr
      exact Or.inl (double_free_two_full_span_heads hw hg hh X Y U V hL hR hS hP)
    · have hr := alt fr hfr
      subst f
      rw [hr] at hP ⊢
      exact double_free_one_full_span_head hw hg hh X Y U V hL hR hS hP
  · have hr := hLive.resolve_left hf
    have hf' := alt f hf
    subst fr
    rw [hf'] at hP ⊢
    exact or_comm.mp
      (double_free_one_full_span_head hw hg hh X Y U V hL hR hS (hP.trans hS.symm))

/-- Relative literal flag sets of an actual head are the original closed
coordinate lists. This conclusion is independent of its polynomial gauge. -/
theorem DoubleFreeAmbientRead.closed_flags {D : Diagram} (hD : IsConnectedSkew D)
    {n a : ℕ} (ha₀ : 0 < a) {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {ha : a + (w + 1) ≤ n + 1} (Read : DoubleFreeAmbientRead ht ha) (x : Seat) :
    (x ∈ Set.range Read.head.board.rows ↔ (x.val : ℤ) ∈ terminalClosedRows D a w) ∧
    (x ∈ Set.range Read.head.board.cols ↔ (x.val : ℤ) ∈ terminalClosedCols D a w) := by
  let P : NoTailRead n := ⟨D, ht⟩
  let y := strideWindow ha x
  have hy : y.val = a + x.val := rfl
  have hpos : 0 < y.val := by rw [hy]; omega
  have htop : (span D : ℤ) = ((n + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hD).trans ht
  have hh := driver_proper_flags P y hpos
  have hWord := SkewAreaInduction.native_beta_words hD (by
    exact_mod_cast hpos.le : (0 : ℤ) ≤ y.val) (by rw [htop]; exact_mod_cast y.isLt.le)
  have hR : (x.val : ℤ) ∈ terminalClosedRows D a w ↔ Xw D ((y.val : ℕ) : ℤ) = 1 := by
    have hB : 0 ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ w := by have := x.isLt; omega
    simp only [terminalClosedRows, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc]
    rw [hy, Nat.cast_add]
    exact and_iff_right hB
  have hC : (x.val : ℤ) ∈ terminalClosedCols D a w ↔ Yw D ((y.val : ℕ) : ℤ) = 1 := by
    have hB : 0 ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ w := by have := x.isLt; omega
    simp only [terminalClosedCols, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc]
    rw [hy, Nat.cast_add]
    exact and_iff_right hB
  exact ⟨(Read.flags x).1.symm.trans (hh.1.trans (hWord.1.trans hR.symm)),
    (Read.flags x).2.symm.trans (hh.2.trans (hWord.2.trans hC.symm))⟩

/-- The two native probe families, with their entire literal physical lists.
The opposite family uses the turned probe, not a second copy of the lower
probe's two lists. -/
structure DoubleFreeNativeProbes (β : MarkedInner) (p : ℤ) (w : ℕ) where
  lower : Bool → DoubleFreeHeadBoard w
  upper : Bool → DoubleFreeHeadBoard w
  lower_flags : ∀ b (x : Fin (w + 1)),
    (x ∈ Set.range (lower b).board.rows ↔
      (x.val : ℤ) ∈ terminalClosedRows (β.compose (freeHeadBitProbe b)) p w) ∧
    (x ∈ Set.range (lower b).board.cols ↔
      (x.val : ℤ) ∈ terminalClosedCols (β.compose (freeHeadBitProbe b)) p w)
  upper_flags : ∀ b (x : Fin (w + 1)),
    (x ∈ Set.range (upper b).board.rows ↔
      (x.val : ℤ) ∈ terminalClosedRows (rotate (β.compose (freeHeadBitProbe b))) p w) ∧
    (x ∈ Set.range (upper b).board.cols ↔
      (x.val : ℤ) ∈ terminalClosedCols (rotate (β.compose (freeHeadBitProbe b))) p w)

/-- One native alternative has an actual connected full corner in both
reads; the other is regular at that root. The common native gap is an
equality of the entire same-read tables, not a corner-size condition. -/
structure DoubleFreeNativeFullCorner (g h : Gauge) (L R : Bool → DoubleFreeHeadBoard w) where
  bit : Bool
  root : Low
  lower_on : secondPoleHead (L bit).board (noTailTopEval w) g 0 (Fin.last w) =
    -(noTailTopEval w (Polynomial.X - Polynomial.C root))⁻¹
  upper_on : secondPoleHead (R bit).board (noTailTopEval w) h 0 (Fin.last w) =
    -(noTailTopEval w (Polynomial.X - Polynomial.C root))⁻¹
  lower_off : secondPoleHead (L (!bit)).board (noTailTopEval w) g 0 (Fin.last w) ≠
    -(noTailTopEval w (Polynomial.X - Polynomial.C root))⁻¹
  upper_off : secondPoleHead (R (!bit)).board (noTailTopEval w) h 0 (Fin.last w) ≠
    -(noTailTopEval w (Polynomial.X - Polynomial.C root))⁻¹
  swap : secondPoleHead (L bit).board (noTailTopEval w) g +
      secondPoleHead (R (!bit)).board (noTailTopEval w) h =
    secondPoleHead (L (!bit)).board (noTailTopEval w) g +
      secondPoleHead (R bit).board (noTailTopEval w) h

private theorem original_head_eq_of_pole_flags {A B : DoubleFreeHeadBoard w} {g : Gauge}
    (h : A.SameFlags B) :
    secondPoleHead A.board (noTailTopEval w) g = secondPoleHead B.board (noTailTopEval w) g := by
  have hP := (double_free_window_eq_iff_flags A B g).mpr h
  have he := congrArg (fun Q : PoleMat => Q.map positiveRawEmbedding) hP
  simpa only [headPoleWindow, second_pole_head_maps] using he

set_option maxHeartbeats 1600000 in
-- The four reads are retained at the same original physical first window.
/-- Original first double-free full-span return. First read the two actual
source bits independently, then allocate the full pole. Each mate gauge
is compared only to the source in its own direction. If neither source
bit uses the selected full-width corner, the theorem gives no flag return. -/
theorem original_first_double_free_full_span_return
    {F H Z : Diagram} {χ : Chart} {n : ℕ} (hχ : χ.IsProperLegal) (hFChart : χ.IsChartOf F)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (hwidth : 0 < χ.ω.width)
    (hw : χ.period.toNat + (χ.ω.width + 1) ≤ n + 1)
    (htF : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htFr : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htHr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFree : let p := χ.period.toNat; let S := p + χ.ω.width
      IsFreeGridHead H 0 p S ∧ IsFreeGridHead (rotate H) 0 p S)
    (hLeftH : let p := χ.period.toNat; let S := p + χ.ω.width
      GridBoundaryReturn H 0 S p ∧ GridBoundaryReturn (rotate H) 0 S p)
    (hRightH : let p := χ.period.toNat; let S := p + χ.ω.width
      GridBoundaryReturn H p S (χ.ω.width + 1) ∧
        GridBoundaryReturn (rotate H) p S (χ.ω.width + 1))
    (hLeftF : let p := χ.period.toNat; let S := p + χ.ω.width
      GridBoundaryReturn F 0 S p ∧ GridBoundaryReturn (rotate F) 0 S p)
    (hRightF : let p := χ.period.toNat; let S := p + χ.ω.width
      GridBoundaryReturn F p S (χ.ω.width + 1) ∧
        GridBoundaryReturn (rotate F) p S (χ.ω.width + 1))
    (hCount : let p := χ.period.toNat; let S := p + χ.ω.width
      cellStart (chartBeta H) S p + cellStart (chartBeta (rotate H)) S p =
        cellStart (chartBeta F) S p + cellStart (chartBeta (rotate F)) S p)
    (f : DoubleFreeAmbientRead htF hw) (fr : DoubleFreeAmbientRead htFr hw)
    (m : DoubleFreeAmbientRead htH hw) (mr : DoubleFreeAmbientRead htHr hw)
    (hPrefix : ∀ k ≤ χ.ω.width,
      (wholePhysicalCoframeCap (cellProfile F).2 htF).coefficients k =
        (wholePhysicalCoframeCap (cellProfile H).2 htH).coefficients k)
    (hPrefixTurn : ∀ k ≤ χ.ω.width,
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 htFr).coefficients k =
        (wholePhysicalCoframeCap (cellProfile (rotate H)).2 htHr).coefficients k)
    (hNative :
      let α := χ.ω.translate (-(sw χ.ω.E))
      let β := (⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩ : MarkedInner)
      let γ := β.translate (sw Z)
      γ.IsLegal ∧ SameNativeMarkBands α β)
    (T : let α := χ.ω.translate (-(sw χ.ω.E))
      let β := (⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩ : MarkedInner)
      DoubleFreeNativeProbes β χ.period χ.ω.width)
    (Pole : DoubleFreeNativeFullCorner f.gauge fr.gauge T.lower T.upper) :
    ∃ b br : Bool,
      (Xw χ.D 1 = (if b then 1 else 0) ∧ Yw χ.D 1 = (if b then 1 else 0)) ∧
      (Xw (rotate χ.D) 1 = (if br then 1 else 0) ∧
        Yw (rotate χ.D) 1 = (if br then 1 else 0)) ∧
      (b = Pole.bit ∨ br = Pole.bit →
        (m.head.SameFlags (T.lower b) ∧ mr.head.SameFlags (T.upper br)) ∨
          (m.head.SameFlags (T.lower br) ∧ mr.head.SameFlags (T.upper b))) := by
  let p := χ.period.toNat
  let w := χ.ω.width
  have hp : 0 < p := by have := hχ.two_le_period; omega
  have hpZ : (p : ℤ) = χ.period := hχ.period_toNat
  obtain ⟨hFF, hFrF, _, _, hPair⟩ := original_first_double_free_h8_entrance hF hH hWhole hp hw
    htF htFr htH htHr hFree.1 hFree.2 hLeftH hRightH hCount
  obtain ⟨b, br, hbit, hbitR, hRows, hCols, hRowsR, hColsR⟩ :=
    actual_double_free_first_probe_lists hχ hFChart ⟨hFF, hFrF⟩ hLeftF hRightF hNative
  have hFlags : f.head.SameFlags (T.lower b) := by
    constructor
    · ext x
      have he := (f.closed_flags hF hp x).1
      change _ ↔ (x.val : ℤ) ∈ terminalClosedRows F (p : ℤ) χ.ω.widthZ at he
      rw [hpZ, hRows] at he
      exact he.trans (T.lower_flags b x).1.symm
    · ext x
      have he := (f.closed_flags hF hp x).2
      change _ ↔ (x.val : ℤ) ∈ terminalClosedCols F (p : ℤ) χ.ω.widthZ at he
      rw [hpZ, hCols] at he
      exact he.trans (T.lower_flags b x).2.symm
  have hFlagsR : fr.head.SameFlags (T.upper br) := by
    have hFr := isConnectedSkew_rotate hF
    constructor
    · ext x
      have he := (fr.closed_flags hFr hp x).1
      change _ ↔ (x.val : ℤ) ∈ terminalClosedRows (rotate F) (p : ℤ) χ.ω.widthZ at he
      rw [hpZ, hRowsR] at he
      exact he.trans (T.upper_flags br x).1.symm
    · ext x
      have he := (fr.closed_flags hFr hp x).2
      change _ ↔ (x.val : ℤ) ∈ terminalClosedCols (rotate F) (p : ℤ) χ.ω.widthZ at he
      rw [hpZ, hColsR] at he
      exact he.trans (T.upper_flags br x).2.symm
  have hg := double_free_same_read_gauge f m hPrefix
  have hh := double_free_same_read_gauge fr mr hPrefixTurn
  have hM := m.original_in_same_gauge f.gauge hg
  have hMr := mr.original_in_same_gauge fr.gauge hh
  have hF₀ := original_head_eq_of_pole_flags (g := f.gauge) hFlags
  have hF₁ := original_head_eq_of_pole_flags (g := fr.gauge) hFlagsR
  have hpole : secondPoleHead m.head.board (noTailTopEval w) f.gauge +
      secondPoleHead mr.head.board (noTailTopEval w) fr.gauge =
      secondPoleHead (T.lower b).board (noTailTopEval w) f.gauge +
        secondPoleHead (T.upper br).board (noTailTopEval w) fr.gauge := by
    rw [hM, hMr, ← hF₀, ← hF₁, f.original, fr.original]
    exact hPair
  refine ⟨b, br, hbit, hbitR, fun hLive => ?_⟩
  exact double_free_full_span_from_source_bits hwidth Pole.root f.gauge fr.gauge
    f.gauge_one fr.gauge_one m.head mr.head T.lower T.upper Pole.bit b br hLive
    Pole.lower_on Pole.upper_on Pole.lower_off Pole.upper_off Pole.swap hpole

end

end SkewRestorationBash
