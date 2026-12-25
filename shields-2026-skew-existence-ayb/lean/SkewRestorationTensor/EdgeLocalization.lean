/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/EdgeLocalization.lean (cited tensor)
import SkewRestorationTensor.ClosedPath
import SkewRestorationTensor.ProperSquare
import SkewRestorationTensor.ProjectionFlags
import SkewRestorationClock.Operators.Edge

/-!
# Localizing the actual proper-square motion

Height-one cuts provide the support conditions for the edge between two
finite windows of the actual proper projection.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon PowerSeries
open scoped Matrix

/-- The actual projected input starts at the shift, and the sender has no
output before its interval. -/
theorem proper_edge_start_sender {n s ℓ a : ℕ} (P : Profile n) (u : LambdaField⟦X⟧)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hw : a + s + ℓ ≤ Prof.span P + 1)
    (hinput : heightB P.cells (s - 1) = 1)
    (hsender : a = 0 ∨ heightB P.cells (a - 1) = 1) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    (∀ r, r < s → coeff r (drive Q u s) = 0) ∧
      (∀ k l, a ≤ l → l < a + ℓ → k < a → ext Q k l = 0) := by
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  have hsM : s - 1 < m := by dsimp [m]; omega
  have cut {p : ℕ} (hp : p < m) (hc : heightB P.cells p = 1)
      (i j : Fin (m + 1)) (hi : (i : ℕ) ≤ p) (hj : p < (j : ℕ)) : Q i j = 0 :=
    proper_proj_crossing_zero P hp hc hi hj
  constructor
  · intro r hr
    rw [drive]
    by_cases hbound : r < m + 1
    · rw [coeff_ofVec_of_lt _ hbound]
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : (j : ℕ) < s
      · have hz : coeffVec m ((X : LambdaField⟦X⟧) ^ s * u) j = 0 :=
          coeff_lt_shift_mul u s hj
        rw [hz, mul_zero]
      · have hj' : s - 1 < (j : ℕ) := by omega
        have hi : (⟨r, hbound⟩ : Fin (m + 1)).val ≤ s - 1 := by
          change r ≤ s - 1
          omega
        change Q ⟨r, hbound⟩ j * coeffVec m ((X : LambdaField⟦X⟧) ^ s * u) j = 0
        rw [cut hsM hinput _ j hi hj', zero_mul]
    · rw [coeff_ofVec_of_not_lt _ hbound]
  · intro k l hal hla hk
    rcases hsender with ha0 | haCut
    · omega
    · have ha : 0 < a := by omega
      have hk' : k < m + 1 := by dsimp [m] at *; omega
      have hl' : l < m + 1 := by dsimp [m] at *; omega
      rw [show ext Q k l = Q ⟨k, hk'⟩ ⟨l, hl'⟩ from ext_fin Q ⟨k, hk'⟩ ⟨l, hl'⟩]
      apply cut (p := a - 1) (by dsimp [m]; omega) haCut
      · change k ≤ a - 1
        omega
      · change a - 1 < l
        omega

/-- Height-one cuts before the input and sender, and after the receiver,
provide all three localization conditions for the actual proper projection. -/
theorem proper_edge_cuts {n s ℓ a : ℕ} (P : Profile n) (u : LambdaField⟦X⟧)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hw : a + s + ℓ ≤ Prof.span P + 1)
    (hinput : heightB P.cells (s - 1) = 1)
    (hsender : a = 0 ∨ heightB P.cells (a - 1) = 1)
    (hreceiver : a + s + ℓ - 1 < Prof.span P →
      heightB P.cells (a + s + ℓ - 1) = 1) :
    EdgeCuts (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) u s ℓ a := by
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  obtain ⟨hstart, hcol⟩ := proper_edge_start_sender P u hs hℓ hw hinput hsender
  refine ⟨hstart, hcol, ?_⟩
  intro i k hai hia hk
  by_cases hk' : k < m + 1
  · have hi : i < m + 1 := by dsimp [m] at *; omega
    have hlast : a + s + ℓ - 1 < m := by omega
    rw [show ext Q i k = Q ⟨i, hi⟩ ⟨k, hk'⟩ from ext_fin Q ⟨i, hi⟩ ⟨k, hk'⟩]
    apply proper_proj_crossing_zero P hlast (hreceiver hlast)
    · change i ≤ a + s + ℓ - 1
      omega
    · change a + s + ℓ - 1 < k
      omega
  · exact ext_of_ge_right Q (by omega) i

/-- The actual proper-square motion localizes to the edge formula between
two cut intervals for every positive shifted input. -/
theorem proper_edge_motion {n s ℓ a : ℕ} (P : Profile n) (u : LambdaField⟦X⟧)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hw : a + s + ℓ ≤ Prof.span P + 1)
    (hinput : heightB P.cells (s - 1) = 1)
    (hsender : a = 0 ∨ heightB P.cells (a - 1) = 1)
    (hreceiver : a + s + ℓ - 1 < Prof.span P →
      heightB P.cells (a + s + ℓ - 1) = 1) :
    let m := Prof.span P
    let Q := projOp m (Prof.properPaddedInverse P) jtSeries
    let f := (X : LambdaField⟦X⟧) ^ s * u
    let D := properDirection m f
    blk (matD D Q) (a + s) a ℓ =
      blk Q (a + s) (a + s) ℓ * Tmat u ℓ * (1 - blk Q a a ℓ) +
        Zmat Q u s ℓ * blk Q a a ℓ - blk Q (a + s) (a + s) ℓ * Zmat Q u s ℓ := by
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  let f := (X : LambdaField⟦X⟧) ^ s * u
  have hf : coeff 0 f = 0 := coeff_lt_shift_mul u s hs
  have hm := (proper_motion_of_positive_direction P f hf).2
  change matD (properDirection m f) Q =
    mulMat m (drive Q u s) * Q - Q * mulMat m (drive Q u s) +
      Q * mulMat m f * (1 - Q) at hm
  change blk (matD (properDirection m f) Q) (a + s) a ℓ =
    blk Q (a + s) (a + s) ℓ * Tmat u ℓ * (1 - blk Q a a ℓ) +
      Zmat Q u s ℓ * blk Q a a ℓ - blk Q (a + s) (a + s) ℓ * Zmat Q u s ℓ
  rw [hm]
  exact edge_block Q u (proper_edge_cuts P u hs hℓ hw hinput hsender hreceiver) hw

/-- The restricted product rule at one receiver row. -/
private theorem block_mul_at {K : Type*} [Field K] {m : ℕ}
    (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (a b c ℓ : ℕ) (hwindow : c + ℓ ≤ m + 1) (i j : Fin ℓ)
    (hzero : ∀ k, (k < c ∨ c + ℓ ≤ k) → ext X (a + i) k * ext Y k (b + j) = 0) :
    blk (X * Y) a b ℓ i j = (blk X a c ℓ * blk Y c b ℓ) i j := by
  classical
  simp only [blk, Matrix.of_apply, Matrix.mul_apply]
  rw [ext_mul]
  have hsub : Finset.Ico c (c + ℓ) ⊆ Finset.range (m + 1) := by
    intro k hk
    have hh := Finset.mem_Ico.mp hk
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub (fun k _ hk => by
    have hn : ¬ (c ≤ k ∧ k < c + ℓ) := fun h => hk (Finset.mem_Ico.mpr h)
    exact hzero k (by omega))]
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range (fun k => ext X (a + i) (c + k) * ext Y (c + k) (b + j)) ℓ]

/-- Localization conditions with the receiver bound required only on positive
local rows. -/
structure PositiveEdgeCuts {K : Type*} [Field K] {m : ℕ}
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ a : ℕ) : Prop where
  /-- The projected input has no coefficient before the shift. -/
  start : ∀ n, n < s → coeff n (drive Q u s) = 0
  /-- The sender has no output before its first coordinate. -/
  col : ∀ k l, a ≤ l → l < a + ℓ → k < a → ext Q k l = 0
  /-- Positive receiver rows have no input after the receiver interval. -/
  row : ∀ i k, a + s < i → i < a + s + ℓ → a + s + ℓ ≤ k → ext Q i k = 0

/-- Under positive-row receiver localization, the edge formula holds at every
positive local output row. -/
theorem positive_edge_block {K : Type*} [Field K] {m s ℓ a : ℕ}
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧)
    (hc : PositiveEdgeCuts Q u s ℓ a) (hw : a + s + ℓ ≤ m + 1)
    (i j : Fin ℓ) (hi : 0 < (i : ℕ)) :
    blk (mulMat m (drive Q u s) * Q - Q * mulMat m (drive Q u s) +
        Q * mulMat m ((X : K⟦X⟧) ^ s * u) * (1 - Q)) (a + s) a ℓ i j =
      (blk Q (a + s) (a + s) ℓ * Tmat u ℓ * (1 - blk Q a a ℓ) +
        Zmat Q u s ℓ * blk Q a a ℓ -
          blk Q (a + s) (a + s) ℓ * Zmat Q u s ℓ) i j := by
  classical
  let f := (X : K⟦X⟧) ^ s * u
  let g := drive Q u s
  let B := blk Q a a ℓ
  let B' := blk Q (a + s) (a + s) ℓ
  let T := Tmat u ℓ
  let Z := Zmat Q u s ℓ
  have hf : ∀ n, n < s → coeff n f = 0 := fun n hn => coeff_lt_shift_mul u s hn
  have hZ : blk (mulMat m g) (a + s) a ℓ = Z :=
    blk_mulMat_shift s ℓ a g hc.start hw
  have hT : blk (mulMat m f) (a + s) a ℓ = T :=
    blk_mulMat_f u s ℓ a hw
  have hleft :
      blk (mulMat m g * Q) (a + s) a ℓ i j = (Z * B) i j := by
    rw [← hZ]
    apply block_mul_at _ _ _ _ a ℓ (by omega)
    intro k hk
    rcases hk with hk | hk
    · rw [hc.col k (a + j) (by omega) (by omega) hk, mul_zero]
    · rw [ext_mulMat]
      split_ifs with hh
      · rw [hc.start _ (by omega), zero_mul]
      · rw [zero_mul]
  have hright (v : K⟦X⟧) (hv : ∀ n, n < s → coeff n v = 0) (j' : Fin ℓ) :
      blk (Q * mulMat m v) (a + s) a ℓ i j' =
        (B' * blk (mulMat m v) (a + s) a ℓ) i j' := by
    apply block_mul_at _ _ _ _ (a + s) ℓ hw
    intro k hk
    rcases hk with hk | hk
    · rw [ext_mulMat]
      split_ifs with hh
      · rw [hv _ (by omega), mul_zero]
      · rw [mul_zero]
    · rw [hc.row (a + s + i) k (by omega) (by omega) hk, zero_mul]
  have hrZ : blk (Q * mulMat m g) (a + s) a ℓ i j = (B' * Z) i j := by
    rw [← hZ]
    exact hright g hc.start j
  have hrT (j' : Fin ℓ) : blk (Q * mulMat m f) (a + s) a ℓ i j' = (B' * T) i j' := by
    rw [← hT]
    exact hright f hf j'
  have hlast :
      blk (Q * mulMat m f * Q) (a + s) a ℓ i j = ((B' * T) * B) i j := by
    have he : blk (Q * mulMat m f * Q) (a + s) a ℓ i j =
        (blk (Q * mulMat m f) (a + s) a ℓ * B) i j := by
      apply block_mul_at _ _ _ _ a ℓ (by omega)
      intro k hk
      rcases hk with hk | hk
      · rw [hc.col k (a + j) (by omega) (by omega) hk, mul_zero]
      · have hz : ext (Q * mulMat m f) (a + s + i) k = 0 := by
          rw [ext_mul]
          apply Finset.sum_eq_zero
          intro l hl
          by_cases hl' : a + s + ℓ ≤ l
          · rw [hc.row (a + s + i) l (by omega) (by omega) hl', zero_mul]
          · rw [ext_mulMat]
            split_ifs with hh
            · rw [hf _ (by omega), mul_zero]
            · rw [mul_zero]
        rw [hz, zero_mul]
    rw [he, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j' _
    rw [hrT j']
  rw [Matrix.mul_sub, Matrix.mul_one, blk_add, blk_sub, blk_sub]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  rw [hleft, hrZ, hrT j, hlast]
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, Matrix.sub_apply]
  ring

/-- If the actual receiver has the input bound only on positive local rows,
the actual proper-square derivative satisfies the edge formula on those rows. -/
theorem proper_edge_motion_positive {n s ℓ a : ℕ} (P : Profile n) (u : LambdaField⟦X⟧)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hw : a + s + ℓ ≤ Prof.span P + 1)
    (hinput : heightB P.cells (s - 1) = 1)
    (hsender : a = 0 ∨ heightB P.cells (a - 1) = 1)
    (hreceiver : let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
      ∀ i k, a + s < i → i < a + s + ℓ → a + s + ℓ ≤ k → ext Q i k = 0)
    (i j : Fin ℓ) (hi : 0 < (i : ℕ)) :
    let m := Prof.span P
    let Q := projOp m (Prof.properPaddedInverse P) jtSeries
    let f := (X : LambdaField⟦X⟧) ^ s * u
    let D := properDirection m f
    blk (matD D Q) (a + s) a ℓ i j =
      (blk Q (a + s) (a + s) ℓ * Tmat u ℓ * (1 - blk Q a a ℓ) +
        Zmat Q u s ℓ * blk Q a a ℓ - blk Q (a + s) (a + s) ℓ * Zmat Q u s ℓ) i j := by
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  let f := (X : LambdaField⟦X⟧) ^ s * u
  have hf : coeff 0 f = 0 := coeff_lt_shift_mul u s hs
  have hm := (proper_motion_of_positive_direction P f hf).2
  change matD (properDirection m f) Q =
    mulMat m (drive Q u s) * Q - Q * mulMat m (drive Q u s) +
      Q * mulMat m f * (1 - Q) at hm
  obtain ⟨hstart, hcol⟩ := proper_edge_start_sender P u hs hℓ hw hinput hsender
  have hc : PositiveEdgeCuts Q u s ℓ a := ⟨hstart, hcol, hreceiver⟩
  change blk (matD (properDirection m f) Q) (a + s) a ℓ i j =
    (blk Q (a + s) (a + s) ℓ * Tmat u ℓ * (1 - blk Q a a ℓ) +
      Zmat Q u s ℓ * blk Q a a ℓ - blk Q (a + s) (a + s) ℓ * Zmat Q u s ℓ) i j
  rw [hm]
  exact positive_edge_block Q u hc hw i j hi

/-- The positive rows of a physical edge, with all sender columns and the actual first response.
The input series is not truncated: only the multiplication matrix on the local edge is
read through degree `w`. In particular the first response still sees the full driver. -/
theorem window_actual_edge_positive_of_series {n a s w : ℕ} (P : Profile n)
    (u : LambdaField⟦X⟧) (hs : 0 < s) (hfit : a + s + (w + 1) ≤ Prof.span P + 1)
    (hinput : heightB P.cells (s - 1) = 1) (hsender : a = 0 ∨ heightB P.cells (a - 1) = 1)
    (hreceiver : let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
      ∀ i k, a + s < i → i < a + s + (w + 1) → a + s + (w + 1) ≤ k → ext Q i k = 0)
    (i j : Fin (w + 1)) (hi : i ≠ 0) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ s * u)
    blk (matD D Q) (a + s) a (w + 1) i j =
      ClosedPath.edge (blk Q a a (w + 1)) (blk Q (a + s) (a + s) (w + 1)) (coeffVec w u)
        (fun k => coeff (s + k.val) (drive Q u s)) i j := by
  intro Q D
  have hi' : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
  have h := proper_edge_motion_positive P u hs (Nat.succ_pos w) hfit hinput hsender hreceiver i j hi'
  change blk (matD D Q) (a + s) a (w + 1) i j =
    (blk Q (a + s) (a + s) (w + 1) * Tmat u (w + 1) * (1 - blk Q a a (w + 1)) +
      Zmat Q u s (w + 1) * blk Q a a (w + 1) -
      blk Q (a + s) (a + s) (w + 1) * Zmat Q u s (w + 1)) i j at h
  have hT : Tmat u (w + 1) = ClosedPath.multiplication (coeffVec w u) := by
    ext r c
    simp only [Tmat, ClosedPath.multiplication, Matrix.of_apply, Fin.le_def, coeffVec_apply]
  have hZ : Zmat Q u s (w + 1) =
      ClosedPath.multiplication (fun k : Fin (w + 1) => coeff (s + k.val) (drive Q u s)) := by
    ext r c
    simp only [Zmat, ClosedPath.multiplication, Matrix.of_apply, Fin.le_def, Nat.add_comm]
  simpa only [hT, hZ, ClosedPath.edge] using h

end SkewRestorationTensor
