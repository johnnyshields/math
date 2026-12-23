/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/InitialTripleSumZero.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.InitialTripleSum

/-!
# The initial-triple sum for the driver `z^0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`lem:free-stop`:
"Subtract the derivative of the initial square with low input `u`, using idempotence at `u = 1`").

For `u = 1` each head vanishes on its own: the first column of the projection `P = M_{1/U} L M_V` is zero
(`L V = L M_H (1 - L H) = L H - L H = 0` by `L M_H L = L`), and the principal block `B` at the window `0`
is idempotent (the cut at `w + 1`), so `edV B B B 1 x = B (x - B x) = 0`.  `initial_triple_sum_all` is
`initial_triple_sum_mono` for every driver `z^k`, `0 ≤ k ≤ w`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- **The first column of the projection vanishes.** -/
theorem projOp_mulVec_e0 {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) :
    projOp m L jtSeries *ᵥ (e0 m : Fin (m + 1) → LambdaField) = 0 := by
  have hLL := hL.mul_mul_self
  have e1 : coeffVec m (valueV m L jtSeries) =
      mulMat m jtSeries *ᵥ ((e0 m : Fin (m + 1) → LambdaField) - L *ᵥ coeffVec m jtSeries) := by
    unfold valueV unitU
    rw [← mulMat_mulVec]
    congr 1
    ext i
    rw [coeffVec_apply, map_sub, coeff_one, coeff_ofVec_of_lt _ i.2]
    by_cases hi : (i : ℕ) = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      simp [e0]
    · have hi0 : i ≠ 0 := fun h => hi (by simp [h])
      simp [e0, Pi.single_apply, hi, hi0]
  have hV : L *ᵥ coeffVec m (valueV m L jtSeries) = 0 := by
    rw [e1, Matrix.mulVec_sub (mulMat m jtSeries), mulMat_mulVec_e0, Matrix.mulVec_sub L,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hLL]
    simp
  rw [projOp_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [show mulMat m (valueV m L jtSeries) *ᵥ (e0 m : Fin (m + 1) → LambdaField) =
    coeffVec m (valueV m L jtSeries) from mulMat_mulVec_e0 _, hV]
  simp

/-- **The principal block at the window `0` has first column zero.** -/
theorem blk_mulVec_e0_zero {m w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hw : w + 1 ≤ m + 1) :
    Operators.blk (projOp m L jtSeries) 0 0 (w + 1) *ᵥ (e0 w : Fin (w + 1) → LambdaField) = 0 := by
  have h := projOp_mulVec_e0 hL
  ext i
  have hi := congrFun h ⟨i, by omega⟩
  rw [e0, Matrix.mulVec_single_one] at hi ⊢
  have hx : Operators.ext (projOp m L jtSeries) (i : ℕ) 0 =
      projOp m L jtSeries ⟨i, by omega⟩ 0 := by
    unfold Operators.ext
    rw [dif_pos ⟨by omega, by omega⟩]
    rfl
  simp only [Matrix.col_apply, Pi.zero_apply] at hi ⊢
  simp only [Operators.blk, Matrix.of_apply, Nat.zero_add, Fin.val_zero]
  rw [hx]
  exact hi

/-- **The principal block at the window `0` is idempotent**, given the cut at `w + 1`. -/
theorem blk_idem_zero {m w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (hw : w + 1 ≤ m + 1) (hc : IsCut L (w + 1)) :
    Operators.blk (projOp m L jtSeries) 0 0 (w + 1) * Operators.blk (projOp m L jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m L jtSeries) 0 0 (w + 1) := by
  have hP := projOp_idem hL h0
  have ha := cutAt_projOp_of_isCut L jtSeries hc
  have h := block_mul (projOp m L jtSeries) (projOp m L jtSeries) 0 0 0 (w + 1) (by omega)
    (fun i j k hk => by
      rcases hk with hk | hk
      · omega
      · have : ext (projOp m L jtSeries) (0 + i) k = 0 := by
          unfold Operators.ext
          split_ifs with hh
          · exact ha ⟨0 + i, hh.1⟩ ⟨k, hh.2⟩ (by have := i.2; simp; omega) (by simpa using hk)
          · rfl
        rw [this, zero_mul])
  rw [← h, hP]

/-- **The edge expression of an idempotent block with first column zero vanishes at `u = 1`.** -/
theorem edV_one_zero {w : ℕ} (B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hB0 : B *ᵥ (e0 w : Fin (w + 1) → LambdaField) = 0) (hBB : B * B = B)
    (x : Fin (w + 1) → LambdaField) : edV B B B (e0 w) x = 0 := by
  have h0 : ∀ y : Fin (w + 1) → LambdaField, rm (0 : Fin (w + 1) → LambdaField) y = 0 := fun y => by
    have := rm_smul_left (e0 w) y (0 : LambdaField)
    simpa using this
  unfold edV
  rw [hB0, rm_e0_left, h0, h0]
  have : B *ᵥ (x - B *ᵥ x) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hBB, sub_self]
  simp [this]

/-- **The initial-triple sum of the two reads is common to source and mate, for the input `z^k`,
`0 ≤ k ≤ w`.** -/
theorem initial_triple_sum_all {m w k : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hw : w + 1 ≤ m + 1) (cF : IsCut LF (w + 1)) (cG : IsCut (antiT LF) (w + 1))
    (cH : IsCut LH (w + 1)) (cK : IsCut (antiT LH) (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hkw : k ≤ w) (x : Fin (w + 1) → LambdaField) :
    InKe w
      ((edV (Operators.blk (projOp m LH jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp m LH jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp m LH jtSeries) 0 0 (w + 1)) (mono w k) x +
        edV (Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) (mono w k) x) -
        (edV (Operators.blk (projOp m LF jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp m LF jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp m LF jtSeries) 0 0 (w + 1)) (mono w k) x +
        edV (Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) (mono w k) x)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · obtain ⟨hF', h0F', -⟩ := board_antiT hF h0F hlastF
    obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
    have e : (mono w 0 : Fin (w + 1) → LambdaField) = e0 w := by
      funext i
      simp [mono, e0, Pi.single_apply]
    rw [e, edV_one_zero _ (blk_mulVec_e0_zero hH hw) (blk_idem_zero hH h0H hw cH),
      edV_one_zero _ (blk_mulVec_e0_zero hH' hw) (blk_idem_zero hH' h0H' hw cK),
      edV_one_zero _ (blk_mulVec_e0_zero hF hw) (blk_idem_zero hF h0F hw cF),
      edV_one_zero _ (blk_mulVec_e0_zero hF' hw) (blk_idem_zero hF' h0F' hw cG)]
    simpa using inKe_zero
  · exact initial_triple_sum_mono hF hH h0F h0H hlastF hlastH hχ hw cF cG cH cK hvar hk1 hkw x

end SkewRestorationClock.Cell
