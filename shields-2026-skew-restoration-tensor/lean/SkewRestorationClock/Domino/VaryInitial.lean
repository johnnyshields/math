/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryInitial.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryNeutral
import SkewRestorationClock.Domino.Block0

/-!
# The initial window: its flags are the words of the profile on `[0, p)`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two actual caps» (`lem:smaller`): "The
positive initial rows have the neutral upper triangle by `lem:period-sum` ... the initial row zero
... is absent" and `sec:domino` (`lem:register`): "the true initial proper period has the same
positive output rows, and its row zero is zero.  Hence the rank test recovers the actual initial
lists".

For a profile `P` with the cut `H_B(p - 1) = 1` (window `[0, p)`, `p = w + 1`) and a strip `S` whose
finite signal is that of `P`, `zeroRow0 (constM (cycProj S.L jtSeries S.û))` is the principal block
of the finite proper projection at `t = 0`: lower triangular gauges around a padded inverse whose
selected columns are the positions `k ≠ 0` with `Y(k) = 1` and whose selected rows are the positions
with `X(k) = 1`.

* `initial_window_data`: that factorization;
* `initial_flags`: for `k < p`, `Y(k) = 1 ↔ ¬ RowInPrev Q₀ k` (`k ≠ 0`) and
  `X(k) = 1 ↔ ¬ ColInNext Q₀ k`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix

local notation "oblk" => SkewRestorationClock.Operators.blk

/-- The matrix with row `0` replaced by zero. -/
def zeroRow0 {n : ℕ} {K : Type*} [Field K] (X : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if (a : ℕ) = 0 then 0 else X a b

theorem zeroRow0_mul {n : ℕ} {K : Type*} [Field K] (X T : Matrix (Fin n) (Fin n) K) :
    zeroRow0 (X * T) = zeroRow0 X * T := by
  ext a b
  simp only [zeroRow0, Matrix.of_apply, Matrix.mul_apply]
  split_ifs with h
  · simp
  · rfl

/-- **The initial window of the finite proper projection at `t = 0`**: lower triangular gauges
around a padded inverse of the local square, equal to `Q₀` (row `0` zeroed) of the cyclic projection. -/
theorem initial_window_data {n : ℕ} (P : Profile n) {w : ℕ} (hm : 2 * (w + 1) ≤ Prof.span P)
    (h : heightB P.cells w = 1) (S : AnyStrip LambdaField (w + 1) jtSeries)
    (hS : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) :
    ∃ (A B L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (C I : Finset (Fin (w + 1))),
      LowerUnit A ∧ LowerUnit B ∧ IsPaddedInverse (mulMat w jtSeries) L C I ∧
      zeroRow0 (constM (cycProj S.L jtSeries S.û)) = A * L * B ∧
      (∀ k : Fin (w + 1), k ∈ C ↔ ((k : ℕ) ≠ 0 ∧ wordY P.cells k = 1)) ∧
      (∀ k : Fin (w + 1), k ∈ I ↔ wordX P.cells k = 1) := by
  have hw : w < Prof.span P := by omega
  have hw' : 0 + (w + 1) ≤ Prof.span P + 1 := by omega
  have hLf := Prof.isPaddedInverse_properPaddedInverse P
  have h0 := Prof.properPadded_zero_notMem P
  have hrow : ∀ j, Prof.properPaddedInverse P 0 j = 0 := hLf.row_eq_zero 0 h0
  have hr : ∀ j : Fin (w + 1), oblk (Prof.properPaddedInverse P) 0 0 (w + 1) 0 j = 0 := by
    intro j
    simp only [SkewRestorationClock.Operators.blk, Matrix.of_apply, zero_add, Fin.val_zero]
    unfold SkewRestorationClock.Operators.ext
    have hj := j.2
    rw [dif_pos (And.intro (by omega) (by omega))]
    exact hrow _
  have hU1 : constantCoeff (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = 1 :=
    SkewRestorationClock.Operators.constantCoeff_unitU _ _ hrow
  have hPI : IsPaddedInverse (mulMat w jtSeries) (oblk (Prof.properPaddedInverse P) 0 0 (w + 1))
      (Finset.univ.filter fun j : Fin (w + 1) =>
        winEmb 0 w (by omega) j ∈ Finset.univ.image (Prof.properCol P))
      (Finset.univ.filter fun j : Fin (w + 1) =>
        winEmb 0 w (by omega) j ∈ Finset.univ.image (Prof.properRow P)) :=
    isPaddedInverse_blk hLf hw' (fun k l hk _ => absurd hk (Nat.not_lt_zero _))
      (by simpa using isCut_properPaddedInverse P hw h)
  have hAU : LowerUnit (mulMat w (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)⁻¹) := by
    refine ⟨fun a c hac => by simp [mulMat_apply, not_le.mpr hac], fun a => ?_⟩
    simp [mulMat_apply, PowerSeries.constantCoeff_inv, hU1]
  have hJ : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
  have hBU : LowerUnit (mulMat w (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P)
      jtSeries)) :=
    lowerUnit_mulMat (by rw [map_mul, hU1, mul_one]; exact hJ)
  have ent : ∀ a b : Fin (w + 1),
      (mulMat w (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)⁻¹ *
        oblk (Prof.properPaddedInverse P) 0 0 (w + 1) *
        mulMat w (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) a b =
      if (a : ℕ) = 0 then 0 else constantCoeff (cycProj S.L jtSeries S.û a b) := by
    intro a b
    by_cases ha : (a : ℕ) = 0
    · have h0' : a = 0 := Fin.ext ha
      rw [if_pos ha, h0']
      exact first_row_projOpOf (oblk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries _ hr b
    · rw [if_neg ha]
      have h1 := initial_period (Nat.succ_pos w) (by omega) hLf h0
        (Prof.properPadded_last_notMem P) S hS a b (Nat.one_le_iff_ne_zero.mpr ha)
      rw [h1, ← block0_factor P hw h]
      simp [SkewRestorationClock.Operators.blk, SkewRestorationClock.Operators.ext]
      have ha2 := a.2
      have hb2 := b.2
      rw [dif_pos (And.intro (by omega) (by omega))]
  refine ⟨_, _, _, _, _, hAU, hBU, hPI, ?_, ?_, ?_⟩
  · ext a b
    simp only [zeroRow0, Matrix.of_apply, constM, Matrix.map_apply]
    rw [ent a b]
  · intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, winEmb, zero_add,
      mem_properCol_iff]
    constructor
    · rintro ⟨hy, hne⟩
      exact ⟨fun hk => hne (Fin.ext (by simpa using hk)), hy⟩
    · rintro ⟨hne, hy⟩
      exact ⟨hy, fun hk => hne (by simpa using congrArg Fin.val hk)⟩
  · intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, winEmb, zero_add,
      mem_properRow_iff]
    have hk := k.2
    constructor
    · rintro ⟨hx, -⟩; exact hx
    · intro hx
      refine ⟨hx, fun hk' => ?_⟩
      have := congrArg Fin.val hk'
      simp at this
      omega

/-- **The initial flags are the words.** -/
theorem initial_flags {n : ℕ} (P : Profile n) {w : ℕ} (hm : 2 * (w + 1) ≤ Prof.span P)
    (h : heightB P.cells w = 1) (S : AnyStrip LambdaField (w + 1) jtSeries)
    (hS : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) (k : Fin (w + 1)) :
    ((k : ℕ) ≠ 0 → (wordY P.cells k = 1 ↔
      ¬ RowInPrev (zeroRow0 (constM (cycProj S.L jtSeries S.û))) k)) ∧
    (wordX P.cells k = 1 ↔ ¬ ColInNext (zeroRow0 (constM (cycProj S.L jtSeries S.û))) k) := by
  obtain ⟨A, B, L, C, I, hA, hB, hL, hQ, hC, hI⟩ := initial_window_data P hm h S hS
  have hlow : ∀ i c : Fin (w + 1), i < c → mulMat w jtSeries i c = 0 := fun i c h' => by
    simp [mulMat_apply, not_le.mpr h']
  rw [hQ]
  refine ⟨fun hk => ?_, ?_⟩
  · rw [← mem_iff_not_rowInPrev hL hlow hA hB k, hC k]
    exact ⟨fun hy => ⟨hk, hy⟩, fun hy => hy.2⟩
  · rw [← mem_I_iff_not_colInNext hL hlow hA hB k, hI k]

end SkewRestorationClock.Domino
