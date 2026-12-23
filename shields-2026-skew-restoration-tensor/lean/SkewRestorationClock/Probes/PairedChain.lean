/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/PairedChain.lean (dependency closure of the cell admission)
import SkewRestorationClock.Probes.CompDriver
import SkewRestorationClock.Probes.CompCutsStrip

/-!
# The telescoping of `lem:private-return` from the paired comparison of `eq:edge`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "On the left we use only the common paired derivative multiplied by the
same `N_i`, not a restriction of the individual derivative to the columns of `I_i`.  Canceling `C` gives
the paired comparison of `eq:edge`. ... Thus the greatest-displacement trace argument of
`lem:stationary` telescopes over the single chain `I_0, …, I_{M-1}`, with zero source value."

`pairedEdge_of_comp`: if each of two readings `P`, `Q` of the mate has the compensated cuts
(`CompCuts`: the rows of the two windows vanish on later bands, the compensated columns of the first
vanish on earlier bands) for the same unit `N`, and the *sum* of the two motion expressions has its rows
on the second window vanishing past the first, then the sum of the two blocks of `eq:edge` holds.  The
vanishing for the sum is that of the common paired derivative, which is the source's.  No restriction of
the motion of one reading is used.

`mate_blocks_upper_stationary_P` is `mate_blocks_upper_stationary_C` with the individual edge identities
of the two mate readings replaced by this paired identity at every edge; the self identities of each
reading and the idempotence remain per reading.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {m : ℕ}

/-- The right side of `eq:edge` for a reading `P` at the edge `a → a + s`. -/
noncomputable def edgeRHS (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ a : ℕ) :
    Matrix (Fin ℓ) (Fin ℓ) K :=
  blk P (a + s) (a + s) ℓ * Tmat u ℓ * (1 - blk P a a ℓ) + Zmat P u s ℓ * blk P a a ℓ -
    blk P (a + s) (a + s) ℓ * Zmat P u s ℓ

theorem edgeBlockEq_iff (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ a : ℕ) :
    EdgeBlockEq P u s ℓ a ↔ blk (motionExpr P u s) (a + s) a ℓ = edgeRHS P u s ℓ a := Iff.rfl

/-- **The block of a product with `M_n` between two windows**, when the rows of the matrix on the
second window vanish past the first. -/
theorem blk_mul_tmat_of_local (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) {s ℓ a : ℕ}
    (hw : a + s + ℓ ≤ m + 1)
    (hloc : ∀ i k, i < ℓ → a + ℓ ≤ k → ext X (a + s + i) k = 0) :
    blk (X * mulMat m n) (a + s) a ℓ = blk X (a + s) a ℓ * Tmat n ℓ := by
  rw [show blk (X * mulMat m n) (a + s) a ℓ = blk X (a + s) a ℓ * blk (mulMat m n) a a ℓ from ?_]
  · congr 1
    ext i j
    simp only [blk, Matrix.of_apply, Tmat, ext_mulMat]
    have hi := i.2
    by_cases h : (j : ℕ) ≤ i
    · simp only [show a + (j : ℕ) ≤ a + i ∧ a + (i : ℕ) < m + 1 by omega, and_self, h,
        ↓reduceIte, show a + (i : ℕ) - (a + j) = (i : ℕ) - j by omega]
    · simp only [h, ↓reduceIte, show ¬ (a + (j : ℕ) ≤ a + i ∧ a + (i : ℕ) < m + 1) by omega]
  · refine block_mul _ _ _ _ _ _ (by omega) fun i j k hk => ?_
    rcases hk with hk | hk
    · rw [ext_mulMat]
      simp only [show ¬ (a + (j : ℕ) ≤ k ∧ k < m + 1) by omega, ↓reduceIte, mul_zero]
    · rw [hloc i k i.2 hk, zero_mul]

/-- **The paired comparison of `eq:edge` from the compensated cuts of the two readings and the locality
of the paired motion.** -/
theorem pairedEdge_of_comp {P Q : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {n u : K⟦X⟧} {s ℓ a : ℕ}
    (cP : CompCuts P n s ℓ a) (cQ : CompCuts Q n s ℓ a) (hn : constantCoeff n ≠ 0)
    (hsP : ∀ k, k < s → coeff k (drive P u s) = 0) (hsQ : ∀ k, k < s → coeff k (drive Q u s) = 0)
    (hw : a + s + ℓ ≤ m + 1)
    (hloc : ∀ i k, i < ℓ → a + ℓ ≤ k →
      ext (motionExpr P u s + motionExpr Q u s) (a + s + i) k = 0) :
    blk (motionExpr P u s) (a + s) a ℓ + blk (motionExpr Q u s) (a + s) a ℓ =
      edgeRHS P u s ℓ a + edgeRHS Q u s ℓ a := by
  have h1 := comp_motion_block P n u cP hsP hw
  have h2 := comp_motion_block Q n u cQ hsQ hw
  have h3 := blk_mul_tmat_of_local (motionExpr P u s + motionExpr Q u s) n hw hloc
  rw [Matrix.add_mul, blk_add, blk_add, h1, h2] at h3
  have e : (edgeRHS P u s ℓ a + edgeRHS Q u s ℓ a) * Tmat n ℓ =
      (blk (motionExpr P u s) (a + s) a ℓ + blk (motionExpr Q u s) (a + s) a ℓ) * Tmat n ℓ := by
    rw [Matrix.add_mul]
    exact h3
  cases ℓ with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
    rw [tmat_eq_mulMat] at e
    have hu : IsUnit (mulMat k n) := isUnit_mulMat (by simpa using Ne.isUnit hn)
    exact ((hu.mul_left_inj).mp e).symm

/-- One reading of a board at an edge: the motion identities and the self blocks, without the edge
block. -/
structure EdgeReadingS (D1 D0 : Derivation ℤ K K) (u : K⟦X⟧) (s ℓ a : ℕ)
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : Prop where
  mot1 : matD D1 P = motionExpr P u s
  mot0 : matD D0 P = motionExpr P u 0
  blk0 : EdgeBlockEq P u 0 ℓ a
  blk2 : EdgeBlockEq P u 0 ℓ (a + s)

/-- **The energy of an edge from the self blocks and the edge block**, with the edge block in the form
`edgeRHS`. -/
theorem energyExpr_eq_traces_P (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧)
    (s ℓ a : ℕ) (e0 : EdgeBlockEq P u 0 ℓ a) (e2 : EdgeBlockEq P u 0 ℓ (a + s)) :
    energyExpr (Tmat u ℓ) (blk P a a ℓ) (blk P (a + s) (a + s) ℓ) (Zmat P u s ℓ) =
      2 * Matrix.trace (Tmat u ℓ * edgeRHS P u s ℓ a) -
        Matrix.trace (Tmat u ℓ * blk (motionExpr P u 0) a a ℓ) -
        Matrix.trace (Tmat u ℓ * blk (motionExpr P u 0) (a + s) (a + s) ℓ) := by
  have hs : ∀ (B Z : Matrix (Fin ℓ) (Fin ℓ) K), Tmat u ℓ * Z = Z * Tmat u ℓ →
      Matrix.trace (Tmat u ℓ * (B * Tmat u ℓ * (1 - B) + Z * B - B * Z)) =
        Matrix.trace (Tmat u ℓ * (B * Tmat u ℓ * (1 - B))) := by
    intro B Z hZ
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
    have : Matrix.trace (Tmat u ℓ * (B * Z)) = Matrix.trace (Tmat u ℓ * (Z * B)) := by
      calc Matrix.trace (Tmat u ℓ * (B * Z)) = Matrix.trace (Z * (Tmat u ℓ * B)) := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = Matrix.trace (Tmat u ℓ * (Z * B)) := by
            rw [← Matrix.mul_assoc, ← hZ, Matrix.mul_assoc]
    rw [this]; ring
  unfold EdgeBlockEq at e0 e2
  simp only [add_zero] at e0 e2
  unfold edgeRHS
  rw [e0, e2, hs _ _ (tmat_zmat_comm P u 0 ℓ), hs _ _ (tmat_zmat_comm P u 0 ℓ)]
  rfl

/-- **The common value of `eq:energy` with the paired edge identity on the mate.** -/
theorem energy_sum_common_P {D1 D0 : Derivation ℤ K K} {u : K⟦X⟧} {s ℓ a : ℕ}
    {P1 P2 : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {Q1 Q2 : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (h1 : EdgeReadingS D1 D0 u s ℓ a P1) (h2 : EdgeReadingS D1 D0 u s ℓ a P2)
    (hpair : blk (motionExpr P1 u s) (a + s) a ℓ + blk (motionExpr P2 u s) (a + s) a ℓ =
      edgeRHS P1 u s ℓ a + edgeRHS P2 u s ℓ a)
    (g1 : EdgeReadingC D1 D0 u s ℓ a Q1) (g2 : EdgeReadingC D1 D0 u s ℓ a Q2)
    (hsum : P1 + P2 = Q1 + Q2) :
    energyExpr (Tmat u ℓ) (blk P1 a a ℓ) (blk P1 (a + s) (a + s) ℓ) (Zmat P1 u s ℓ) +
        energyExpr (Tmat u ℓ) (blk P2 a a ℓ) (blk P2 (a + s) (a + s) ℓ) (Zmat P2 u s ℓ) =
      energyExpr (Tmat u ℓ) (blk Q1 a a ℓ) (blk Q1 (a + s) (a + s) ℓ) (Zmat Q1 u s ℓ) +
        energyExpr (Tmat u ℓ) (blk Q2 a a ℓ) (blk Q2 (a + s) (a + s) ℓ) (Zmat Q2 u s ℓ) := by
  rw [energyExpr_eq_traces_P P1 u s ℓ a h1.blk0 h1.blk2,
    energyExpr_eq_traces_P P2 u s ℓ a h2.blk0 h2.blk2,
    energyExpr_eq_traces_C Q1 u s ℓ a g1.blk1 g1.blk0 g1.blk2,
    energyExpr_eq_traces_C Q2 u s ℓ a g2.blk1 g2.blk0 g2.blk2]
  have hall : ∀ (D : Derivation ℤ K K) (f : ℕ), (matD D P1 = motionExpr P1 u f) →
      (matD D P2 = motionExpr P2 u f) → (matD D Q1 = motionExpr Q1 u f) →
      (matD D Q2 = motionExpr Q2 u f) → ∀ c c' : ℕ,
      blk (motionExpr P1 u f) c c' ℓ + blk (motionExpr P2 u f) c c' ℓ =
        blk (motionExpr Q1 u f) c c' ℓ + blk (motionExpr Q2 u f) c c' ℓ := by
    intro D f a1 a2 b1 b2 c c'
    rw [← a1, ← a2, ← b1, ← b2, ← blk_add, ← blk_add, ← matD_add, ← matD_add, hsum]
  have e1 := hall D1 s h1.mot1 h2.mot1 g1.mot1 g2.mot1 (a + s) a
  have e0 := hall D0 0 h1.mot0 h2.mot0 g1.mot0 g2.mot0 a a
  have e2 := hall D0 0 h1.mot0 h2.mot0 g1.mot0 g2.mot0 (a + s) (a + s)
  have t : ∀ X Y X' Y' : Matrix (Fin ℓ) (Fin ℓ) K, X + Y = X' + Y' →
      Matrix.trace (Tmat u ℓ * X) + Matrix.trace (Tmat u ℓ * Y) =
        Matrix.trace (Tmat u ℓ * X') + Matrix.trace (Tmat u ℓ * Y') := by
    intro X Y X' Y' h
    rw [← Matrix.trace_add, ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.mul_add, h]
  have t1 := t _ _ _ _ e1
  have t0 := t _ _ _ _ e0
  have t2 := t _ _ _ _ e2
  have tp := t _ _ _ _ hpair
  linear_combination 2 * t1 - t0 - t2 - 2 * tp

/-- **`DriverData` for a positive driver with the paired edge identity on the mate.** -/
theorem driverData_of_readings_pos_P {D1 D0 : Derivation ℤ K K} {v s ℓ a M : ℕ}
    {PFp PFm PHp PHm : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hFp : ∀ i < M, EdgeReadingC D1 D0 ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) PFp)
    (hFm : ∀ i < M, EdgeReadingC D1 D0 ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) PFm)
    (hHp : ∀ i < M, EdgeReadingS D1 D0 ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) PHp)
    (hHm : ∀ i < M, EdgeReadingS D1 D0 ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) PHm)
    (hpair : ∀ i < M,
      blk (motionExpr PHp ((X : K⟦X⟧) ^ v) s) (a + i * s + s) (a + i * s) ℓ +
          blk (motionExpr PHm ((X : K⟦X⟧) ^ v) s) (a + i * s + s) (a + i * s) ℓ =
        edgeRHS PHp ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) +
          edgeRHS PHm ((X : K⟦X⟧) ^ v) s ℓ (a + i * s))
    (hsum : PFp + PFm = PHp + PHm)
    (stp : ∀ i ≤ M, blk PFp (a + i * s) (a + i * s) ℓ = blk PFp a a ℓ)
    (stm : ∀ i ≤ M, blk PFm (a + i * s) (a + i * s) ℓ = blk PFm a a ℓ)
    (htel : coeff s (drive PHp ((X : K⟦X⟧) ^ v) s) *
          (Matrix.trace (shiftMat ℓ v * blk PHp (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ v * blk PHp (a + 0 * s) (a + 0 * s) ℓ)) +
        coeff s (drive PHm ((X : K⟦X⟧) ^ v) s) *
          (Matrix.trace (shiftMat ℓ v * blk PHm (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ v * blk PHm (a + 0 * s) (a + 0 * s) ℓ)) = 0) :
    DriverData ℓ M (fun i => blk PHp (a + i * s) (a + i * s) ℓ)
      (fun i => blk PHm (a + i * s) (a + i * s) ℓ) v := by
  refine driverData_of_common (PFp := PFp) (PFm := PFm) (fun i hi => ?_) stp stm htel
  have := energy_sum_common_P (hHp i hi) (hHm i hi) (hpair i hi) (hFp i hi) (hFm i hi) hsum.symm
  rw [tmat_X_pow, show a + i * s + s = a + (i + 1) * s by ring] at this
  exact this

/-- One mate reading at an edge for the constant driver, without the edge block. -/
structure EdgeReading0S (D1 : Derivation ℤ K K) (s ℓ a : ℕ)
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : Prop where
  mot1 : matD D1 P = motionExpr P (1 : K⟦X⟧) s
  idem0 : blk P a a ℓ * blk P a a ℓ = blk P a a ℓ
  idem1 : blk P (a + s) (a + s) ℓ * blk P (a + s) (a + s) ℓ = blk P (a + s) (a + s) ℓ

/-- **The common energy for the constant driver with the paired edge identity on the mate.** -/
theorem energy_sum_common_zero_P {D1 : Derivation ℤ K K} {s ℓ a : ℕ}
    {P1 P2 Q1 Q2 : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (h1 : EdgeReading0S D1 s ℓ a P1) (h2 : EdgeReading0S D1 s ℓ a P2)
    (hpair : blk (motionExpr P1 1 s) (a + s) a ℓ + blk (motionExpr P2 1 s) (a + s) a ℓ =
      edgeRHS P1 1 s ℓ a + edgeRHS P2 1 s ℓ a)
    (g1 : EdgeReading0C D1 s ℓ a Q1) (g2 : EdgeReading0C D1 s ℓ a Q2)
    (hsum : P1 + P2 = Q1 + Q2) :
    energyExpr (Tmat (1 : K⟦X⟧) ℓ) (blk P1 a a ℓ) (blk P1 (a + s) (a + s) ℓ) (Zmat P1 1 s ℓ) +
        energyExpr (Tmat (1 : K⟦X⟧) ℓ) (blk P2 a a ℓ) (blk P2 (a + s) (a + s) ℓ)
          (Zmat P2 1 s ℓ) =
      energyExpr (Tmat (1 : K⟦X⟧) ℓ) (blk Q1 a a ℓ) (blk Q1 (a + s) (a + s) ℓ) (Zmat Q1 1 s ℓ) +
        energyExpr (Tmat (1 : K⟦X⟧) ℓ) (blk Q2 a a ℓ) (blk Q2 (a + s) (a + s) ℓ)
          (Zmat Q2 1 s ℓ) := by
  have self0 : ∀ (B : Matrix (Fin ℓ) (Fin ℓ) K), B * B = B →
      Matrix.trace (Tmat (1 : K⟦X⟧) ℓ * (B * Tmat (1 : K⟦X⟧) ℓ * (1 - B))) = 0 := by
    intro B hB
    rw [tmat_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, hB, sub_self,
      Matrix.trace_zero]
  have hexP : ∀ (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K), EdgeReading0S D1 s ℓ a P →
      energyExpr (Tmat (1 : K⟦X⟧) ℓ) (blk P a a ℓ) (blk P (a + s) (a + s) ℓ) (Zmat P 1 s ℓ) =
        2 * Matrix.trace (Tmat (1 : K⟦X⟧) ℓ * edgeRHS P 1 s ℓ a) := by
    intro P h
    unfold energyExpr edgeRHS
    rw [self0 _ h.idem0, self0 _ h.idem1]
    ring
  have hexQ : ∀ (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K), EdgeReading0C D1 s ℓ a P →
      energyExpr (Tmat (1 : K⟦X⟧) ℓ) (blk P a a ℓ) (blk P (a + s) (a + s) ℓ) (Zmat P 1 s ℓ) =
        2 * Matrix.trace (Tmat (1 : K⟦X⟧) ℓ * blk (motionExpr P 1 s) (a + s) a ℓ) := by
    intro P h
    have e1 := h.blk1
    unfold EdgeBlockEq at e1
    rw [e1]
    unfold energyExpr
    rw [self0 _ h.idem0, self0 _ h.idem1]
    ring
  rw [hexP P1 h1, hexP P2 h2, hexQ Q1 g1, hexQ Q2 g2]
  have e : blk (motionExpr P1 1 s) (a + s) a ℓ + blk (motionExpr P2 1 s) (a + s) a ℓ =
      blk (motionExpr Q1 1 s) (a + s) a ℓ + blk (motionExpr Q2 1 s) (a + s) a ℓ := by
    rw [← h1.mot1, ← h2.mot1, ← g1.mot1, ← g2.mot1, ← blk_add, ← blk_add, ← matD_add,
      ← matD_add, hsum]
  have t : ∀ X Y X' Y' : Matrix (Fin ℓ) (Fin ℓ) K, X + Y = X' + Y' →
      Matrix.trace (Tmat (1 : K⟦X⟧) ℓ * X) + Matrix.trace (Tmat (1 : K⟦X⟧) ℓ * Y) =
        Matrix.trace (Tmat (1 : K⟦X⟧) ℓ * X') + Matrix.trace (Tmat (1 : K⟦X⟧) ℓ * Y') := by
    intro X Y X' Y' h
    rw [← Matrix.trace_add, ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.mul_add, h]
  have t1 := t _ _ _ _ e
  have tp := t _ _ _ _ hpair
  linear_combination 2 * t1 - 2 * tp

/-- **`DriverData` for the constant driver with the paired edge identity on the mate.** -/
theorem driverData_of_readings_zero_P {D1 : Derivation ℤ K K} {s ℓ a M : ℕ}
    {PFp PFm PHp PHm : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hFp : ∀ i < M, EdgeReading0C D1 s ℓ (a + i * s) PFp)
    (hFm : ∀ i < M, EdgeReading0C D1 s ℓ (a + i * s) PFm)
    (hHp : ∀ i < M, EdgeReading0S D1 s ℓ (a + i * s) PHp)
    (hHm : ∀ i < M, EdgeReading0S D1 s ℓ (a + i * s) PHm)
    (hpair : ∀ i < M,
      blk (motionExpr PHp 1 s) (a + i * s + s) (a + i * s) ℓ +
          blk (motionExpr PHm 1 s) (a + i * s + s) (a + i * s) ℓ =
        edgeRHS PHp 1 s ℓ (a + i * s) + edgeRHS PHm 1 s ℓ (a + i * s))
    (hsum : PFp + PFm = PHp + PHm)
    (stp : ∀ i ≤ M, blk PFp (a + i * s) (a + i * s) ℓ = blk PFp a a ℓ)
    (stm : ∀ i ≤ M, blk PFm (a + i * s) (a + i * s) ℓ = blk PFm a a ℓ)
    (htel : coeff s (drive PHp ((X : K⟦X⟧) ^ 0) s) *
          (Matrix.trace (shiftMat ℓ 0 * blk PHp (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ 0 * blk PHp (a + 0 * s) (a + 0 * s) ℓ)) +
        coeff s (drive PHm ((X : K⟦X⟧) ^ 0) s) *
          (Matrix.trace (shiftMat ℓ 0 * blk PHm (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ 0 * blk PHm (a + 0 * s) (a + 0 * s) ℓ)) = 0) :
    DriverData ℓ M (fun i => blk PHp (a + i * s) (a + i * s) ℓ)
      (fun i => blk PHm (a + i * s) (a + i * s) ℓ) 0 := by
  refine driverData_of_common (PFp := PFp) (PFm := PFm) (fun i hi => ?_) stp stm htel
  have := energy_sum_common_zero_P (hHp i hi) (hHm i hi) (hpair i hi) (hFp i hi) (hFm i hi)
    hsum.symm
  rw [show a + i * s + s = a + (i + 1) * s by ring, ← pow_zero (X : K⟦X⟧), tmat_X_pow] at this
  simpa only [pow_zero] using this

variable {H : K⟦X⟧}

/-- **`DriverData` of the mate for a positive driver `z^v`, from the block identities.**  As
`Ribbon.driverData_boards_pos` with the reading blocks in place of the cuts. -/
theorem driverData_boards_pos_P
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, IsVariation D m H (X ^ k))
    {v s ℓ a M : ℕ} (hv : 1 ≤ v) (hsv : s + v ≤ m)
    (cFp : ∀ i < M, ReadingBlocks (projOp m LF H) ((X : K⟦X⟧) ^ v) s ℓ (a + i * s))
    (cFm : ∀ i < M, ReadingBlocks (projOp m (antiT LF) H) ((X : K⟦X⟧) ^ v) s ℓ (a + i * s))
    (sHp : ∀ i < M, EdgeBlockEq (projOp m LH H) ((X : K⟦X⟧) ^ v) 0 ℓ (a + i * s) ∧
      EdgeBlockEq (projOp m LH H) ((X : K⟦X⟧) ^ v) 0 ℓ (a + i * s + s))
    (sHm : ∀ i < M, EdgeBlockEq (projOp m (antiT LH) H) ((X : K⟦X⟧) ^ v) 0 ℓ (a + i * s) ∧
      EdgeBlockEq (projOp m (antiT LH) H) ((X : K⟦X⟧) ^ v) 0 ℓ (a + i * s + s))
    (pH : ∀ i < M,
      blk (motionExpr (projOp m LH H) ((X : K⟦X⟧) ^ v) s) (a + i * s + s) (a + i * s) ℓ +
          blk (motionExpr (projOp m (antiT LH) H) ((X : K⟦X⟧) ^ v) s) (a + i * s + s)
            (a + i * s) ℓ =
        edgeRHS (projOp m LH H) ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) +
          edgeRHS (projOp m (antiT LH) H) ((X : K⟦X⟧) ^ v) s ℓ (a + i * s))
    (stp : ∀ i ≤ M, blk (projOp m LF H) (a + i * s) (a + i * s) ℓ =
      blk (projOp m LF H) a a ℓ)
    (stm : ∀ i ≤ M, blk (projOp m (antiT LF) H) (a + i * s) (a + i * s) ℓ =
      blk (projOp m (antiT LF) H) a a ℓ)
    (htel : coeff s (drive (projOp m LH H) ((X : K⟦X⟧) ^ v) s) *
          (Matrix.trace (shiftMat ℓ v * blk (projOp m LH H) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ v * blk (projOp m LH H) (a + 0 * s) (a + 0 * s) ℓ)) +
        coeff s (drive (projOp m (antiT LH) H) ((X : K⟦X⟧) ^ v) s) *
          (Matrix.trace (shiftMat ℓ v * blk (projOp m (antiT LH) H) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ v * blk (projOp m (antiT LH) H) (a + 0 * s) (a + 0 * s) ℓ))
        = 0) :
    DriverData ℓ M (fun i => blk (projOp m LH H) (a + i * s) (a + i * s) ℓ)
      (fun i => blk (projOp m (antiT LH) H) (a + i * s) (a + i * s) ℓ) v := by
  obtain ⟨D1, hD1⟩ := hvar (s + v) (by omega) hsv
  obtain ⟨D0, hD0⟩ := hvar v hv (by omega)
  have e1 : (X : K⟦X⟧) ^ s * (X : K⟦X⟧) ^ v = X ^ (s + v) := (pow_add _ _ _).symm
  have e0 : (X : K⟦X⟧) ^ 0 * (X : K⟦X⟧) ^ v = X ^ v := by rw [pow_zero, one_mul]
  rw [← e1] at hD1
  rw [← e0] at hD0
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ hder hvar
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  refine driverData_of_readings_pos_P (D1 := D1) (D0 := D0)
    (fun i hi => ⟨motion_of_board hF h0F hlastF hD1, motion_of_board hF h0F hlastF hD0,
      (cFp i hi).1, (cFp i hi).2.1, (cFp i hi).2.2⟩)
    (fun i hi => ⟨motion_of_board hF' h0F' hlF' hD1, motion_of_board hF' h0F' hlF' hD0,
      (cFm i hi).1, (cFm i hi).2.1, (cFm i hi).2.2⟩)
    (fun i hi => ⟨motion_of_board hH h0H hlastH hD1, motion_of_board hH h0H hlastH hD0,
      (sHp i hi).1, (sHp i hi).2⟩)
    (fun i hi => ⟨motion_of_board hH' h0H' hlH' hD1, motion_of_board hH' h0H' hlH' hD0,
      (sHm i hi).1, (sHm i hi).2⟩)
    pH hsum stp stm htel


/-- **`DriverData` of the mate for the constant driver, from the block identities.** -/
theorem driverData_boards_zero_P
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, IsVariation D m H (X ^ k))
    {s ℓ a M : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    (cFp : ∀ i < M, ReadingBlocks0 (projOp m LF H) s ℓ (a + i * s))
    (cFm : ∀ i < M, ReadingBlocks0 (projOp m (antiT LF) H) s ℓ (a + i * s))
    (iHp : ∀ i < M, blk (projOp m LH H) (a + i * s) (a + i * s) ℓ *
        blk (projOp m LH H) (a + i * s) (a + i * s) ℓ = blk (projOp m LH H) (a + i * s) (a + i * s) ℓ ∧
      blk (projOp m LH H) (a + i * s + s) (a + i * s + s) ℓ *
        blk (projOp m LH H) (a + i * s + s) (a + i * s + s) ℓ =
          blk (projOp m LH H) (a + i * s + s) (a + i * s + s) ℓ)
    (iHm : ∀ i < M, blk (projOp m (antiT LH) H) (a + i * s) (a + i * s) ℓ *
        blk (projOp m (antiT LH) H) (a + i * s) (a + i * s) ℓ =
          blk (projOp m (antiT LH) H) (a + i * s) (a + i * s) ℓ ∧
      blk (projOp m (antiT LH) H) (a + i * s + s) (a + i * s + s) ℓ *
        blk (projOp m (antiT LH) H) (a + i * s + s) (a + i * s + s) ℓ =
          blk (projOp m (antiT LH) H) (a + i * s + s) (a + i * s + s) ℓ)
    (pH : ∀ i < M,
      blk (motionExpr (projOp m LH H) 1 s) (a + i * s + s) (a + i * s) ℓ +
          blk (motionExpr (projOp m (antiT LH) H) 1 s) (a + i * s + s) (a + i * s) ℓ =
        edgeRHS (projOp m LH H) 1 s ℓ (a + i * s) +
          edgeRHS (projOp m (antiT LH) H) 1 s ℓ (a + i * s))
    (stp : ∀ i ≤ M, blk (projOp m LF H) (a + i * s) (a + i * s) ℓ =
      blk (projOp m LF H) a a ℓ)
    (stm : ∀ i ≤ M, blk (projOp m (antiT LF) H) (a + i * s) (a + i * s) ℓ =
      blk (projOp m (antiT LF) H) a a ℓ)
    (htel : coeff s (drive (projOp m LH H) ((X : K⟦X⟧) ^ 0) s) *
          (Matrix.trace (shiftMat ℓ 0 * blk (projOp m LH H) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ 0 * blk (projOp m LH H) (a + 0 * s) (a + 0 * s) ℓ)) +
        coeff s (drive (projOp m (antiT LH) H) ((X : K⟦X⟧) ^ 0) s) *
          (Matrix.trace (shiftMat ℓ 0 * blk (projOp m (antiT LH) H) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ 0 * blk (projOp m (antiT LH) H) (a + 0 * s) (a + 0 * s) ℓ))
        = 0) :
    DriverData ℓ M (fun i => blk (projOp m LH H) (a + i * s) (a + i * s) ℓ)
      (fun i => blk (projOp m (antiT LH) H) (a + i * s) (a + i * s) ℓ) 0 := by
  obtain ⟨D1, hD1⟩ := hvar s hs hsm
  have e1 : (X : K⟦X⟧) ^ s * (1 : K⟦X⟧) = X ^ s := mul_one _
  rw [← e1] at hD1
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ hder hvar
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have rd : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))} {i : ℕ},
      IsPaddedInverse (mulMat m H) L C I → 0 ∉ C → Fin.last m ∉ I →
      ReadingBlocks0 (projOp m L H) s ℓ (a + i * s) →
      EdgeReading0C D1 s ℓ (a + i * s) (projOp m L H) := fun hL h0 hl c =>
    ⟨motion_of_board hL h0 hl hD1, c.2.1, c.2.2, c.1⟩
  have rdS : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))} {i : ℕ},
      IsPaddedInverse (mulMat m H) L C I → 0 ∉ C → Fin.last m ∉ I →
      (blk (projOp m L H) (a + i * s) (a + i * s) ℓ * blk (projOp m L H) (a + i * s) (a + i * s) ℓ =
        blk (projOp m L H) (a + i * s) (a + i * s) ℓ ∧
      blk (projOp m L H) (a + i * s + s) (a + i * s + s) ℓ *
        blk (projOp m L H) (a + i * s + s) (a + i * s + s) ℓ =
          blk (projOp m L H) (a + i * s + s) (a + i * s + s) ℓ) →
      EdgeReading0S D1 s ℓ (a + i * s) (projOp m L H) := fun hL h0 hl c =>
    ⟨motion_of_board hL h0 hl hD1, c.1, by simpa [add_assoc] using c.2⟩
  exact driverData_of_readings_zero_P
    (fun i hi => rd hF h0F hlastF (cFp i hi)) (fun i hi => rd hF' h0F' hlF' (cFm i hi))
    (fun i hi => rdS hH h0H hlastH (iHp i hi)) (fun i hi => rdS hH' h0H' hlH' (iHm i hi))
    pH hsum stp stm htel

section Mate

variable {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {CF IF CH IH : Finset (Fin (m + 1))}


/-- **The upper triangle of the changes of the mate vanishes, from the block identities.**  As
`Ribbon.mate_blocks_upper_stationary` with the reading blocks of the four readings (for every driver
`z^v`, `v < ℓ`) in place of the cuts of the chain: the windows are the private windows of one chain, in
or out of large intervals. -/
theorem mate_blocks_upper_stationary_P
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {s ℓ a M : ℕ} (hs : 1 ≤ s) (hsℓ : s + ℓ ≤ m + 1)
    (cFp : ∀ v, 1 ≤ v → v < ℓ → ∀ i < M,
      ReadingBlocks (projOp m LF jtSeries) ((X : LambdaField⟦X⟧) ^ v) s ℓ (a + i * s))
    (cFm : ∀ v, 1 ≤ v → v < ℓ → ∀ i < M,
      ReadingBlocks (projOp m (antiT LF) jtSeries) ((X : LambdaField⟦X⟧) ^ v) s ℓ (a + i * s))
    (sHp : ∀ v, 1 ≤ v → v < ℓ → ∀ i < M,
      EdgeBlockEq (projOp m LH jtSeries) ((X : LambdaField⟦X⟧) ^ v) 0 ℓ (a + i * s) ∧
      EdgeBlockEq (projOp m LH jtSeries) ((X : LambdaField⟦X⟧) ^ v) 0 ℓ (a + i * s + s))
    (sHm : ∀ v, 1 ≤ v → v < ℓ → ∀ i < M,
      EdgeBlockEq (projOp m (antiT LH) jtSeries) ((X : LambdaField⟦X⟧) ^ v) 0 ℓ (a + i * s) ∧
      EdgeBlockEq (projOp m (antiT LH) jtSeries) ((X : LambdaField⟦X⟧) ^ v) 0 ℓ (a + i * s + s))
    (pHv : ∀ v, 1 ≤ v → v < ℓ → ∀ i < M,
      blk (motionExpr (projOp m LH jtSeries) ((X : LambdaField⟦X⟧) ^ v) s) (a + i * s + s)
          (a + i * s) ℓ +
        blk (motionExpr (projOp m (antiT LH) jtSeries) ((X : LambdaField⟦X⟧) ^ v) s) (a + i * s + s)
          (a + i * s) ℓ =
        edgeRHS (projOp m LH jtSeries) ((X : LambdaField⟦X⟧) ^ v) s ℓ (a + i * s) +
          edgeRHS (projOp m (antiT LH) jtSeries) ((X : LambdaField⟦X⟧) ^ v) s ℓ (a + i * s))
    (c0Fp : ∀ i < M, ReadingBlocks0 (projOp m LF jtSeries) s ℓ (a + i * s))
    (c0Fm : ∀ i < M, ReadingBlocks0 (projOp m (antiT LF) jtSeries) s ℓ (a + i * s))
    (iHp : ∀ i < M, blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ *
        blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ =
          blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ ∧
      blk (projOp m LH jtSeries) (a + i * s + s) (a + i * s + s) ℓ *
        blk (projOp m LH jtSeries) (a + i * s + s) (a + i * s + s) ℓ =
          blk (projOp m LH jtSeries) (a + i * s + s) (a + i * s + s) ℓ)
    (iHm : ∀ i < M, blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ *
        blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ =
          blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ ∧
      blk (projOp m (antiT LH) jtSeries) (a + i * s + s) (a + i * s + s) ℓ *
        blk (projOp m (antiT LH) jtSeries) (a + i * s + s) (a + i * s + s) ℓ =
          blk (projOp m (antiT LH) jtSeries) (a + i * s + s) (a + i * s + s) ℓ)
    (p0H : ∀ i < M,
      blk (motionExpr (projOp m LH jtSeries) 1 s) (a + i * s + s) (a + i * s) ℓ +
          blk (motionExpr (projOp m (antiT LH) jtSeries) 1 s) (a + i * s + s) (a + i * s) ℓ =
        edgeRHS (projOp m LH jtSeries) 1 s ℓ (a + i * s) +
          edgeRHS (projOp m (antiT LH) jtSeries) 1 s ℓ (a + i * s))
    (stp : ∀ i ≤ M, blk (projOp m LF jtSeries) (a + i * s) (a + i * s) ℓ =
      blk (projOp m LF jtSeries) a a ℓ)
    (stm : ∀ i ≤ M, blk (projOp m (antiT LF) jtSeries) (a + i * s) (a + i * s) ℓ =
      blk (projOp m (antiT LF) jtSeries) a a ℓ)
    (hΔ : ∀ v, v < ℓ →
      Matrix.trace (shiftMat ℓ v * blk (projOp m LH jtSeries) (a + M * s) (a + M * s) ℓ) =
        Matrix.trace (shiftMat ℓ v * blk (projOp m LH jtSeries) (a + 0 * s) (a + 0 * s) ℓ)) :
    (∀ i < M, ∀ x y : Fin ℓ, x ≤ y →
      (blk (projOp m LH jtSeries) (a + (i + 1) * s) (a + (i + 1) * s) ℓ -
        blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ) x y = 0) ∧
    (∀ i < M, ∀ x y : Fin ℓ, x ≤ y →
      (blk (projOp m (antiT LH) jtSeries) (a + (i + 1) * s) (a + (i + 1) * s) ℓ -
        blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ) x y = 0) := by
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  have hblk : ∀ c : ℕ, blk (projOp m LH jtSeries) c c ℓ + blk (projOp m (antiT LH) jtSeries) c c ℓ =
      blk (projOp m LF jtSeries) c c ℓ + blk (projOp m (antiT LF) jtSeries) c c ℓ := by
    intro c
    rw [← blk_add, ← blk_add, hsum]
  have hopp : ∀ i < M, blk (projOp m (antiT LH) jtSeries) (a + (i + 1) * s) (a + (i + 1) * s) ℓ -
      blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ =
      -(blk (projOp m LH jtSeries) (a + (i + 1) * s) (a + (i + 1) * s) ℓ -
        blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ) := by
    intro i hi
    have h1 := hblk (a + i * s)
    have h2 := hblk (a + (i + 1) * s)
    rw [stp i hi.le, stm i hi.le] at h1
    rw [stp (i + 1) hi, stm (i + 1) hi] at h2
    ext x y
    have h3 := congrFun (congrFun h1 x) y
    have h4 := congrFun (congrFun h2 x) y
    simp only [Matrix.add_apply] at h3 h4
    simp only [Matrix.sub_apply, Matrix.neg_apply]
    linear_combination h4 - h3
  have hdata : ∀ v, DriverData ℓ M (fun i => blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ)
      (fun i => blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ) v := by
    intro v
    by_cases hv : ℓ ≤ v
    · exact driverData_large _ _ hv
    have hvℓ : v < ℓ := not_le.mp hv
    have htel : ∀ cp cm : LambdaField,
        cp * (Matrix.trace (shiftMat ℓ v *
              blk (projOp m LH jtSeries) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ v * blk (projOp m LH jtSeries) (a + 0 * s) (a + 0 * s) ℓ)) +
          cm * (Matrix.trace (shiftMat ℓ v *
              blk (projOp m (antiT LH) jtSeries) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ v *
              blk (projOp m (antiT LH) jtSeries) (a + 0 * s) (a + 0 * s) ℓ)) = 0 := fun cp cm =>
      htel_of_plus_end (shiftMat ℓ v) cp cm hsum (by simpa using stp M le_rfl)
        (by simpa using stm M le_rfl) (hΔ v hvℓ)
    rcases Nat.eq_zero_or_pos v with rfl | hvpos
    · exact driverData_boards_zero_P hF hH h0F h0H hlastF hlastH hH0 hχ
        (exists_letter_derivation m) (exists_variation m) hs (by omega) c0Fp c0Fm iHp iHm p0H stp
        stm (htel _ _)
    · exact driverData_boards_pos_P hF hH h0F h0H hlastF hlastH hH0 hχ
        (exists_letter_derivation m) (exists_variation m) hvpos (by omega) (cFp v hvpos hvℓ)
        (cFm v hvpos hvℓ) (sHp v hvpos hvℓ) (sHm v hvpos hvℓ) (pHv v hvpos hvℓ) stp stm (htel _ _)
  have key := stationary_all (K := LambdaField) M
    (fun i => blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ)
    (fun i => blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ) hopp hdata
  refine ⟨fun i hi x y hxy => key i hi y x (by exact_mod_cast hxy), fun i hi x y hxy => ?_⟩
  have := key i hi y x (by exact_mod_cast hxy)
  rw [hopp i hi]
  simp [this]


end Mate

end SkewRestorationClock.Ribbon
