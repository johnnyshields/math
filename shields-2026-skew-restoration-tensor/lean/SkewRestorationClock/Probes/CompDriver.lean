/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CompDriver.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.CompEdgeBlock
import SkewRestorationClock.Ribbon.DriverChain
import SkewRestorationClock.Ribbon.DriverBoards
import SkewRestorationClock.Ribbon.PrivateStationary

/-!
# The driver data from `eq:edge` on the blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:stationary`) and «Calibration on the pitch grid» (`lem:private-return`, "canceling `C`
gives `eq:edge`").

`Ribbon.EdgeReading` consumes the cut hypotheses `Operators.EdgeCuts` only to obtain the block
identity of `Operators.edge_block`, the conclusion `EdgeBlockEq`.  `EdgeReadingC` takes the three
block identities (at the edge and at the two self windows) in place of the cuts.  They hold under
the compensated cuts (`Operators.edge_block_of_comp`), so that the driver data of a mate along a
chain of private windows inside large intervals follows from the same energy and telescoping
arguments (`driverData_of_readings_pos_C`, `driverData_of_readings_zero_C`: the proofs of
`Ribbon.driverData_of_readings_*` with `EdgeBlockEq` for the cuts).
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {m : ℕ}

/-- The conclusion of `Operators.edge_block` at the edge `a → a + s`. -/
def EdgeBlockEq (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ a : ℕ) : Prop :=
  blk (motionExpr P u s) (a + s) a ℓ =
    blk P (a + s) (a + s) ℓ * Tmat u ℓ * (1 - blk P a a ℓ) + Zmat P u s ℓ * blk P a a ℓ -
      blk P (a + s) (a + s) ℓ * Zmat P u s ℓ

/-- `EdgeReading` with the block identities of `eq:edge` in place of the cuts. -/
structure EdgeReadingC (D1 D0 : Derivation ℤ K K) (u : K⟦X⟧) (s ℓ a : ℕ)
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : Prop where
  mot1 : matD D1 P = motionExpr P u s
  mot0 : matD D0 P = motionExpr P u 0
  blk1 : EdgeBlockEq P u s ℓ a
  blk0 : EdgeBlockEq P u 0 ℓ a
  blk2 : EdgeBlockEq P u 0 ℓ (a + s)

/-- The cuts give the block identities. -/
theorem EdgeBlockEq.of_cuts {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {u : K⟦X⟧} {s ℓ a : ℕ}
    (hc : EdgeCuts P u s ℓ a) (hw : a + s + ℓ ≤ m + 1) : EdgeBlockEq P u s ℓ a :=
  edge_block P u hc hw

/-- **The energy of an edge from the block identities.** -/
theorem energyExpr_eq_traces_C (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧)
    (s ℓ a : ℕ) (e1 : EdgeBlockEq P u s ℓ a) (e0 : EdgeBlockEq P u 0 ℓ a)
    (e2 : EdgeBlockEq P u 0 ℓ (a + s)) :
    energyExpr (Tmat u ℓ) (blk P a a ℓ) (blk P (a + s) (a + s) ℓ) (Zmat P u s ℓ) =
      2 * Matrix.trace (Tmat u ℓ * blk (motionExpr P u s) (a + s) a ℓ) -
        Matrix.trace (Tmat u ℓ * blk (motionExpr P u 0) a a ℓ) -
        Matrix.trace (Tmat u ℓ * blk (motionExpr P u 0) (a + s) (a + s) ℓ) := by
  have hs : ∀ (c : ℕ) (B Z : Matrix (Fin ℓ) (Fin ℓ) K), Tmat u ℓ * Z = Z * Tmat u ℓ →
      Matrix.trace (Tmat u ℓ * (B * Tmat u ℓ * (1 - B) + Z * B - B * Z)) =
        Matrix.trace (Tmat u ℓ * (B * Tmat u ℓ * (1 - B))) := by
    intro c B Z hZ
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
    have : Matrix.trace (Tmat u ℓ * (B * Z)) = Matrix.trace (Tmat u ℓ * (Z * B)) := by
      calc Matrix.trace (Tmat u ℓ * (B * Z)) = Matrix.trace (Z * (Tmat u ℓ * B)) := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = Matrix.trace (Tmat u ℓ * (Z * B)) := by
            rw [← Matrix.mul_assoc, ← hZ, Matrix.mul_assoc]
    rw [this]; ring
  unfold EdgeBlockEq at e1 e0 e2
  rw [e1]
  simp only [add_zero] at e0 e2 ⊢
  rw [e0, e2, hs 0 _ _ (tmat_zmat_comm P u 0 ℓ), hs 0 _ _ (tmat_zmat_comm P u 0 ℓ)]
  rfl

/-- **The common value of `eq:energy`, from the block identities.** -/
theorem energy_sum_common_C {D1 D0 : Derivation ℤ K K} {u : K⟦X⟧} {s ℓ a : ℕ}
    {P1 P2 Q1 Q2 : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (h1 : EdgeReadingC D1 D0 u s ℓ a P1) (h2 : EdgeReadingC D1 D0 u s ℓ a P2)
    (g1 : EdgeReadingC D1 D0 u s ℓ a Q1) (g2 : EdgeReadingC D1 D0 u s ℓ a Q2)
    (hsum : P1 + P2 = Q1 + Q2) :
    energyExpr (Tmat u ℓ) (blk P1 a a ℓ) (blk P1 (a + s) (a + s) ℓ) (Zmat P1 u s ℓ) +
        energyExpr (Tmat u ℓ) (blk P2 a a ℓ) (blk P2 (a + s) (a + s) ℓ) (Zmat P2 u s ℓ) =
      energyExpr (Tmat u ℓ) (blk Q1 a a ℓ) (blk Q1 (a + s) (a + s) ℓ) (Zmat Q1 u s ℓ) +
        energyExpr (Tmat u ℓ) (blk Q2 a a ℓ) (blk Q2 (a + s) (a + s) ℓ) (Zmat Q2 u s ℓ) := by
  rw [energyExpr_eq_traces_C P1 u s ℓ a h1.blk1 h1.blk0 h1.blk2,
    energyExpr_eq_traces_C P2 u s ℓ a h2.blk1 h2.blk0 h2.blk2,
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
  linear_combination 2 * t1 - t0 - t2

/-- **`DriverData` for a positive driver, from the block identities on every edge.** -/
theorem driverData_of_readings_pos_C {D1 D0 : Derivation ℤ K K} {v s ℓ a M : ℕ}
    {PFp PFm PHp PHm : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hFp : ∀ i < M, EdgeReadingC D1 D0 ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) PFp)
    (hFm : ∀ i < M, EdgeReadingC D1 D0 ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) PFm)
    (hHp : ∀ i < M, EdgeReadingC D1 D0 ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) PHp)
    (hHm : ∀ i < M, EdgeReadingC D1 D0 ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) PHm)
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
  have := energy_sum_common_C (hHp i hi) (hHm i hi) (hFp i hi) (hFm i hi) hsum.symm
  rw [tmat_X_pow, show a + i * s + s = a + (i + 1) * s by ring] at this
  exact this

/-- **A principal block of a projection is idempotent on the compensated columns**: if `P P = P`,
the rows of `P` on the window vanish after it and the columns of `K = P N` on the window vanish
before it, then `A A = A` (the block `C` of the unit `N` cancels). -/
theorem blk_idem_comp (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧)
    (hn : constantCoeff n ≠ 0) (hP : P * P = P) (b ℓ : ℕ) (hb : b + ℓ ≤ m + 1)
    (hrows : ∀ i k, i < ℓ → b + ℓ ≤ k → ext P (b + i) k = 0)
    (hcols : ∀ k l, b ≤ l → l < b + ℓ → k < b → ext (P * mulMat m n) k l = 0) :
    blk P b b ℓ * blk P b b ℓ = blk P b b ℓ := by
  have hK := blk_comp_diag P n b hb hrows
  have h1 : blk (P * (P * mulMat m n)) b b ℓ = blk P b b ℓ * blk (P * mulMat m n) b b ℓ := by
    refine block_mul _ _ _ _ _ _ hb fun i j k hk => ?_
    rcases hk with hk | hk
    · rw [hcols k (b + j) (by omega) (by omega) hk, mul_zero]
    · rw [hrows i k i.2 hk, zero_mul]
  rw [← Matrix.mul_assoc, hP, hK] at h1
  cases ℓ with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
    rw [tmat_eq_mulMat] at h1
    have hu : IsUnit (mulMat k n) := isUnit_mulMat (by simpa using Ne.isUnit hn)
    have h2 : (blk P b b (k + 1) * blk P b b (k + 1)) * mulMat k n = blk P b b (k + 1) * mulMat k n := by
      rw [Matrix.mul_assoc]; exact h1.symm
    exact (hu.mul_left_inj).mp h2

/-- One reading of a board at an edge for the constant driver, from the block identities. -/
structure EdgeReading0C (D1 : Derivation ℤ K K) (s ℓ a : ℕ)
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : Prop where
  mot1 : matD D1 P = motionExpr P (1 : K⟦X⟧) s
  idem0 : blk P a a ℓ * blk P a a ℓ = blk P a a ℓ
  idem1 : blk P (a + s) (a + s) ℓ * blk P (a + s) (a + s) ℓ = blk P (a + s) (a + s) ℓ
  blk1 : EdgeBlockEq P (1 : K⟦X⟧) s ℓ a

/-- **The common energy for the constant driver, from the block identities.** -/
theorem energy_sum_common_zero_C {D1 : Derivation ℤ K K} {s ℓ a : ℕ}
    {P1 P2 Q1 Q2 : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (h1 : EdgeReading0C D1 s ℓ a P1) (h2 : EdgeReading0C D1 s ℓ a P2)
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
  have hex : ∀ (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K), EdgeReading0C D1 s ℓ a P →
      energyExpr (Tmat (1 : K⟦X⟧) ℓ) (blk P a a ℓ) (blk P (a + s) (a + s) ℓ) (Zmat P 1 s ℓ) =
        2 * Matrix.trace (Tmat (1 : K⟦X⟧) ℓ * blk (motionExpr P 1 s) (a + s) a ℓ) := by
    intro P h
    have e1 := h.blk1
    unfold EdgeBlockEq at e1
    rw [e1]
    unfold energyExpr
    rw [self0 _ h.idem0, self0 _ h.idem1]
    ring
  rw [hex P1 h1, hex P2 h2, hex Q1 g1, hex Q2 g2]
  have e : blk (motionExpr P1 1 s) (a + s) a ℓ + blk (motionExpr P2 1 s) (a + s) a ℓ =
      blk (motionExpr Q1 1 s) (a + s) a ℓ + blk (motionExpr Q2 1 s) (a + s) a ℓ := by
    rw [← h1.mot1, ← h2.mot1, ← g1.mot1, ← g2.mot1, ← blk_add, ← blk_add, ← matD_add,
      ← matD_add, hsum]
  have := congrArg (fun M => Matrix.trace (Tmat (1 : K⟦X⟧) ℓ * M)) e
  simp only [Matrix.mul_add, Matrix.trace_add] at this
  linear_combination 2 * this

/-- **`DriverData` for the constant driver, from the block identities on every edge.** -/
theorem driverData_of_readings_zero_C {D1 : Derivation ℤ K K} {s ℓ a M : ℕ}
    {PFp PFm PHp PHm : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hFp : ∀ i < M, EdgeReading0C D1 s ℓ (a + i * s) PFp)
    (hFm : ∀ i < M, EdgeReading0C D1 s ℓ (a + i * s) PFm)
    (hHp : ∀ i < M, EdgeReading0C D1 s ℓ (a + i * s) PHp)
    (hHm : ∀ i < M, EdgeReading0C D1 s ℓ (a + i * s) PHm)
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
  have := energy_sum_common_zero_C (hHp i hi) (hHm i hi) (hFp i hi) (hFm i hi) hsum.symm
  rw [show a + i * s + s = a + (i + 1) * s by ring, ← pow_zero (X : K⟦X⟧), tmat_X_pow] at this
  simpa only [pow_zero] using this

/-- The block identities of `eq:edge` for a reading at the edge and at the two self windows. -/
def ReadingBlocks (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ a : ℕ) : Prop :=
  EdgeBlockEq P u s ℓ a ∧ EdgeBlockEq P u 0 ℓ a ∧ EdgeBlockEq P u 0 ℓ (a + s)

/-- The cuts give the reading blocks. -/
theorem ReadingBlocks.of_cuts {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {u : K⟦X⟧} {s ℓ a : ℕ}
    (h : ReadingCuts P u s ℓ a) (hw : a + s + ℓ ≤ m + 1) : ReadingBlocks P u s ℓ a :=
  ⟨edge_block P u h.1 hw, edge_block P u h.2.1 (by omega), edge_block P u h.2.2 (by omega)⟩

variable {H : K⟦X⟧}

/-- **`DriverData` of the mate for a positive driver `z^v`, from the block identities.**  As
`Ribbon.driverData_boards_pos` with the reading blocks in place of the cuts. -/
theorem driverData_boards_pos_C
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
    (cHp : ∀ i < M, ReadingBlocks (projOp m LH H) ((X : K⟦X⟧) ^ v) s ℓ (a + i * s))
    (cHm : ∀ i < M, ReadingBlocks (projOp m (antiT LH) H) ((X : K⟦X⟧) ^ v) s ℓ (a + i * s))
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
  refine driverData_of_readings_pos_C (D1 := D1) (D0 := D0)
    (fun i hi => ⟨motion_of_board hF h0F hlastF hD1, motion_of_board hF h0F hlastF hD0,
      (cFp i hi).1, (cFp i hi).2.1, (cFp i hi).2.2⟩)
    (fun i hi => ⟨motion_of_board hF' h0F' hlF' hD1, motion_of_board hF' h0F' hlF' hD0,
      (cFm i hi).1, (cFm i hi).2.1, (cFm i hi).2.2⟩)
    (fun i hi => ⟨motion_of_board hH h0H hlastH hD1, motion_of_board hH h0H hlastH hD0,
      (cHp i hi).1, (cHp i hi).2.1, (cHp i hi).2.2⟩)
    (fun i hi => ⟨motion_of_board hH' h0H' hlH' hD1, motion_of_board hH' h0H' hlH' hD0,
      (cHm i hi).1, (cHm i hi).2.1, (cHm i hi).2.2⟩)
    hsum stp stm htel

/-- The block identity and the idempotence of the two principal blocks, for the constant driver. -/
def ReadingBlocks0 (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (s ℓ a : ℕ) : Prop :=
  EdgeBlockEq P (1 : K⟦X⟧) s ℓ a ∧ blk P a a ℓ * blk P a a ℓ = blk P a a ℓ ∧
    blk P (a + s) (a + s) ℓ * blk P (a + s) (a + s) ℓ = blk P (a + s) (a + s) ℓ

/-- **`DriverData` of the mate for the constant driver, from the block identities.** -/
theorem driverData_boards_zero_C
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
    (cHp : ∀ i < M, ReadingBlocks0 (projOp m LH H) s ℓ (a + i * s))
    (cHm : ∀ i < M, ReadingBlocks0 (projOp m (antiT LH) H) s ℓ (a + i * s))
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
  exact driverData_of_readings_zero_C
    (fun i hi => rd hF h0F hlastF (cFp i hi)) (fun i hi => rd hF' h0F' hlF' (cFm i hi))
    (fun i hi => rd hH h0H hlastH (cHp i hi)) (fun i hi => rd hH' h0H' hlH' (cHm i hi))
    hsum stp stm htel

section Mate

variable {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {CF IF CH IH : Finset (Fin (m + 1))}

/-- **The upper triangle of the changes of the mate vanishes, from the block identities.**  As
`Ribbon.mate_blocks_upper_stationary` with the reading blocks of the four readings (for every driver
`z^v`, `v < ℓ`) in place of the cuts of the chain: the windows are the private windows of one chain, in
or out of large intervals. -/
theorem mate_blocks_upper_stationary_C
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {s ℓ a M : ℕ} (hs : 1 ≤ s) (hsℓ : s + ℓ ≤ m + 1)
    (cFp : ∀ v, 1 ≤ v → v < ℓ → ∀ i < M,
      ReadingBlocks (projOp m LF jtSeries) ((X : LambdaField⟦X⟧) ^ v) s ℓ (a + i * s))
    (cFm : ∀ v, 1 ≤ v → v < ℓ → ∀ i < M,
      ReadingBlocks (projOp m (antiT LF) jtSeries) ((X : LambdaField⟦X⟧) ^ v) s ℓ (a + i * s))
    (cHp : ∀ v, 1 ≤ v → v < ℓ → ∀ i < M,
      ReadingBlocks (projOp m LH jtSeries) ((X : LambdaField⟦X⟧) ^ v) s ℓ (a + i * s))
    (cHm : ∀ v, 1 ≤ v → v < ℓ → ∀ i < M,
      ReadingBlocks (projOp m (antiT LH) jtSeries) ((X : LambdaField⟦X⟧) ^ v) s ℓ (a + i * s))
    (c0Fp : ∀ i < M, ReadingBlocks0 (projOp m LF jtSeries) s ℓ (a + i * s))
    (c0Fm : ∀ i < M, ReadingBlocks0 (projOp m (antiT LF) jtSeries) s ℓ (a + i * s))
    (c0Hp : ∀ i < M, ReadingBlocks0 (projOp m LH jtSeries) s ℓ (a + i * s))
    (c0Hm : ∀ i < M, ReadingBlocks0 (projOp m (antiT LH) jtSeries) s ℓ (a + i * s))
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
    · exact driverData_boards_zero_C hF hH h0F h0H hlastF hlastH hH0 hχ
        (exists_letter_derivation m) (exists_variation m) hs (by omega) c0Fp c0Fm c0Hp c0Hm stp stm
        (htel _ _)
    · exact driverData_boards_pos_C hF hH h0F h0H hlastF hlastH hH0 hχ
        (exists_letter_derivation m) (exists_variation m) hvpos (by omega) (cFp v hvpos hvℓ)
        (cFm v hvpos hvℓ) (cHp v hvpos hvℓ) (cHm v hvpos hvℓ) stp stm (htel _ _)
  have key := stationary_all (K := LambdaField) M
    (fun i => blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ)
    (fun i => blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ) hopp hdata
  refine ⟨fun i hi x y hxy => key i hi y x (by exact_mod_cast hxy), fun i hi x y hxy => ?_⟩
  have := key i hi y x (by exact_mod_cast hxy)
  rw [hopp i hi]
  simp [this]

end Mate

end SkewRestorationClock.Ribbon
