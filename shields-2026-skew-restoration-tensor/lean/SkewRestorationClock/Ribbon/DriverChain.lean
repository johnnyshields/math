/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/DriverChain.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.EdgeCommon

/-!
# The driver data of a chain of mate edges

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:edge`, `eq:energy`, `lem:stationary`).

For a chain of windows `a, a + s, …, a + M s` of length `ℓ`, the principal blocks of the two
mate readings carry `Ribbon.DriverData` for the driver `z^v` when the summed energy expression
is common to the source and the mate on every edge, the source blocks are stationary, and the
telescoped moving traces vanish.

* `energy_sum_common_zero`: for the constant driver `v = 0` (`T = 1`) the self traces vanish by
  idempotence of the principal blocks (`blk_idem`), so no variation of the input `u = 1` is
  needed.
* `driverData_of_common`: the energy and Toeplitz fields of `DriverData`, from the common
  energy on each edge.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {m : ℕ}

/-- A principal block of a projection with the cuts at `s = 0` is idempotent. -/
theorem blk_idem (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (ℓ a : ℕ)
    (hP : P * P = P) (hc : EdgeCuts P u 0 ℓ a) (hw : a + ℓ ≤ m + 1) :
    blk P a a ℓ * blk P a a ℓ = blk P a a ℓ := by
  have h := block_mul P P a a a ℓ hw (fun i j k hk => by
    rcases hk with hk | hk
    · rw [hc.col k (a + j) (by omega) (by omega) hk, mul_zero]
    · rw [hc.row (a + i) k (by omega) (by omega) (by omega), zero_mul])
  rw [← h, hP]

/-- `T = M_1` is the identity. -/
theorem tmat_one (ℓ : ℕ) : Tmat (1 : K⟦X⟧) ℓ = 1 := by
  have := tmat_X_pow (K := K) 0 ℓ
  rw [pow_zero] at this
  rw [this]
  ext i j
  simp [shiftMat, Matrix.one_apply, Fin.ext_iff]

/-- One reading of a board at an edge for the constant driver `u = 1`. -/
structure EdgeReading0 (D1 : Derivation ℤ K K) (s ℓ a : ℕ)
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : Prop where
  mot1 : matD D1 P = motionExpr P (1 : K⟦X⟧) s
  idem : P * P = P
  cut : EdgeCuts P (1 : K⟦X⟧) s ℓ a
  cut0 : EdgeCuts P (1 : K⟦X⟧) 0 ℓ a
  cut1 : EdgeCuts P (1 : K⟦X⟧) 0 ℓ (a + s)

/-- **The common value of `eq:energy` for the constant driver.** -/
theorem energy_sum_common_zero {D1 : Derivation ℤ K K} {s ℓ a : ℕ}
    (hw : a + s + ℓ ≤ m + 1) {P1 P2 Q1 Q2 : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (h1 : EdgeReading0 D1 s ℓ a P1) (h2 : EdgeReading0 D1 s ℓ a P2)
    (g1 : EdgeReading0 D1 s ℓ a Q1) (g2 : EdgeReading0 D1 s ℓ a Q2)
    (hsum : P1 + P2 = Q1 + Q2) :
    energyExpr (Tmat (1 : K⟦X⟧) ℓ) (blk P1 a a ℓ) (blk P1 (a + s) (a + s) ℓ)
          (Zmat P1 1 s ℓ) +
        energyExpr (Tmat (1 : K⟦X⟧) ℓ) (blk P2 a a ℓ) (blk P2 (a + s) (a + s) ℓ)
          (Zmat P2 1 s ℓ) =
      energyExpr (Tmat (1 : K⟦X⟧) ℓ) (blk Q1 a a ℓ) (blk Q1 (a + s) (a + s) ℓ)
          (Zmat Q1 1 s ℓ) +
        energyExpr (Tmat (1 : K⟦X⟧) ℓ) (blk Q2 a a ℓ) (blk Q2 (a + s) (a + s) ℓ)
          (Zmat Q2 1 s ℓ) := by
  have self0 : ∀ (B : Matrix (Fin ℓ) (Fin ℓ) K), B * B = B →
      Matrix.trace (Tmat (1 : K⟦X⟧) ℓ * (B * Tmat (1 : K⟦X⟧) ℓ * (1 - B))) = 0 := by
    intro B hB
    rw [tmat_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, hB, sub_self,
      Matrix.trace_zero]
  have hex : ∀ (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K), EdgeReading0 D1 s ℓ a P →
      energyExpr (Tmat (1 : K⟦X⟧) ℓ) (blk P a a ℓ) (blk P (a + s) (a + s) ℓ) (Zmat P 1 s ℓ) =
        2 * Matrix.trace (Tmat (1 : K⟦X⟧) ℓ * blk (motionExpr P 1 s) (a + s) a ℓ) := by
    intro P h
    have e1 := edge_block P (1 : K⟦X⟧) h.cut hw
    have hb0 := blk_idem P 1 ℓ a h.idem h.cut0 (by omega)
    have hb1 := blk_idem P 1 ℓ (a + s) h.idem h.cut1 (by omega)
    unfold motionExpr
    rw [e1]
    unfold energyExpr
    rw [self0 _ hb0, self0 _ hb1]
    ring
  rw [hex P1 h1, hex P2 h2, hex Q1 g1, hex Q2 g2]
  have e : blk (motionExpr P1 1 s) (a + s) a ℓ + blk (motionExpr P2 1 s) (a + s) a ℓ =
      blk (motionExpr Q1 1 s) (a + s) a ℓ + blk (motionExpr Q2 1 s) (a + s) a ℓ := by
    rw [← h1.mot1, ← h2.mot1, ← g1.mot1, ← g2.mot1, ← blk_add, ← blk_add, ← matD_add,
      ← matD_add, hsum]
  have := congrArg (fun M => Matrix.trace (Tmat (1 : K⟦X⟧) ℓ * M)) e
  simp only [Matrix.mul_add, Matrix.trace_add] at this
  linear_combination 2 * this

/-- **`DriverData` from the common energy on each edge** (`lem:stationary`, matrix part).
The chain of windows `a + i s` carries the principal blocks of the mate readings `PHp`, `PHm`.
The energy on each edge is common with the source, whose blocks are stationary, and the moving
terms telescope (`htel`). -/
theorem driverData_of_common {v s ℓ a M : ℕ}
    {PFp PFm PHp PHm : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hcom : ∀ i < M,
      energyExpr (shiftMat ℓ v) (blk PHp (a + i * s) (a + i * s) ℓ)
          (blk PHp (a + (i + 1) * s) (a + (i + 1) * s) ℓ) (Zmat PHp ((X : K⟦X⟧) ^ v) s ℓ) +
        energyExpr (shiftMat ℓ v) (blk PHm (a + i * s) (a + i * s) ℓ)
          (blk PHm (a + (i + 1) * s) (a + (i + 1) * s) ℓ) (Zmat PHm ((X : K⟦X⟧) ^ v) s ℓ) =
      energyExpr (shiftMat ℓ v) (blk PFp (a + i * s) (a + i * s) ℓ)
          (blk PFp (a + (i + 1) * s) (a + (i + 1) * s) ℓ) (Zmat PFp ((X : K⟦X⟧) ^ v) s ℓ) +
        energyExpr (shiftMat ℓ v) (blk PFm (a + i * s) (a + i * s) ℓ)
          (blk PFm (a + (i + 1) * s) (a + (i + 1) * s) ℓ) (Zmat PFm ((X : K⟦X⟧) ^ v) s ℓ))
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
  have hT := tmat_X_pow (K := K) v ℓ
  have hZ : ∀ P : Matrix (Fin (m + 1)) (Fin (m + 1)) K,
      shiftMat ℓ v * Zmat P ((X : K⟦X⟧) ^ v) s ℓ = Zmat P ((X : K⟦X⟧) ^ v) s ℓ * shiftMat ℓ v := by
    intro P; rw [← hT]; exact tmat_zmat_comm _ _ _ _
  refine ⟨⟨Zmat PHp ((X : K⟦X⟧) ^ v) s ℓ, Zmat PHm ((X : K⟦X⟧) ^ v) s ℓ,
    coeff s (drive PHp ((X : K⟦X⟧) ^ v) s), coeff s (drive PHm ((X : K⟦X⟧) ^ v) s),
    zmat_lower _ _ _ _, zmat_diag _ _ _ _, zmat_lower _ _ _ _, zmat_diag _ _ _ _, hZ _, hZ _,
    fun i hi => ?_, htel⟩⟩
  have := hcom i hi
  rw [stp i hi.le, stp (i + 1) hi, stm i hi.le, stm (i + 1) hi] at this
  exact energy_zero_of_common (shiftMat ℓ v) _ _ _ _ _ _ _ _ _ _ (hZ _) (hZ _) this

/-- **`DriverData` for a positive driver `z^v`, from the four readings on every edge.** -/
theorem driverData_of_readings_pos {D1 D0 : Derivation ℤ K K} {v s ℓ a M : ℕ}
    {PFp PFm PHp PHm : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hw : a + M * s + ℓ ≤ m + 1)
    (hFp : ∀ i < M, EdgeReading D1 D0 ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) PFp)
    (hFm : ∀ i < M, EdgeReading D1 D0 ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) PFm)
    (hHp : ∀ i < M, EdgeReading D1 D0 ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) PHp)
    (hHm : ∀ i < M, EdgeReading D1 D0 ((X : K⟦X⟧) ^ v) s ℓ (a + i * s) PHm)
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
  have := energy_sum_common (by nlinarith [Nat.mul_le_mul_right s (Nat.succ_le_of_lt hi)] :
    a + i * s + s + ℓ ≤ m + 1) (hHp i hi) (hHm i hi) (hFp i hi) (hFm i hi) hsum.symm
  rw [tmat_X_pow, show a + i * s + s = a + (i + 1) * s by ring] at this
  exact this

/-- **`DriverData` for the constant driver `v = 0`.** -/
theorem driverData_of_readings_zero {D1 : Derivation ℤ K K} {s ℓ a M : ℕ}
    {PFp PFm PHp PHm : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hw : a + M * s + ℓ ≤ m + 1)
    (hFp : ∀ i < M, EdgeReading0 D1 s ℓ (a + i * s) PFp)
    (hFm : ∀ i < M, EdgeReading0 D1 s ℓ (a + i * s) PFm)
    (hHp : ∀ i < M, EdgeReading0 D1 s ℓ (a + i * s) PHp)
    (hHm : ∀ i < M, EdgeReading0 D1 s ℓ (a + i * s) PHm)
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
  have := energy_sum_common_zero (by nlinarith [Nat.mul_le_mul_right s (Nat.succ_le_of_lt hi)] :
    a + i * s + s + ℓ ≤ m + 1) (hHp i hi) (hHm i hi) (hFp i hi) (hFm i hi) hsum.symm
  rw [show a + i * s + s = a + (i + 1) * s by ring, ← pow_zero (X : K⟦X⟧), tmat_X_pow] at this
  simpa only [pow_zero] using this

end SkewRestorationClock.Ribbon
