/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/EdgeCommon.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.PairedEdge

/-!
# The common value of `eq:energy`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:edge`, `eq:energy`), the sentence "twice the trace of
`eq:edge` against `T` minus the two corresponding self traces gives the following common value
on the two boards".

* `tmat_zmat_comm`: the Toeplitz matrices `T = M_u` and `Z` commute on every window length.
* `energyExpr_eq_traces`: under the three cut hypotheses of `eq:edge` at the edge and at the two
  self windows, the energy expression is twice the trace against `T` of the edge block, minus the
  traces of the two self blocks.
* `energy_sum_common`: if two readings of one board and two readings of another have the same
  paired sum `P^+ + P^-`, and each satisfies the motion identity `eq:motion` for the same
  derivations, the summed energy expressions agree.  This is the hypothesis `hcommon` of
  `Ribbon.edgeData_of_common`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {m : ℕ}

/-- The motion expression `[M_{Pf}, P] + P M_f (1 - P)` for `f = z^s u`. -/
noncomputable def motionExpr (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  mulMat m (drive P u s) * P - P * mulMat m (drive P u s) +
    P * mulMat m ((X : K⟦X⟧) ^ s * u) * (1 - P)

/-- `Z` is a lower triangular Toeplitz matrix. -/
theorem zmat_eq_mulMat (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s k : ℕ) :
    Zmat P u s (k + 1) =
      mulMat k (PowerSeries.mk fun n => coeff (n + s) (drive P u s)) := by
  ext i j
  simp only [Zmat, mulMat, Matrix.of_apply, coeff_mk]

theorem tmat_eq_mulMat (u : K⟦X⟧) (k : ℕ) : Tmat u (k + 1) = mulMat k u := rfl

/-- `T` and `Z` commute, so the commutator terms drop out of traces against `T`. -/
theorem tmat_zmat_comm (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ : ℕ) :
    Tmat u ℓ * Zmat P u s ℓ = Zmat P u s ℓ * Tmat u ℓ := by
  cases ℓ with
  | zero => exact Subsingleton.elim _ _
  | succ k => rw [zmat_eq_mulMat, tmat_eq_mulMat]; exact (mulMat_comm _ _).symm

/-- The energy expression of an edge is twice the trace of the edge block against `T`, minus the
traces of the two self blocks (the blocks of the motion expression at `s = 0`). -/
theorem energyExpr_eq_traces (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ a : ℕ)
    (hc : EdgeCuts P u s ℓ a) (hc0 : EdgeCuts P u 0 ℓ a) (hc1 : EdgeCuts P u 0 ℓ (a + s))
    (hw : a + s + ℓ ≤ m + 1) :
    energyExpr (Tmat u ℓ) (blk P a a ℓ) (blk P (a + s) (a + s) ℓ) (Zmat P u s ℓ) =
      2 * Matrix.trace (Tmat u ℓ * blk (motionExpr P u s) (a + s) a ℓ) -
        Matrix.trace (Tmat u ℓ * blk (motionExpr P u 0) a a ℓ) -
        Matrix.trace (Tmat u ℓ * blk (motionExpr P u 0) (a + s) (a + s) ℓ) := by
  have e1 := edge_block P u hc hw
  have e0 := edge_block P u hc0 (by omega)
  have e2 := edge_block P u hc1 (by omega)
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
  unfold motionExpr
  rw [e1]
  simp only [add_zero] at e0 e2 ⊢
  rw [e0, e2, hs 0 _ _ (tmat_zmat_comm P u 0 ℓ), hs 0 _ _ (tmat_zmat_comm P u 0 ℓ)]
  rfl

/-- One reading `P` of a board at an edge: the motion identity `eq:motion` for the derivations
`D1` (input `z^s u`) and `D0` (input `u`), and the cut hypotheses of `eq:edge` at the edge and
at the two self windows. -/
structure EdgeReading (D1 D0 : Derivation ℤ K K) (u : K⟦X⟧) (s ℓ a : ℕ)
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : Prop where
  mot1 : matD D1 P = motionExpr P u s
  mot0 : matD D0 P = motionExpr P u 0
  cut : EdgeCuts P u s ℓ a
  cut0 : EdgeCuts P u 0 ℓ a
  cut1 : EdgeCuts P u 0 ℓ (a + s)

/-- **The common value of `eq:energy`.**  If the paired sum of two readings of one board equals
the paired sum of two readings of another, and all four satisfy the motion identity for the same
derivations, the summed energy expressions of the two boards agree. -/
theorem energy_sum_common {D1 D0 : Derivation ℤ K K} {u : K⟦X⟧} {s ℓ a : ℕ}
    (hw : a + s + ℓ ≤ m + 1) {P1 P2 Q1 Q2 : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (h1 : EdgeReading D1 D0 u s ℓ a P1) (h2 : EdgeReading D1 D0 u s ℓ a P2)
    (g1 : EdgeReading D1 D0 u s ℓ a Q1) (g2 : EdgeReading D1 D0 u s ℓ a Q2)
    (hsum : P1 + P2 = Q1 + Q2) :
    energyExpr (Tmat u ℓ) (blk P1 a a ℓ) (blk P1 (a + s) (a + s) ℓ) (Zmat P1 u s ℓ) +
        energyExpr (Tmat u ℓ) (blk P2 a a ℓ) (blk P2 (a + s) (a + s) ℓ) (Zmat P2 u s ℓ) =
      energyExpr (Tmat u ℓ) (blk Q1 a a ℓ) (blk Q1 (a + s) (a + s) ℓ) (Zmat Q1 u s ℓ) +
        energyExpr (Tmat u ℓ) (blk Q2 a a ℓ) (blk Q2 (a + s) (a + s) ℓ) (Zmat Q2 u s ℓ) := by
  rw [energyExpr_eq_traces P1 u s ℓ a h1.cut h1.cut0 h1.cut1 hw,
    energyExpr_eq_traces P2 u s ℓ a h2.cut h2.cut0 h2.cut1 hw,
    energyExpr_eq_traces Q1 u s ℓ a g1.cut g1.cut0 g1.cut1 hw,
    energyExpr_eq_traces Q2 u s ℓ a g2.cut g2.cut0 g2.cut1 hw]
  have key : ∀ (D : Derivation ℤ K K) (f : ℕ) (c c' : ℕ),
      (∀ R, R ∈ [P1, P2, Q1, Q2] → matD D R = motionExpr R u f) →
      blk (motionExpr P1 u f) c c' ℓ + blk (motionExpr P2 u f) c c' ℓ =
        blk (motionExpr Q1 u f) c c' ℓ + blk (motionExpr Q2 u f) c c' ℓ := by
    intro D f c c' hmot
    rw [← hmot P1 (by simp), ← hmot P2 (by simp), ← hmot Q1 (by simp), ← hmot Q2 (by simp),
      ← blk_add, ← blk_add, ← matD_add, ← matD_add, hsum]
  have hall : ∀ (D : Derivation ℤ K K) (f : ℕ), (matD D P1 = motionExpr P1 u f) →
      (matD D P2 = motionExpr P2 u f) → (matD D Q1 = motionExpr Q1 u f) →
      (matD D Q2 = motionExpr Q2 u f) → ∀ c c' : ℕ,
      blk (motionExpr P1 u f) c c' ℓ + blk (motionExpr P2 u f) c c' ℓ =
        blk (motionExpr Q1 u f) c c' ℓ + blk (motionExpr Q2 u f) c c' ℓ := by
    intro D f a1 a2 b1 b2 c c'
    refine key D f c c' ?_
    intro R hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl <;> assumption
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

section Boards

variable {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- The plus reading `P = projOp m L H` of a proper board satisfies the motion identity for every
variation `D` of positive-order input `f`. -/
theorem motion_of_board (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last m ∉ I) {D : Derivation ℤ K K} {f : K⟦X⟧} (hD : IsVariation D m H f) :
    matD D (projOp m L H) =
      mulMat m (projSeries m L H f) * projOp m L H - projOp m L H * mulMat m (projSeries m L H f) +
        projOp m L H * mulMat m f * (1 - projOp m L H) :=
  partial_proj D hL hlast h0 hD

/-- The minus reading is the plus reading of the turned board. -/
theorem board_antiT (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last m ∉ I) :
    IsPaddedInverse (mulMat m H) (antiT L) (I.map Fin.revPerm.toEmbedding)
        (C.map Fin.revPerm.toEmbedding) ∧ 0 ∉ I.map Fin.revPerm.toEmbedding ∧
        Fin.last m ∉ C.map Fin.revPerm.toEmbedding := by
  refine ⟨?_, ?_, ?_⟩
  · have := hL.antiT
    rwa [antiT_mulMat] at this
  · rw [Finset.mem_map_equiv]
    simpa using hlast
  · rw [Finset.mem_map_equiv]
    simpa using h0

/-- **`EdgeReading` for the plus reading of a proper board**, from variations of the two inputs
`z^s u` and `u` and the cut hypotheses. -/
theorem edgeReading_plus (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last m ∉ I) {D1 D0 : Derivation ℤ K K} {u : K⟦X⟧} {s ℓ a : ℕ}
    (hD1 : IsVariation D1 m H ((X : K⟦X⟧) ^ s * u)) (hD0 : IsVariation D0 m H ((X : K⟦X⟧) ^ 0 * u))
    (c : EdgeCuts (projOp m L H) u s ℓ a) (c0 : EdgeCuts (projOp m L H) u 0 ℓ a)
    (c1 : EdgeCuts (projOp m L H) u 0 ℓ (a + s)) :
    EdgeReading D1 D0 u s ℓ a (projOp m L H) :=
  ⟨motion_of_board hL h0 hlast hD1, motion_of_board hL h0 hlast hD0, c, c0, c1⟩

/-- **`EdgeReading` for the minus reading of a proper board.** -/
theorem edgeReading_minus (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last m ∉ I) {D1 D0 : Derivation ℤ K K} {u : K⟦X⟧} {s ℓ a : ℕ}
    (hD1 : IsVariation D1 m H ((X : K⟦X⟧) ^ s * u)) (hD0 : IsVariation D0 m H ((X : K⟦X⟧) ^ 0 * u))
    (c : EdgeCuts (projOp m (antiT L) H) u s ℓ a) (c0 : EdgeCuts (projOp m (antiT L) H) u 0 ℓ a)
    (c1 : EdgeCuts (projOp m (antiT L) H) u 0 ℓ (a + s)) :
    EdgeReading D1 D0 u s ℓ a (projOp m (antiT L) H) := by
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  exact edgeReading_plus hL' h0' hl' hD1 hD0 c c0 c1

end Boards

section Mate

/-- For the driver `z^v`, `T = M_u` is the shift `S_v`. -/
theorem tmat_X_pow (v ℓ : ℕ) : Tmat ((X : K⟦X⟧) ^ v) ℓ = shiftMat ℓ v := by
  ext i j
  simp only [Tmat, shiftMat, Matrix.of_apply, coeff_X_pow]
  by_cases h : (j : ℕ) ≤ i
  · simp only [h, ↓reduceIte]
    by_cases h2 : (i : ℕ) - j = v
    · simp [h2]; omega
    · have : ¬ (i : ℕ) = j + v := fun e => h2 (by omega)
      simp [h2, this]
  · have : ¬ (i : ℕ) = j + v := fun e => h (by omega)
    simp [h, this]

theorem zmat_lower (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ : ℕ)
    (a b : Fin ℓ) (hab : a < b) : Zmat P u s ℓ a b = 0 := by
  have : ¬ (b : ℕ) ≤ a := not_le.mpr hab
  simp only [Zmat, Matrix.of_apply, this, ite_false]

theorem zmat_diag (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ : ℕ) (b : Fin ℓ) :
    Zmat P u s ℓ b b = coeff s (drive P u s) := by
  simp [Zmat]

/-- **`EdgeData` of a mate edge from the two boards** (`lem:paired`, `eq:edge`, `eq:energy`).
For the driver `z^v` (`v ≥ 1`) and an edge `a → a + s` of windows of length `ℓ`, suppose the
source `F` has stationary principal blocks in both readings and the paired sum is common to `F`
and the mate `H`.  Then the mate edge carries `EdgeData`: opposite changes, triangular Toeplitz
multipliers commuting with `S_v`, and vanishing summed energy. -/
theorem edgeData_of_edgeReadings {D1 D0 : Derivation ℤ K K} {v s ℓ a : ℕ}
    (hw : a + s + ℓ ≤ m + 1) {PFp PFm PHp PHm : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hFp : EdgeReading D1 D0 ((X : K⟦X⟧) ^ v) s ℓ a PFp)
    (hFm : EdgeReading D1 D0 ((X : K⟦X⟧) ^ v) s ℓ a PFm)
    (hHp : EdgeReading D1 D0 ((X : K⟦X⟧) ^ v) s ℓ a PHp)
    (hHm : EdgeReading D1 D0 ((X : K⟦X⟧) ^ v) s ℓ a PHm)
    (hsum : PFp + PFm = PHp + PHm)
    (stp : blk PFp (a + s) (a + s) ℓ = blk PFp a a ℓ)
    (stm : blk PFm (a + s) (a + s) ℓ = blk PFm a a ℓ) :
    EdgeData ℓ v (blk PHp a a ℓ) (blk PHp (a + s) (a + s) ℓ) (blk PHm a a ℓ)
      (blk PHm (a + s) (a + s) ℓ)
      (coeff s (drive PHp ((X : K⟦X⟧) ^ v) s) - coeff s (drive PHm ((X : K⟦X⟧) ^ v) s)) := by
  have hcom := energy_sum_common hw hHp hHm hFp hFm hsum.symm
  have hT := tmat_X_pow (K := K) v ℓ
  rw [hT] at hcom
  rw [stp, stm] at hcom
  refine edgeData_of_common (v := v)
    (coeff s (drive PHp ((X : K⟦X⟧) ^ v) s) - coeff s (drive PHm ((X : K⟦X⟧) ^ v) s))
    (blk PHp a a ℓ) (blk PHp (a + s) (a + s) ℓ) (blk PHm a a ℓ) (blk PHm (a + s) (a + s) ℓ)
    (blk PFp a a ℓ) (blk PFm a a ℓ) (Zmat PFp ((X : K⟦X⟧) ^ v) s ℓ)
    (Zmat PFm ((X : K⟦X⟧) ^ v) s ℓ) (Zmat PHp ((X : K⟦X⟧) ^ v) s ℓ)
    (Zmat PHm ((X : K⟦X⟧) ^ v) s ℓ) (coeff s (drive PHp ((X : K⟦X⟧) ^ v) s))
    (coeff s (drive PHm ((X : K⟦X⟧) ^ v) s)) rfl ?_ (zmat_lower _ _ _ _) (zmat_diag _ _ _ _)
    (zmat_lower _ _ _ _) (zmat_diag _ _ _ _) ?_ ?_ ?_ ?_ hcom
  · have h1 := congrArg (fun M => blk M (a + s) (a + s) ℓ) hsum
    have h2 := congrArg (fun M => blk M a a ℓ) hsum
    simp only [blk_add] at h1 h2
    rw [stp, stm] at h1
    ext i j
    have h3 := congrFun (congrFun h1 i) j
    have h4 := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply] at h3 h4
    simp only [Matrix.sub_apply, Matrix.neg_apply]
    linear_combination h4 - h3
  all_goals rw [← hT]; exact tmat_zmat_comm _ _ _ _

end Mate

end SkewRestorationClock.Ribbon
