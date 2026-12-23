/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/CutsToEdge.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.DriverBoards

/-!
# Cuts give the hypotheses of `eq:edge`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:edge`): "`P(z^{dp}u)` starts at or after `dp`.  An output on a
column of the first interval cannot precede it and an input to a row of the second cannot follow
it."

The three cut hypotheses `Operators.EdgeCuts` of `eq:edge` are consequences of the cuts of `P` at
the boundaries `a`, `a + s + ℓ` and `s` (`edgeCuts_of_cutAt`), where `CutAt P i` says that all
entries across the boundary `i` above the diagonal vanish.  Hence `ReadingCuts` for a reading is
implied by cuts of `P` at the boundaries `s`, `a`, `a + ℓ`, `a + s`, `a + s + ℓ`
(`readingCuts_of_cutAt`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {m : ℕ}

/-- The cuts of `eq:edge` from the cuts of `P` at the three boundaries. -/
theorem edgeCuts_of_cutAt (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ a : ℕ)
    (hs : CutAt P s) (ha : CutAt P a) (hb : CutAt P (a + s + ℓ)) : EdgeCuts P u s ℓ a := by
  refine ⟨fun n hn => ?_, fun k l hal hla hka => ?_, fun i k hi1 hi2 hk => ?_⟩
  · by_cases hnm : n < m + 1
    · unfold drive
      rw [coeff_ofVec_of_lt _ hnm]
      simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : (j : ℕ) < s
      · rw [coeff_lt_shift_mul u s hj, mul_zero]
      · rw [hs ⟨n, hnm⟩ j hn (by omega), zero_mul]
    · unfold drive
      rw [coeff_ofVec_of_not_lt _ hnm]
  · unfold Operators.ext
    split_ifs with h
    · exact ha ⟨k, h.1⟩ ⟨l, h.2⟩ hka hal
    · rfl
  · unfold Operators.ext
    split_ifs with h
    · exact hb ⟨i, h.1⟩ ⟨k, h.2⟩ hi2 hk
    · rfl

/-- `ReadingCuts` from the cuts of `P` at the five boundaries. -/
theorem readingCuts_of_cutAt (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ a : ℕ)
    (hs : CutAt P s) (ha : CutAt P a) (haℓ : CutAt P (a + ℓ)) (has : CutAt P (a + s))
    (hasℓ : CutAt P (a + s + ℓ)) : ReadingCuts P u s ℓ a :=
  have h0 : CutAt P 0 := fun _ _ h1 _ => absurd h1 (Nat.not_lt_zero _)
  ⟨edgeCuts_of_cutAt P u s ℓ a hs ha hasℓ,
    edgeCuts_of_cutAt P u 0 ℓ a h0 ha (by simpa using haℓ),
    edgeCuts_of_cutAt P u 0 ℓ (a + s) h0 has (by simpa using hasℓ)⟩

/-- The cuts of a chain of windows `a + i s`, `i ≤ M`, of length `ℓ`: at the displacement `s` and
at both ends of every window. -/
def ChainCuts (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (s ℓ a M : ℕ) : Prop :=
  CutAt P s ∧ (∀ i ≤ M, CutAt P (a + i * s)) ∧ (∀ i ≤ M, CutAt P (a + i * s + ℓ))

theorem ChainCuts.readingCuts {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {s ℓ a M : ℕ}
    (h : ChainCuts P s ℓ a M) (u : K⟦X⟧) : ∀ i < M, ReadingCuts P u s ℓ (a + i * s) := by
  intro i hi
  have e : a + i * s + s = a + (i + 1) * s := by ring
  refine readingCuts_of_cutAt P u s ℓ (a + i * s) h.1 (h.2.1 i hi.le) (h.2.2 i hi.le) ?_ ?_
  · rw [e]; exact h.2.1 (i + 1) hi
  · rw [e]; exact h.2.2 (i + 1) hi

/-- **`DriverData` of the mate for a positive driver, from the cuts of the four readings.** -/
theorem driverData_of_cuts_pos {H : K⟦X⟧}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, IsVariation D m H (X ^ k))
    {v s ℓ a M : ℕ} (hv : 1 ≤ v) (hsv : s + v ≤ m) (hw : a + M * s + ℓ ≤ m + 1)
    (cFp : ChainCuts (projOp m LF H) s ℓ a M) (cFm : ChainCuts (projOp m (antiT LF) H) s ℓ a M)
    (cHp : ChainCuts (projOp m LH H) s ℓ a M) (cHm : ChainCuts (projOp m (antiT LH) H) s ℓ a M)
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
      (fun i => blk (projOp m (antiT LH) H) (a + i * s) (a + i * s) ℓ) v :=
  driverData_boards_pos hF hH h0F h0H hlastF hlastH hH0 hχ hder hvar hv hsv hw
    (cFp.readingCuts _) (cFm.readingCuts _) (cHp.readingCuts _) (cHm.readingCuts _) stp stm htel

/-- **`DriverData` of the mate for the constant driver, from the cuts of the four readings.** -/
theorem driverData_of_cuts_zero {H : K⟦X⟧}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, IsVariation D m H (X ^ k))
    {s ℓ a M : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) (hw : a + M * s + ℓ ≤ m + 1)
    (cFp : ChainCuts (projOp m LF H) s ℓ a M) (cFm : ChainCuts (projOp m (antiT LF) H) s ℓ a M)
    (cHp : ChainCuts (projOp m LH H) s ℓ a M) (cHm : ChainCuts (projOp m (antiT LH) H) s ℓ a M)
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
  exact driverData_boards_zero hF hH h0F h0H hlastF hlastH hH0 hχ hder hvar hs hsm hw
    (fun i hi => by simpa using cFp.readingCuts 1 i hi)
    (fun i hi => by simpa using cFm.readingCuts 1 i hi)
    (fun i hi => by simpa using cHp.readingCuts 1 i hi)
    (fun i hi => by simpa using cHm.readingCuts 1 i hi) stp stm htel

/-- **`htel` from the endpoint trace of one reading.**  If the paired sum is common to the source
and the mate, the source blocks at the two ends agree, and the plus reading of the mate has the
same trace against `T` at the two ends, then so does the minus reading, and the telescoped moving
term vanishes for every pair of constants. -/
theorem htel_of_plus_end {ℓ a s M : ℕ} (T : Matrix (Fin ℓ) (Fin ℓ) K) (cp cm : K)
    {PFp PFm PHp PHm : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hsum : PFp + PFm = PHp + PHm)
    (stp : blk PFp (a + M * s) (a + M * s) ℓ = blk PFp (a + 0 * s) (a + 0 * s) ℓ)
    (stm : blk PFm (a + M * s) (a + M * s) ℓ = blk PFm (a + 0 * s) (a + 0 * s) ℓ)
    (hΔ : Matrix.trace (T * blk PHp (a + M * s) (a + M * s) ℓ) =
      Matrix.trace (T * blk PHp (a + 0 * s) (a + 0 * s) ℓ)) :
    cp * (Matrix.trace (T * blk PHp (a + M * s) (a + M * s) ℓ) -
        Matrix.trace (T * blk PHp (a + 0 * s) (a + 0 * s) ℓ)) +
      cm * (Matrix.trace (T * blk PHm (a + M * s) (a + M * s) ℓ) -
        Matrix.trace (T * blk PHm (a + 0 * s) (a + 0 * s) ℓ)) = 0 := by
  have h : ∀ c : ℕ, blk PHp c c ℓ + blk PHm c c ℓ = blk PFp c c ℓ + blk PFm c c ℓ := by
    intro c
    rw [← blk_add, ← blk_add, hsum]
  have t : ∀ c : ℕ, Matrix.trace (T * blk PHp c c ℓ) + Matrix.trace (T * blk PHm c c ℓ) =
      Matrix.trace (T * blk PFp c c ℓ) + Matrix.trace (T * blk PFm c c ℓ) := by
    intro c
    rw [← Matrix.trace_add, ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.mul_add, h]
  have e1 := t (a + M * s)
  have e0 := t (a + 0 * s)
  rw [stp, stm] at e1
  have hm : Matrix.trace (T * blk PHm (a + M * s) (a + M * s) ℓ) =
      Matrix.trace (T * blk PHm (a + 0 * s) (a + 0 * s) ℓ) := by
    linear_combination e1 - e0 - hΔ
  rw [hΔ, hm]; ring

end SkewRestorationClock.Ribbon
