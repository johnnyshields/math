/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/EdgeFree.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.StripSelf2

/-!
# `eq:edge` on a window whose left head is cut: no strip periodicity

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "The outside cuts localize ...", "Canceling `C` now gives `eq:edge`."

If `P` has a cut at the start `a` of the private window `I_i` (no entry from a row before `a` to a column
from `a`; the end of the free head `J_i`), the rows `t < a` contribute nothing to the residual of the
motion rows (`motionResidual_of_cut`), and the columns of `K = P N` before `a` vanish.  Then `eq:edge`
holds with the private rows of `P` on the two windows, the start of `P f` and a unit, and without any
periodicity of the rows (`edge_block_of_cut`, `readingBlocks_of_cuts`).  The windows in a covered run need
the rows inside the interval and are not covered here.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m : ℕ}

theorem motionResidual_of_cut (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g f : K⟦X⟧)
    {s ℓ a : ℕ} (hc : ∀ k l, k < a → a ≤ l → ext P k l = 0) : MotionResidual P g f s ℓ a := by
  intro i k hi hk
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [hc t k (by simpa using ht) (by omega), mul_zero]

theorem compCuts_of_cut (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) {s ℓ a : ℕ}
    (rows0 : ∀ i k, i < ℓ → a + ℓ ≤ k → ext P (a + i) k = 0)
    (rows1 : ∀ i k, i < ℓ → a + s + ℓ ≤ k → ext P (a + s + i) k = 0)
    (hc : ∀ k l, k < a → a ≤ l → ext P k l = 0) : CompCuts P n s ℓ a := by
  refine ⟨rows0, rows1, ?_⟩
  intro k l hal hlt hk
  rw [ext_mul]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : l ≤ q
  · rw [hc k q hk (by omega), zero_mul]
  · rw [ext_mulMat, if_neg (fun h => hq h.1), mul_zero]

/-- **`eq:edge` from the cut at the start of the first window.** -/
theorem edge_block_of_cut (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n u : K⟦X⟧) {s ℓ a : ℕ}
    (rows0 : ∀ i k, i < ℓ → a + ℓ ≤ k → ext P (a + i) k = 0)
    (rows1 : ∀ i k, i < ℓ → a + s + ℓ ≤ k → ext P (a + s + i) k = 0)
    (hc : ∀ k l, k < a → a ≤ l → ext P k l = 0) (hn : constantCoeff n ≠ 0)
    (hstart : ∀ k, k < s → coeff k (drive P u s) = 0) (hw : a + s + ℓ ≤ m + 1) :
    EdgeBlockEq P u s ℓ a :=
  edge_block_of_comp P n u (compCuts_of_cut P n rows0 rows1 hc) hn hstart hw
    (motionRowsLocal_of_rows P u rows0 rows1 (by omega) hstart
      (motionResidual_of_cut P _ _ hc))

/-- The start of `P f` at `s` from the rows above `s`. -/
theorem drive_start_of_rows (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) {s : ℕ}
    (hrows : ∀ d q, d < s → s ≤ q → ext P d q = 0) : ∀ k, k < s → coeff k (drive P u s) = 0 := by
  intro k hk
  by_cases hkm : k < m + 1
  · rw [coeff_drive_eq P u s k hkm]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : q < s
    · rw [coeff_X_pow_mul']; simp [show ¬ s ≤ q by omega]
    · rw [hrows k q hk (by omega), zero_mul]
  · unfold drive
    rw [coeff_ofVec_of_not_lt _ hkm]

/-- **The reading blocks of a board for the driver `z^v`, `v ≥ 1`, on the windows `I_i`, `I_{i+1}`
whose left heads are cut** (cuts at `a` and at `a + p`), from the private rows of the two windows and the
rows above `p`.  No periodicity. -/
theorem readingBlocks_of_cuts (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) {v p w M i : ℕ}
    (hp : 0 < p) (hw : w + 1 ≤ p) (hi : i + 2 ≤ M) (hm : M * p ≤ m)
    (rows0 : ∀ i' k, i' < p - (w + 1) → (i + 1) * p ≤ k → ext P (i * p + (w + 1) + i') k = 0)
    (rows1 : ∀ i' k, i' < p - (w + 1) → (i + 2) * p ≤ k →
      ext P ((i + 1) * p + (w + 1) + i') k = 0)
    (hc : ∀ k l, k < i * p + (w + 1) → i * p + (w + 1) ≤ l → ext P k l = 0)
    (hc' : ∀ k l, k < (i + 1) * p + (w + 1) → (i + 1) * p + (w + 1) ≤ l → ext P k l = 0)
    (hrowsp : ∀ d q, d < p → p ≤ q → ext P d q = 0) (hn : constantCoeff n ≠ 0) (hv : 1 ≤ v) :
    ReadingBlocks P ((X : K⟦X⟧) ^ v) p (p - (w + 1)) (i * p + (w + 1)) := by
  have e1 : (i + 1) * p = i * p + p := by ring
  have e2 : (i + 2) * p = i * p + p + p := by ring
  have e3 : (i + 1) * p + (w + 1) = i * p + (w + 1) + p := by ring
  have hM2 : (i + 2) * p ≤ M * p := Nat.mul_le_mul_right p hi
  refine ⟨edge_block_of_cut P n _ ?_ ?_ hc hn (drive_start_of_rows P _ hrowsp) (by omega),
    edge_block_of_cut P n _ (s := 0) ?_ ?_ hc hn (fun k hk => absurd hk (Nat.not_lt_zero _))
      (by omega), ?_⟩
  · intro i' k hi' hk
    exact rows0 i' k hi' (by omega)
  · intro i' k hi' hk
    have := rows1 i' k hi' (by omega)
    rwa [show (i + 1) * p + (w + 1) + i' = i * p + (w + 1) + p + i' by ring] at this
  · intro i' k hi' hk
    exact rows0 i' k hi' (by omega)
  · intro i' k hi' hk
    rw [add_zero] at hk ⊢
    exact rows0 i' k hi' (by omega)
  · have e : i * p + (w + 1) + p = (i + 1) * p + (w + 1) := by ring
    rw [e]
    refine edge_block_of_cut P n _ (s := 0) ?_ ?_ hc' hn (fun k hk => absurd hk (Nat.not_lt_zero _))
      (by omega)
    · intro i' k hi' hk
      exact rows1 i' k hi' (by omega)
    · intro i' k hi' hk
      rw [add_zero] at hk ⊢
      exact rows1 i' k hi' (by omega)

/-- **The reading blocks for the constant driver on windows whose left heads are cut**, with the
idempotence of the two principal blocks. -/
theorem readingBlocks0_of_cuts (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) {p w M i : ℕ}
    (hp : 0 < p) (hw : w + 1 ≤ p) (hi : i + 2 ≤ M) (hm : M * p ≤ m) (hPP : P * P = P)
    (rows0 : ∀ i' k, i' < p - (w + 1) → (i + 1) * p ≤ k → ext P (i * p + (w + 1) + i') k = 0)
    (rows1 : ∀ i' k, i' < p - (w + 1) → (i + 2) * p ≤ k →
      ext P ((i + 1) * p + (w + 1) + i') k = 0)
    (hc : ∀ k l, k < i * p + (w + 1) → i * p + (w + 1) ≤ l → ext P k l = 0)
    (hc' : ∀ k l, k < (i + 1) * p + (w + 1) → (i + 1) * p + (w + 1) ≤ l → ext P k l = 0)
    (hrowsp : ∀ d q, d < p → p ≤ q → ext P d q = 0) (hn : constantCoeff n ≠ 0) :
    ReadingBlocks0 P p (p - (w + 1)) (i * p + (w + 1)) := by
  have e1 : (i + 1) * p = i * p + p := by ring
  have e2 : (i + 2) * p = i * p + p + p := by ring
  have hM2 : (i + 2) * p ≤ M * p := Nat.mul_le_mul_right p hi
  have r0 : ∀ i' k, i' < p - (w + 1) → i * p + (w + 1) + (p - (w + 1)) ≤ k →
      ext P (i * p + (w + 1) + i') k = 0 := fun i' k hi' hk => rows0 i' k hi' (by omega)
  have r1 : ∀ i' k, i' < p - (w + 1) → i * p + (w + 1) + p + (p - (w + 1)) ≤ k →
      ext P (i * p + (w + 1) + p + i') k = 0 := by
    intro i' k hi' hk
    have := rows1 i' k hi' (by omega)
    rwa [show (i + 1) * p + (w + 1) + i' = i * p + (w + 1) + p + i' by ring] at this
  have c0 := compCuts_of_cut P n (s := 0) (ℓ := p - (w + 1)) (a := i * p + (w + 1))
    (fun i' k hi' hk => r0 i' k hi' hk) (fun i' k hi' hk => by
      rw [add_zero] at hk ⊢; exact r0 i' k hi' hk) hc
  have e3 : (i + 1) * p + (w + 1) = i * p + (w + 1) + p := by ring
  have c1 := compCuts_of_cut P n (s := 0) (ℓ := p - (w + 1)) (a := (i + 1) * p + (w + 1))
    (fun i' k hi' hk => by rw [e3] at hk ⊢; exact r1 i' k hi' hk)
    (fun i' k hi' hk => by rw [add_zero] at hk ⊢; rw [e3] at hk ⊢; exact r1 i' k hi' hk) hc'
  refine ⟨edge_block_of_cut P n 1 r0 (fun i' k hi' hk => r1 i' k hi' hk) hc hn
    (drive_start_of_rows P _ hrowsp) (by omega),
    blk_idem_comp P n hn hPP _ _ (by omega) c0.rows0 c0.cols, ?_⟩
  have e : i * p + (w + 1) + p = (i + 1) * p + (w + 1) := by ring
  rw [e]
  exact blk_idem_comp P n hn hPP _ _ (by omega) c1.rows0 c1.cols

end SkewRestorationClock.Operators
