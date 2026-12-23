/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.HeadsNeighborsBoth
import SkewRestorationClock.Ribbon.EdgeCommon

/-!
# The paired edge contribution is common to the two boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "Before specialization the observed contributions in each read are
`B_k M_{e_w}(1 - B_1) + M_{B_s e_w} B_1 - B_k M_{B_s e_w}`", observed meaning common to the mate and
the source, from `lem:paired` and `eq:edge`.

`zmat_eq_ms`: for the driver `z^{sp} e_w` the multiplier `Z` of `eq:edge` is the Toeplitz matrix of
the last column of the head at `s p` (`ms_apply`).  `edgeSum1_eq_blk`: the contribution of one
reading is the block of the motion expression `[M_{Pf}, P] + P M_f (1 - P)` between the heads `1`
and `s + 1`.  `edgePair_common`: if the paired sums of two boards agree, all four readings satisfy
the motion identity for the same derivation, and the cuts of `eq:edge` hold, then `edgePair` of the
two head splits agree.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m w : ℕ}

/-- The multiplier of `eq:edge` for the driver `z^s e_w` is the Toeplitz matrix of the last column
of the head at `s`. -/
theorem zmat_eq_ms (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (s : ℕ) (hw : s + (w + 1) ≤ m + 1) :
    Zmat P ((X : K⟦X⟧) ^ w) s (w + 1) = mulMat w (act (blk P s s (w + 1)) ((X : K⟦X⟧) ^ w)) := by
  ext i j
  rw [ms_apply]
  simp only [Zmat, Matrix.of_apply]
  by_cases h : (j : ℕ) ≤ i
  · rw [if_pos h, dif_pos h]
    simp only [drive]
    have hi := i.2
    have hj := j.2
    rw [coeff_ofVec_of_lt _ (by omega)]
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply, blk, Matrix.of_apply]
    rw [← pow_add, Finset.sum_eq_single (⟨s + w, by omega⟩ : Fin (m + 1))]
    · simp only [coeff_X_pow, if_true, mul_one]
      have e1 : s + ((i : ℕ) - j) = (i : ℕ) - j + s := by omega
      rw [e1, Fin.val_last, ← ext_fin P ⟨(i : ℕ) - j + s, by omega⟩ ⟨s + w, by omega⟩]
    · intro b _ hb
      have : (b : ℕ) ≠ s + w := fun e => hb (Fin.ext e)
      simp [coeff_X_pow, this]
    · simp
  · simp [h]

/-- The contribution of one reading is the block of the motion expression between the two heads. -/
theorem edgeSum1_eq_blk (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {a s : ℕ}
    (hc : EdgeCuts P ((X : K⟦X⟧) ^ w) s (w + 1) a) (hw : a + s + (w + 1) ≤ m + 1) :
    edgeSum1 (blk P a a (w + 1)) (blk P (a + s) (a + s) (w + 1)) (blk P s s (w + 1)) =
      blk (motionExpr P ((X : K⟦X⟧) ^ w) s) (a + s) a (w + 1) := by
  unfold edgeSum1 edgeBlock
  rw [← zmat_eq_ms P s (by omega), motionExpr, edge_block P _ hc hw]
  rfl

/-- **The paired edge contribution is common to the two boards.** -/
theorem edgePair_common {W : K⟦X⟧} {M' : ℕ} (S S0 : HeadSplit w W M') {p s : ℕ}
    (P1 P2 Q1 Q2 : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hP1 : ∀ i, S.Bp i = blk P1 (i * p) (i * p) (w + 1))
    (hP2 : ∀ i, S.Bm i = blk P2 (i * p) (i * p) (w + 1))
    (hQ1 : ∀ i, S0.Bp i = blk Q1 (i * p) (i * p) (w + 1))
    (hQ2 : ∀ i, S0.Bm i = blk Q2 (i * p) (i * p) (w + 1))
    (D1 : Derivation ℤ K K)
    (m1 : matD D1 P1 = motionExpr P1 ((X : K⟦X⟧) ^ w) (s * p))
    (m2 : matD D1 P2 = motionExpr P2 ((X : K⟦X⟧) ^ w) (s * p))
    (n1 : matD D1 Q1 = motionExpr Q1 ((X : K⟦X⟧) ^ w) (s * p))
    (n2 : matD D1 Q2 = motionExpr Q2 ((X : K⟦X⟧) ^ w) (s * p))
    (c1 : EdgeCuts P1 ((X : K⟦X⟧) ^ w) (s * p) (w + 1) p)
    (c2 : EdgeCuts P2 ((X : K⟦X⟧) ^ w) (s * p) (w + 1) p)
    (d1 : EdgeCuts Q1 ((X : K⟦X⟧) ^ w) (s * p) (w + 1) p)
    (d2 : EdgeCuts Q2 ((X : K⟦X⟧) ^ w) (s * p) (w + 1) p)
    (hsum : P1 + P2 = Q1 + Q2) (hwin : p + s * p + (w + 1) ≤ m + 1) :
    S.edgePair (s + 1) s = S0.edgePair (s + 1) s := by
  have e : (s + 1) * p = p + s * p := by ring
  have h1 : (1 : ℕ) * p = p := one_mul p
  unfold HeadSplit.edgePair
  rw [hP1, hP1, hP1, hP2, hP2, hP2, hQ1, hQ1, hQ1, hQ2, hQ2, hQ2, e, h1,
    edgeSum1_eq_blk P1 c1 hwin, edgeSum1_eq_blk P2 c2 hwin, edgeSum1_eq_blk Q1 d1 hwin,
    edgeSum1_eq_blk Q2 d2 hwin, ← m1, ← m2, ← n1, ← n2, ← blk_add, ← blk_add, ← matD_add,
    ← matD_add, hsum]

end SkewRestorationClock.Operators
