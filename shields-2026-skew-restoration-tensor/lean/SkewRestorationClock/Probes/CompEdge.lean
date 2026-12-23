/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CompEdge.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.Edge

/-!
# The edge block of the compensated projection

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "test the differentiated projection `eq:motion` on the columns
`M_{1/W} E_{I_i}` ... Thus the rows on `I_{i+1}` use just the indicated blocks and canceling `C` gives
`eq:edge`."

`Operators.edge_block` computes the block of `∂P = [M_{Pf}, P] + P M_f (1 - P)` between two windows
under `Operators.EdgeCuts`, whose field `col` asks that the entries of `P` from rows before the window into
its columns vanish.  Inside a large interval of the source this fails (the entries are the
component's own).  The paper multiplies by the compensation `N = M_{1/W}`: with `K = P N`,
`(∂P) N = M_{Pf} K - K M_{Pf} + K M_f - P M_f K`, and the same cuts hold for the pair
`(rows of P, columns of K)`: the rows of `P` on the windows vanish on later bands, the columns of `K`
vanish on earlier bands (`Grid.PrivateRowsColumnsZero`).

`CompCuts` records those hypotheses and `blk_comp_edge` is the block identity.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries

variable {K : Type*} [Field K] {m : ℕ}

/-- The hypotheses of the compensated edge block for the windows `[a, a + ℓ)` and `[a + s, a + s + ℓ)`:
the rows of `P` on both windows vanish on later bands, the columns of `K = P N` on the first window
vanish on earlier bands. -/
structure CompCuts (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) (s ℓ a : ℕ) : Prop where
  rows0 : ∀ i k, i < ℓ → a + ℓ ≤ k → ext P (a + i) k = 0
  rows1 : ∀ i k, i < ℓ → a + s + ℓ ≤ k → ext P (a + s + i) k = 0
  cols : ∀ k l, a ≤ l → l < a + ℓ → k < a → ext (P * mulMat m n) k l = 0

variable (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) {s ℓ a : ℕ}

/-- The rows of `K = P N` on the second window vanish on later bands. -/
theorem CompCuts.rowsK (c : CompCuts P n s ℓ a) (i k : ℕ) (hi : i < ℓ) (hk : a + s + ℓ ≤ k) :
    ext (P * mulMat m n) (a + s + i) k = 0 := by
  rw [ext_mul]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : a + s + ℓ ≤ l
  · rw [c.rows1 i l hi hl, zero_mul]
  · rw [ext_mulMat]
    have : ¬ (k ≤ l ∧ l < m + 1) := fun h => hl (by omega)
    simp only [this, ↓reduceIte, mul_zero]

/-- **The block of `(∂P) N` between the two windows.**  With `K = P N`, `g = P f` and `f` both
starting at `s`:
`blk (M_g K - K M_g + K M_f - P M_f K) = Z B - B'_K Z + B'_K T - B'_P T B`, where `B`, `B'_K` are the
blocks of `K` on the two windows, `B'_P` that of `P` on the second, `Z`, `T` the blocks of `M_g`, `M_f`. -/
theorem blk_comp_edge (c : CompCuts P n s ℓ a) (g f : K⟦X⟧) (hg : ∀ k, k < s → coeff k g = 0)
    (hf : ∀ k, k < s → coeff k f = 0) (hw : a + s + ℓ ≤ m + 1) :
    blk (mulMat m g * (P * mulMat m n) - (P * mulMat m n) * mulMat m g +
        (P * mulMat m n) * mulMat m f - P * mulMat m f * (P * mulMat m n)) (a + s) a ℓ =
      blk (mulMat m g) (a + s) a ℓ * blk (P * mulMat m n) a a ℓ -
        blk (P * mulMat m n) (a + s) (a + s) ℓ * blk (mulMat m g) (a + s) a ℓ +
        blk (P * mulMat m n) (a + s) (a + s) ℓ * blk (mulMat m f) (a + s) a ℓ -
        blk P (a + s) (a + s) ℓ * blk (mulMat m f) (a + s) a ℓ * blk (P * mulMat m n) a a ℓ := by
  set Km := P * mulMat m n with hKm
  -- `M_g K`
  have h1 : ∀ (g : K⟦X⟧), (∀ k, k < s → coeff k g = 0) →
      blk (mulMat m g * Km) (a + s) a ℓ = blk (mulMat m g) (a + s) a ℓ * blk Km a a ℓ := by
    intro g hg
    refine block_mul _ _ _ _ _ _ (by omega) fun i j k hk => ?_
    rcases hk with hk | hk
    · rw [c.cols k (a + j) (by omega) (by omega) hk, mul_zero]
    · rw [ext_mulMat]
      split_ifs with h
      · rw [hg _ (by omega), zero_mul]
      · rw [zero_mul]
  -- `K M_g`
  have h2 : ∀ (g : K⟦X⟧), (∀ k, k < s → coeff k g = 0) →
      blk (Km * mulMat m g) (a + s) a ℓ = blk Km (a + s) (a + s) ℓ * blk (mulMat m g) (a + s) a ℓ := by
    intro g hg
    refine block_mul _ _ _ _ _ _ hw fun i j k hk => ?_
    rcases hk with hk | hk
    · rw [ext_mulMat (g := g) k (a + j)]
      split_ifs with h
      · rw [hg _ (by omega), mul_zero]
      · rw [mul_zero]
    · rw [c.rowsK P n (i : ℕ) k i.2 hk, zero_mul]
  -- `P M_f K`
  have h3 : blk (P * mulMat m f * Km) (a + s) a ℓ =
      blk P (a + s) (a + s) ℓ * blk (mulMat m f) (a + s) a ℓ * blk Km a a ℓ := by
    have hPM : blk (P * mulMat m f) (a + s) a ℓ =
        blk P (a + s) (a + s) ℓ * blk (mulMat m f) (a + s) a ℓ := by
      refine block_mul _ _ _ _ _ _ hw fun i j k hk => ?_
      rcases hk with hk | hk
      · rw [ext_mulMat (g := f) k (a + j)]
        split_ifs with h
        · rw [hf _ (by omega), mul_zero]
        · rw [mul_zero]
      · rw [c.rows1 i k i.2 hk, zero_mul]
    have hq : blk (P * mulMat m f * Km) (a + s) a ℓ =
        blk (P * mulMat m f) (a + s) a ℓ * blk Km a a ℓ := by
      refine block_mul _ _ _ _ _ _ (by omega) fun i j k hk => ?_
      rcases hk with hk | hk
      · rw [c.cols k (a + j) (by omega) (by omega) hk, mul_zero]
      · have : ext (P * mulMat m f) (a + s + i) k = 0 := by
          rw [ext_mul]
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases hl : a + s + ℓ ≤ l
          · rw [c.rows1 i l i.2 hl, zero_mul]
          · rw [ext_mulMat (g := f) l k]
            split_ifs with h
            · rw [hf _ (by omega), mul_zero]
            · rw [mul_zero]
        rw [this, zero_mul]
    rw [hq, hPM]
  rw [blk_sub, blk_add, blk_sub, h1 g hg, h2 g hg, h2 f hf, h3]

end SkewRestorationClock.Operators
