/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/LayoutReading.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.CoveredResidual
import SkewRestorationClock.Probes.EdgeFree

/-!
# The reading blocks of a reading, window by window, from the layout

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): the cuts localize, and on a whole large interval the formulas against the
trial give the identity.

For one reading `P` of the mate with the compensation `M_n`, each private window `I_j` is either cut at its
start (`WinCut`: its left head is free, or it is the window after a large interval) or inside a whole
large interval with its `CoveredPack`.  `readingBlocks_of_layout` assembles `ReadingBlocks` for every
window pair: a pair whose first window is cut by `Operators.edge_block_of_cut`, a pair inside an interval
by `CoveredBlock.residual`, a pair whose second window is the window after the interval by the named input
`hbdry`; the self windows by `MotionRowsLocal` from a derivation.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m : ℕ}

/-- The cut at the start `j p + w + 1` of the window `I_j`. -/
def WinCut (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (p w j : ℕ) : Prop :=
  ∀ k l, k < j * p + (w + 1) → j * p + (w + 1) ≤ l → ext P k l = 0

/-- The rows of the window `I_j` vanish from the end of the band. -/
def RowsOK (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (p w j : ℕ) : Prop :=
  ∀ i' k, i' < p - (w + 1) → (j + 1) * p ≤ k → ext P (j * p + (w + 1) + i') k = 0

/-- The compensated columns of the window `I_j` vanish before its start. -/
def ColsOK (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) (p w j : ℕ) : Prop :=
  ∀ k l, j * p + (w + 1) ≤ l → l < j * p + (w + 1) + (p - (w + 1)) → k < j * p + (w + 1) →
    ext (P * mulMat m n) k l = 0

/-- One whole large interval of a reading, with its trial data. -/
def CoveredPack (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) (p a0 l w : ℕ) : Prop :=
  ∃ (T KT : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (S R R2 : K⟦X⟧) (Mt : ℕ),
    CoveredBlock P T S R p a0 l w Mt ∧ CoveredCols P KT n S R2 p a0 l w Mt

theorem colsOK_of_cut (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) {p w j : ℕ}
    (hc : WinCut P p w j) : ColsOK P n p w j := by
  intro k l hl1 hl2 hk
  rw [ext_mul]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : l ≤ q
  · rw [hc k q hk (by omega), zero_mul]
  · rw [ext_mulMat, if_neg (fun h => hq h.1), mul_zero]

theorem colsOK_of_pack {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {n : K⟦X⟧} {p a0 l w j : ℕ}
    (hP : CoveredPack P n p a0 l w) (hai : a0 ≤ j) (hjl : j < a0 + l) : ColsOK P n p w j := by
  obtain ⟨T, KT, S, R, R2, Mt, hC, hK⟩ := hP
  intro k l' hl1 hl2 hk
  exact hK.cols hai hjl hl1 hl2 hk

/-- **The self window** from the rows, the compensated columns and a derivation. -/
theorem edge_self_of_win (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n u : K⟦X⟧)
    (D : Derivation ℤ K K) (hmot : matD D P = motionExpr P u 0) {p w j : ℕ}
    (hrows : RowsOK P p w j) (hcols : ColsOK P n p w j) (hn : constantCoeff n ≠ 0)
    (hw : j * p + (w + 1) + (p - (w + 1)) ≤ m + 1) :
    EdgeBlockEq P u 0 (p - (w + 1)) (j * p + (w + 1)) := by
  have cc : CompCuts P n 0 (p - (w + 1)) (j * p + (w + 1)) :=
    ⟨fun i' k hi' hk => hrows i' k hi' (by
      have : (j + 1) * p = j * p + p := by ring
      omega),
      fun i' k hi' hk => hrows i' k hi' (by
        have : (j + 1) * p = j * p + p := by ring
        omega),
      hcols⟩
  exact edge_block_of_comp P n u cc hn (fun k hk => absurd hk (Nat.not_lt_zero _)) (by omega)
    (motionRowsLocal_self_of_derivation P u D hmot cc.rows0)

/-- **The edge `I_i → I_{i+1}` from the layout.** -/
theorem edge_of_layout (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) {v p w Mw i0 : ℕ}
    (large : ℕ → ℕ → Prop) (hp : 0 < p) (hw : w + 1 ≤ p) (hi : i0 + 2 ≤ Mw) (hM : Mw * p ≤ m)
    (hrows : ∀ j, j + 1 ≤ Mw → RowsOK P p w j)
    (hrowsp : ∀ d q, d < p → p ≤ q → ext P d q = 0) (hn : constantCoeff n ≠ 0)
    (hcut : (∀ a l, large a l → ¬ (a ≤ i0 ∧ i0 < a + l)) → WinCut P p w i0)
    (hpack : ∀ a l, large a l → CoveredPack P n p a l w)
    (hbdry : ∀ a l, large a l → a ≤ i0 → i0 + 1 = a + l →
      EdgeBlockEq P ((X : K⟦X⟧) ^ v) p (p - (w + 1)) (i0 * p + (w + 1)))
    (hv : v < p - (w + 1)) :
    EdgeBlockEq P ((X : K⟦X⟧) ^ v) p (p - (w + 1)) (i0 * p + (w + 1)) := by
  have e1 : (i0 + 1) * p = i0 * p + p := by ring
  have e2 : (i0 + 2) * p = i0 * p + p + p := by ring
  have e3 : (i0 + 1 + 1) * p = i0 * p + p + p := by ring
  have hM2 : (i0 + 2) * p ≤ Mw * p := Nat.mul_le_mul_right p hi
  have r0 : ∀ i k, i < p - (w + 1) → i0 * p + (w + 1) + (p - (w + 1)) ≤ k →
      ext P (i0 * p + (w + 1) + i) k = 0 := fun i k hi' hk => hrows i0 (by omega) i k hi' (by omega)
  have r1 : ∀ i k, i < p - (w + 1) → i0 * p + (w + 1) + p + (p - (w + 1)) ≤ k →
      ext P (i0 * p + (w + 1) + p + i) k = 0 := by
    intro i k hi' hk
    have := hrows (i0 + 1) (by omega) i k hi' (by omega)
    rwa [show (i0 + 1) * p + (w + 1) + i = i0 * p + (w + 1) + p + i by ring] at this
  have hst := drive_start_of_rows P ((X : K⟦X⟧) ^ v) (s := p) hrowsp
  by_cases hin : ∃ a l, large a l ∧ a ≤ i0 ∧ i0 < a + l
  · obtain ⟨a, l, hl, h1, h2⟩ := hin
    by_cases hint : i0 + 2 ≤ a + l
    · obtain ⟨T, KT, S, R, R2, Mt, hC, hK⟩ := hpack a l hl
      have cc : CompCuts P n p (p - (w + 1)) (i0 * p + (w + 1)) :=
        ⟨r0, r1, fun k j hj1 hj2 hk => hK.cols h1 h2 hj1 hj2 hk⟩
      exact edge_block_of_comp P n _ cc hn hst (by omega)
        (motionRowsLocal_of_rows P _ r0 r1 (by omega) hst (hC.residual h1 hint hv))
    · exact hbdry a l hl h1 (by omega)
  · push_neg at hin
    have hc := hcut (fun a l hl h => by have := hin a l hl h.1; omega)
    exact edge_block_of_cut P n _ r0 r1 hc hn hst (by omega)

theorem colsOK_of_layout {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {n : K⟦X⟧} {p w j : ℕ}
    (large : ℕ → ℕ → Prop)
    (hcut : (∀ a l, large a l → ¬ (a ≤ j ∧ j < a + l)) → WinCut P p w j)
    (hpack : ∀ a l, large a l → CoveredPack P n p a l w) : ColsOK P n p w j := by
  by_cases hin : ∃ a l, large a l ∧ a ≤ j ∧ j < a + l
  · obtain ⟨a, l, hl, h1, h2⟩ := hin
    exact colsOK_of_pack (hpack a l hl) h1 h2
  · push_neg at hin
    exact colsOK_of_cut P n (hcut (fun a l hl h => by have := hin a l hl h.1; omega))

/-- **The reading blocks of a reading for the driver `z^v`, `1 ≤ v < p - w - 1`, from the layout.** -/
theorem readingBlocks_of_layout (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧)
    {v p w Mw i0 : ℕ} (large : ℕ → ℕ → Prop) (hp : 0 < p) (hw : w + 1 ≤ p) (hi : i0 + 2 ≤ Mw)
    (hM : Mw * p ≤ m) (hrows : ∀ j, j + 1 ≤ Mw → RowsOK P p w j)
    (hrowsp : ∀ d q, d < p → p ≤ q → ext P d q = 0) (hn : constantCoeff n ≠ 0)
    (hcut : ∀ j, j + 1 ≤ Mw → (∀ a l, large a l → ¬ (a ≤ j ∧ j < a + l)) → WinCut P p w j)
    (hpack : ∀ a l, large a l → CoveredPack P n p a l w)
    (hbdry : ∀ a l, large a l → a ≤ i0 → i0 + 1 = a + l →
      EdgeBlockEq P ((X : K⟦X⟧) ^ v) p (p - (w + 1)) (i0 * p + (w + 1)))
    (hmot : ∃ D : Derivation ℤ K K, matD D P = motionExpr P ((X : K⟦X⟧) ^ v) 0)
    (hv1 : 1 ≤ v) (hv : v < p - (w + 1)) :
    ReadingBlocks P ((X : K⟦X⟧) ^ v) p (p - (w + 1)) (i0 * p + (w + 1)) := by
  have e1 : (i0 + 1) * p = i0 * p + p := by ring
  have e2 : (i0 + 2) * p = i0 * p + p + p := by ring
  have hM2 : (i0 + 2) * p ≤ Mw * p := Nat.mul_le_mul_right p hi
  obtain ⟨D, hD⟩ := hmot
  have self : ∀ j, j + 1 ≤ Mw →
      EdgeBlockEq P ((X : K⟦X⟧) ^ v) 0 (p - (w + 1)) (j * p + (w + 1)) := by
    intro j hj
    have hjM : (j + 1) * p ≤ Mw * p := Nat.mul_le_mul_right p hj
    have e : (j + 1) * p = j * p + p := by ring
    exact edge_self_of_win P n _ D hD (hrows j hj)
      (colsOK_of_layout large (hcut j hj) hpack) hn (by omega)
  refine ⟨edge_of_layout P n large hp hw hi hM hrows hrowsp hn (hcut i0 (by omega)) hpack hbdry hv,
    self i0 (by omega), ?_⟩
  rw [show i0 * p + (w + 1) + p = (i0 + 1) * p + (w + 1) by ring]
  exact self (i0 + 1) (by omega)

/-- **The reading blocks of a reading for the constant driver, with the idempotence of the two
principal blocks, from the layout.** -/
theorem readingBlocks0_of_layout (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧)
    {p w Mw i0 : ℕ} (large : ℕ → ℕ → Prop) (hp : 0 < p) (hw : w + 1 ≤ p) (hw2 : w + 2 ≤ p)
    (hi : i0 + 2 ≤ Mw) (hM : Mw * p ≤ m) (hPP : P * P = P) (hrows : ∀ j, j + 1 ≤ Mw → RowsOK P p w j)
    (hrowsp : ∀ d q, d < p → p ≤ q → ext P d q = 0) (hn : constantCoeff n ≠ 0)
    (hcut : ∀ j, j + 1 ≤ Mw → (∀ a l, large a l → ¬ (a ≤ j ∧ j < a + l)) → WinCut P p w j)
    (hpack : ∀ a l, large a l → CoveredPack P n p a l w)
    (hbdry : ∀ a l, large a l → a ≤ i0 → i0 + 1 = a + l →
      EdgeBlockEq P ((X : K⟦X⟧) ^ 0) p (p - (w + 1)) (i0 * p + (w + 1))) :
    ReadingBlocks0 P p (p - (w + 1)) (i0 * p + (w + 1)) := by
  have e1 : (i0 + 1) * p = i0 * p + p := by ring
  have e2 : (i0 + 2) * p = i0 * p + p + p := by ring
  have hM2 : (i0 + 2) * p ≤ Mw * p := Nat.mul_le_mul_right p hi
  have idem : ∀ j, j + 1 ≤ Mw →
      blk P (j * p + (w + 1)) (j * p + (w + 1)) (p - (w + 1)) *
        blk P (j * p + (w + 1)) (j * p + (w + 1)) (p - (w + 1)) =
        blk P (j * p + (w + 1)) (j * p + (w + 1)) (p - (w + 1)) := by
    intro j hj
    have hjM : (j + 1) * p ≤ Mw * p := Nat.mul_le_mul_right p hj
    have e : (j + 1) * p = j * p + p := by ring
    exact blk_idem_comp P n hn hPP _ _ (by omega)
      (fun i' k hi' hk => hrows j hj i' k hi' (by omega))
      (fun k l' hl1 hl2 hk => colsOK_of_layout large (hcut j hj) hpack k l' hl1 hl2 hk)
  refine ⟨?_, idem i0 (by omega), ?_⟩
  · have := edge_of_layout P n (v := 0) large hp hw hi hM hrows hrowsp hn (hcut i0 (by omega))
      hpack hbdry (by omega)
    simpa using this
  · rw [show i0 * p + (w + 1) + p = (i0 + 1) * p + (w + 1) by ring]
    exact idem (i0 + 1) (by omega)

end SkewRestorationClock.Operators
