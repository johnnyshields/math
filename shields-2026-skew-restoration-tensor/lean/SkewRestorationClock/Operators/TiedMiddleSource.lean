/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedMiddleSource.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedMiddle
import SkewRestorationClock.Ribbon.WindowLists

/-!
# Equal window selections give equal projection blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "the middle is stationary from 0 to `M`".

Two windows of a padded inverse `L`, cut on both sides, with the same selected columns and rows are
padded inverses of the same local square, so their blocks `blk L` agree (`padded_sel_unique`-type
uniqueness).  The principal block of the projection `P = M_{1/U} L M_V` is `M_{1/U} blk L M_{V}` with
the multipliers truncated to the window length (`blk_projOpOf`), so it agrees too
(`blk_projOp_eq_of_winSel`).  This is the step from the equality of the head lists on the middle to the
hypothesis `stp`, `stm` of `tied_middle_flags`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix PowerSeries SkewRestorationClock.Ribbon

/-- **Windows with equal selections have equal blocks.** -/
theorem blk_eq_of_winSel {m w a b : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hwa : a + (w + 1) ≤ m + 1) (hwb : b + (w + 1) ≤ m + 1)
    (hca : IsCut L a) (hca' : IsCut L (a + (w + 1))) (hcb : IsCut L b)
    (hcb' : IsCut L (b + (w + 1)))
    (hC : winSel a w hwa C = winSel b w hwb C) (hI : winSel a w hwa I = winSel b w hwb I) :
    blk L a a (w + 1) = blk L b b (w + 1) := by
  have h1 := isPaddedInverse_blk hL hwa hca hca'
  have h2 := isPaddedInverse_blk hL hwb hcb hcb'
  have h2' : IsPaddedInverse (mulMat w jtSeries) (blk L b b (w + 1)) (winSel a w hwa C)
      (winSel a w hwa I) := by
    rw [hC, hI]; exact h2
  exact h1.unique h2'

/-- **Windows with equal selections have equal principal projection blocks.** -/
theorem blk_projOp_eq_of_winSel {m w a b : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hwa : a + (w + 1) ≤ m + 1) (hwb : b + (w + 1) ≤ m + 1)
    (hca : IsCut L a) (hca' : IsCut L (a + (w + 1))) (hcb : IsCut L b)
    (hcb' : IsCut L (b + (w + 1)))
    (hC : winSel a w hwa C = winSel b w hwb C) (hI : winSel a w hwa I = winSel b w hwb I) :
    blk (projOp m L jtSeries) a a (w + 1) = blk (projOp m L jtSeries) b b (w + 1) := by
  unfold projOp
  rw [blk_projOpOf L _ _ hwa hca hca', blk_projOpOf L _ _ hwb hcb hcb',
    blk_eq_of_winSel hL hwa hwb hca hca' hcb hcb' hC hI]


/-- **Stationary selections of the windows `a + i s` reflect to those of the turned board.**  If the
selection `S` has the same window at `d + 1 + j p` for every `j ≤ M` (as at `d + 1`), `m = M p + w`,
`w = 2 d + 2 + w'`, then the reflected selection has the same window at `d + 1 + i p` as at `d + 1`. -/
theorem winSel_rev_stat {m M p w d w' : ℕ} (hm : m = M * p + w) (hw : w = 2 * d + 2 + w')
    (S : Finset (Fin (m + 1)))
    (hS : ∀ j ≤ M, ∀ (hwj : d + 1 + j * p + (w' + 1) ≤ m + 1) (hw0 : d + 1 + (w' + 1) ≤ m + 1),
      winSel (d + 1 + j * p) w' hwj S = winSel (d + 1) w' hw0 S) :
    ∀ i ≤ M, ∀ (hw1 : d + 1 + i * p + (w' + 1) ≤ m + 1) (hw0 : d + 1 + (w' + 1) ≤ m + 1),
      winSel (d + 1 + i * p) w' hw1 (S.map Fin.revPerm.toEmbedding) =
        winSel (d + 1) w' hw0 (S.map Fin.revPerm.toEmbedding) := by
  intro i hi hw1 hw0
  have hip : i * p ≤ M * p := Nat.mul_le_mul_right p hi
  have hmi : (M - i) * p + i * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
  have e1 : m + 1 - (d + 1 + i * p + (w' + 1)) = d + 1 + (M - i) * p := by omega
  have e2 : m + 1 - (d + 1 + (w' + 1)) = d + 1 + M * p := by omega
  have hr1 : (m + 1 - (d + 1 + i * p + (w' + 1))) + (w' + 1) ≤ m + 1 := by omega
  have hr0 : (m + 1 - (d + 1 + (w' + 1))) + (w' + 1) ≤ m + 1 := by omega
  ext x
  rw [mem_winSel_rev hw1 hr1, mem_winSel_rev hw0 hr0]
  rw [winSel_congr_pos e1 hr1 (by omega) S, winSel_congr_pos e2 hr0 (by omega) S,
    hS (M - i) (Nat.sub_le M i) (by omega) hw0, hS M le_rfl (by omega) hw0]

end SkewRestorationClock.Operators
