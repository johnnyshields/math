/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LowCut.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.BorderBlocks
import SkewRestorationClock.Grid.ChildLoc
import SkewRestorationClock.Grid.PrivateBands
import SkewRestorationClock.Operators.TiedMateCuts

/-!
# The balanced cuts behind the field condition

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "All ratio coefficients through `m` belong to `ℚ(h_1, …, h_{S-1})`",
"the trial has the same property".

* `lowCoeffs_of_isCut`: a cut `IsCut L p` of a padded inverse of `M_𝓗` (`0 < p ≤ S`) gives the
  low coefficients of `U = 1 - L H` below `p` (the cut balances the selection,
  `Operators.card_lt_eq_of_isCut`).
* `mate_cut_after`: for the mate board in a read, if `m` lies in no large interval, the next head
  boundary `(m / p + 1) p` is a cut: that head is free (`FreeHeadCuts`) or opens a large interval
  (its start cut); a large interval opening earlier would contain `m`.
* `mate_lowCoeffs`: hence the coefficients of `U_H` through `m` are free of `h_S` when
  `(m / p + 1) p ≤ S`, e.g. `m < t p ≤ S`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries

/-- **A cut gives low coefficients.** -/
theorem lowCoeffs_of_isCut {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) {p : ℕ} (hp0 : 0 < p) (hp : p ≤ m + 1) (hcut : IsCut L p)
    {S : ℕ+} (hpS : p ≤ (S : ℕ)) : LowCoeffs S (p - 1) (unitU m L jtSeries) := by
  refine lowCoeffs_of_cut hL h0 hp0 hp ?_ hpS
  have := card_lt_eq_of_isCut hL hcut
  unfold Bal
  rw [← valSet_filter_lt, ← valSet_filter_lt, card_valSet, card_valSet]
  exact this

/-- **The cut at the first head boundary after `m`.** -/
theorem mate_cut_after {m' : ℕ} {LH : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField}
    {p w M : ℕ} {large : ℕ → ℕ → Prop}
    (hcutH : ∀ a l, large a l → IsCut LH (a * p) ∧ IsCut LH (a * p + (l * p + w + 1)))
    (hfree : FreeHeadCuts LH p w M (fun i => ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l))
    (hp : 0 < p) {m : ℕ} (hi0 : m / p + 1 ≤ M)
    (hnot : ∀ a l, large a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) :
    IsCut LH ((m / p + 1) * p) := by
  by_cases hcov : ∃ a l, large a l ∧ a ≤ m / p + 1 ∧ m / p + 1 ≤ a + l
  · obtain ⟨a, l, hl, h1, h2⟩ := hcov
    by_cases ha : a = m / p + 1
    · rw [← ha]; exact (hcutH a l hl).1
    · exfalso
      refine hnot a l hl ⟨?_, ?_⟩
      · have : a ≤ m / p := by omega
        exact le_trans (Nat.mul_le_mul_right p this) (Nat.div_mul_le_self m p)
      · have h3 : m < (m / p + 1) * p := by
          have := Nat.div_add_mod m p
          have := Nat.mod_lt m hp
          rw [Nat.add_mul, one_mul]
          nlinarith
        have h4 : (m / p + 1) * p ≤ (a + l) * p := Nat.mul_le_mul_right p h2
        omega
  · exact (hfree (m / p + 1) hi0 hcov).1

/-- **The mate's input has low coefficients through `m`.** -/
theorem mate_lowCoeffs {m' : ℕ} {L : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField}
    {C I : Finset (Fin (m' + 1))} (hL : IsPaddedInverse (mulMat m' jtSeries) L C I)
    (h0 : (0 : Fin (m' + 1)) ∉ C) {p w M : ℕ} {large : ℕ → ℕ → Prop}
    (hcutH : ∀ a l, large a l → IsCut L (a * p) ∧ IsCut L (a * p + (l * p + w + 1)))
    (hfree : FreeHeadCuts L p w M (fun i => ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l))
    (hp : 0 < p) {m : ℕ} (hi0 : m / p + 1 ≤ M) (hMp : (m / p + 1) * p ≤ m' + 1)
    (hnot : ∀ a l, large a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) {S : ℕ+}
    (hS : (m / p + 1) * p ≤ (S : ℕ)) : LowCoeffs S m (unitU m' L jtSeries) := by
  have hcut := mate_cut_after hcutH hfree hp hi0 hnot
  have h3 : m < (m / p + 1) * p := by
    have := Nat.div_add_mod m p
    have := Nat.mod_lt m hp
    rw [Nat.add_mul, one_mul]
    nlinarith
  have := lowCoeffs_of_isCut hL h0 (Nat.mul_pos (Nat.succ_pos _) hp) hMp hcut hS
  exact this.mono (Nat.le_sub_one_of_lt h3)

end SkewRestorationClock.Grid
