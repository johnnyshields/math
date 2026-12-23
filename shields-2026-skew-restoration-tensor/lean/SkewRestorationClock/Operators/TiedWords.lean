/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedWords.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.TiedHeights
import SkewRestorationClock.Ribbon.CapTable

/-!
# The heights of the internal heads of a ribbon chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "The source neutral head has separate components `[0, d]`, `[w - d, w]`
... Thus the two cuts separating the middle `[d + 1, w - d - 1]` hold through both ends and
transfer."

Two internal heads with the same lists have the same height at every phase of the block, since the
heights at the cuts before the blocks agree (`height_block_congr`).  So if all internal heads are one
neutral choice (`hneutral`) and the head `1` has the cuts after its leading component and before its
terminal component, every internal head has them (`tied_heights_internal`): the heights
`H(t p + d) = 1` and `H(N - (t p + d + 1)) = 1` of `tied_leading_cuts` at an internal head `t`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewRestorationClock.Words SkewRestorationClock.Ribbon Finset

/-- **Two blocks with the same head lists have the same height at every phase**, when the heights
before the blocks agree and the bits are binary. -/
theorem height_block_congr (X Y : ℕ → ℤ) (p w j j' : ℕ) (hj : 1 ≤ j * p) (hj' : 1 ≤ j' * p)
    (hbin : ∀ i, i ≤ w → (X (j * p + i) = 0 ∨ X (j * p + i) = 1) ∧
      (Y (j * p + i) = 0 ∨ Y (j * p + i) = 1) ∧ (X (j' * p + i) = 0 ∨ X (j' * p + i) = 1) ∧
      (Y (j' * p + i) = 0 ∨ Y (j' * p + i) = 1))
    (hpre : wordHeight X Y (j * p - 1) = wordHeight X Y (j' * p - 1))
    (hh : headLists X Y p w j = headLists X Y p w j') {r : ℕ} (hr : r ≤ w) :
    wordHeight X Y (j * p + r) = wordHeight X Y (j' * p + r) := by
  rw [wordHeight_block X Y (j * p) r hj, wordHeight_block X Y (j' * p) r hj', hpre]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiw : i ≤ w := by have := Finset.mem_range.mp hi; omega
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hbin i hiw
  obtain ⟨hR, hC⟩ := Prod.mk.inj hh
  have hX : X (j * p + i) = X (j' * p + i) := by
    have h1 := Finset.ext_iff.mp hR i
    simp only [Finset.mem_filter, Finset.mem_range] at h1
    have h2 : X (j * p + i) = 1 ↔ X (j' * p + i) = 1 :=
      ⟨fun h => (h1.mp ⟨by omega, h⟩).2, fun h => (h1.mpr ⟨by omega, h⟩).2⟩
    rcases hb1 with h | h <;> rcases hb3 with h' | h' <;> simp_all
  have hY : Y (j * p + i) = Y (j' * p + i) := by
    have h1 := Finset.ext_iff.mp hC i
    simp only [Finset.mem_filter, Finset.mem_range] at h1
    have h2 : Y (j * p + i) = 1 ↔ Y (j' * p + i) = 1 :=
      ⟨fun h => (h1.mp ⟨by omega, h⟩).2, fun h => (h1.mpr ⟨by omega, h⟩).2⟩
    rcases hb2 with h | h <;> rcases hb4 with h' | h' <;> simp_all
  rw [hX, hY]

/-- **The heights `H(t p + d) = H(N - (t p + d + 1)) = 1` at an internal head `t`.**  If all internal
heads of the words have the same lists (`hneutral`), the heights before the blocks `j p` are `1`
(`hcut`), and the head `1` has the height `1` after its leading component and before its terminal
component, then every internal head `t` has the height `1` at `t p + d` and at
`N - (t p + d + 1) = (M - t) p + (w - d - 1)`, `N = M p + w`. -/
theorem tied_heights_internal (X Y : ℕ → ℤ) {M p w d t : ℕ} (hp : 1 ≤ p) (hdw : d + 1 ≤ w)
    (ht1 : 1 ≤ t) (htM : t < M)
    (hbin : ∀ k, k ≤ M * p + w → (X k = 0 ∨ X k = 1) ∧ (Y k = 0 ∨ Y k = 1))
    (hneutral : ∀ j, 1 ≤ j → j < M → headLists X Y p w j = headLists X Y p w 1)
    (hcut : ∀ j, j < M → wordHeight X Y ((j + 1) * p - 1) = 1)
    (hlead : wordHeight X Y (p + d) = 1) (htrail : wordHeight X Y (p + (w - d - 1)) = 1) :
    wordHeight X Y (t * p + d) = 1 ∧
      wordHeight X Y (M * p + w - (t * p + d + 1)) = 1 := by
  have hpre : ∀ j, 1 ≤ j → j < M → wordHeight X Y (j * p - 1) = 1 := fun j hj1 hjM => by
    have := hcut (j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this
  have hjp : ∀ j, 1 ≤ j → 1 ≤ j * p := fun j hj => Nat.mul_pos hj hp
  have hbound : ∀ j, j < M → j * p + w ≤ M * p + w := fun j hj => by
    have : j * p ≤ M * p := Nat.mul_le_mul_right p hj.le
    omega
  have hcong : ∀ j, 1 ≤ j → j < M → ∀ r, r ≤ w →
      wordHeight X Y (j * p + r) = wordHeight X Y (1 * p + r) := by
    intro j hj1 hjM r hr
    have hM1 : 1 < M := by omega
    refine height_block_congr X Y p w j 1 (hjp j hj1) (by simpa using hp) ?_ ?_ (hneutral j hj1 hjM) hr
    · intro i hi
      have h1 := hbin (j * p + i) (by have := hbound j hjM; omega)
      have h2 := hbin (1 * p + i) (by
        have : 1 * p ≤ M * p := Nat.mul_le_mul_right p hM1.le
        omega)
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩
    · rw [hpre j hj1 hjM, hpre 1 le_rfl hM1]
  have hMt : M - t < M := by omega
  have hMt1 : 1 ≤ M - t := by omega
  have e : M * p + w - (t * p + d + 1) = (M - t) * p + (w - d - 1) := by
    have : (M - t) * p + t * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    omega
  refine ⟨?_, ?_⟩
  · rw [hcong t ht1 htM d (by omega), one_mul]; exact hlead
  · rw [e, hcong (M - t) hMt1 hMt (w - d - 1) (by omega), one_mul]; exact htrail

end SkewRestorationClock.Operators
