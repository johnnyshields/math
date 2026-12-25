/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.IncrementProof

/-!
# Constant subdiagonals of `M_b D_{w_A} - D_{w_B} M_b`

The end of the argument of `subsec:reverse-sort`.  The entry `(a + s, a)` of
`M_b D_{w_A} - D_{w_B} M_b` is `b[s] (w_A[a] - w_B[a + s])`.  If every subdiagonal of a primitive
multiplier `b` is constant and the two lists agree at their first position, the lists are one and
the same constant list.

The hypothesis that the subdiagonals are constant is what the mixed derivatives of
`eq:sort-operator` give; that step is not proved here.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

/-- **The lists of a sort are constant.**  `A → B` is a primitive arrow of span `m` with
`2 m ≤ N`, `n` is `m` or `m + 1`, `w_A` is binary on `[0, n - 1]`, and on every supported
subdiagonal (the main one included) the entries do not change.  Conditional on three statements of
the companion paper. -/
theorem sort_lists_const (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ} (hN : OrientedBelow N)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) (hne : ¬IsTranslate A B) (prim : gridDivisor hA hB = 1)
    (hsp : 2 * span A ≤ N) {n : ℕ} (hn : n = span A ∨ n = span A + 1) (wA wB : ℕ → ℤ)
    (bin : ∀ i < n, wA i = 0 ∨ wA i = 1) (head : wA 0 = wB 0)
    (diag : ∀ s, coeff s (ratio hA hB) ≠ 0 → ∀ a, a + 1 + s < n →
      wA (a + 1) - wB (a + 1 + s) = wA a - wB (a + s)) :
    ∀ i < n, wA i = wA 0 ∧ wB i = wA 0 := by
  have b0 : coeff 0 (ratio hA hB) ≠ 0 := by
    rw [constantCoeff_ratio]
    exact one_ne_zero
  have same : ∀ i < n, wA i = wB i := by
    intro i
    induction i with
    | zero => exact fun _ => head
    | succ i ih =>
      intro hi
      have h1 := diag 0 b0 i (by omega)
      rw [add_zero, add_zero] at h1
      have := ih (by omega)
      omega
  have inc : ∀ s ∈ gridSteps hA hB, ConstIncrement wA n s := by
    intro s hs
    have hs' : coeff s (ratio hA hB) ≠ 0 := (mem_filter.1 hs).2
    have key : ∀ a, a + s < n → wA a - wA (a + s) = wA 0 - wA s := by
      intro a
      induction a with
      | zero => intro _; rw [zero_add]
      | succ a ih =>
        intro ha
        have h1 := diag s hs' a ha
        rw [← same _ ha, ← same _ (by omega : a + s < n)] at h1
        rw [h1]
        exact ih (by omega)
    refine ⟨wA s - wA 0, fun a ha => ?_⟩
    have := key a ha
    omega
  intro i hi
  have c := increment hP hfix hfaith N hN A B hA hB co hne prim hsp n hn wA bin inc i hi
  exact ⟨c, (same i hi) ▸ c⟩

end SkewExistenceAyb.Grids
