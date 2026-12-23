/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleResidueRun
import SkewRestorationBash.Exit.TerminalUColumn
import Mathlib.Algebra.Ring.IsFormallyReal

/-!
# The greatest-offset argument of the run energy

For the shift `T_q` by `q` and a matrix `Y` all of whose entries above offset `q` vanish, the trace
`tr(T_q Y T_q Y)` is the sum of the squares of `(T_q Y)_{ii} = Y_{i-q,i}`, the entries of `Y` at
offset exactly `q`.  Over a formally real ring a vanishing sum of such squares along a run kills
every entry at that offset.  Descending in `q`, a vanishing energy at every shift kills every entry
at every offset `≥ 0`: the paper's "the greatest nonzero offset is impossible", over the run.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

section Offset

variable {K : Type*} [CommRing K] {d : ℕ}

/-- The trace of the doubled shift is the sum of squares of the diagonal of `T Y`, when nothing
lies above offset `q`. -/
theorem tracePair_shift_eq_sum_sq (q : ℕ) (Y : Matrix (Fin d) (Fin d) K)
    (hY : ∀ a b : Fin d, a.val + q < b.val → Y a b = 0) :
    tracePair (ordinaryStrideShift K d q) (ordinaryStrideShift K d q) Y Y =
      ∑ i : Fin d, (ordinaryStrideShift K d q * Y) i i * (ordinaryStrideShift K d q * Y) i i := by
  have h : tracePair (ordinaryStrideShift K d q) (ordinaryStrideShift K d q) Y Y =
      Matrix.trace ((ordinaryStrideShift K d q * Y) * (ordinaryStrideShift K d q * Y)) := by
    simp only [tracePair, Matrix.mul_assoc]
  rw [h]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    have hz : ∀ x y : Fin d, x.val < y.val → (ordinaryStrideShift K d q * Y) x y = 0 := by
      intro x y hxy
      rw [shift_mul_apply]
      split_ifs with hq
      · exact hY _ _ (by simp only; omega)
      · rfl
    rcases lt_or_gt_of_ne (fun e => hk (Fin.ext e.symm) : i.val ≠ k.val) with h1 | h1
    · rw [hz i k h1, zero_mul]
    · rw [hz k i h1, mul_zero]
  · simp


end Offset

section Real

variable {K : Type*} [Field K] [IsFormallyReal K] {d : ℕ}

/-- **Offset `q` is killed by a vanishing energy.**  If along a run every matrix has no entry above
offset `q` and the energies at shift `q` sum to zero, every entry at offset `q` vanishes. -/
theorem offset_killed_of_energy (q : ℕ) {ι : Type*} (s : Finset ι) (Y : ι → Matrix (Fin d) (Fin d) K)
    (hY : ∀ x ∈ s, ∀ a b : Fin d, a.val + q < b.val → Y x a b = 0)
    (hE : ∑ x ∈ s, tracePair (ordinaryStrideShift K d q) (ordinaryStrideShift K d q) (Y x) (Y x) = 0) :
    ∀ x ∈ s, ∀ a b : Fin d, a.val + q = b.val → Y x a b = 0 := by
  intro x hx a b hab
  have hsq : ∀ x ∈ s, ∀ i : Fin d,
      (ordinaryStrideShift K d q * Y x) i i * (ordinaryStrideShift K d q * Y x) i i = 0 := by
    have hsum : ∑ x ∈ s, ∑ i : Fin d,
        (ordinaryStrideShift K d q * Y x) i i * (ordinaryStrideShift K d q * Y x) i i = 0 := by
      rw [← hE]
      exact Finset.sum_congr rfl fun x hx => (tracePair_shift_eq_sum_sq q (Y x) (hY x hx)).symm
    classical
    intro x hx i
    let f : ι × Fin d → K := fun t => (ordinaryStrideShift K d q * Y t.1) t.2 t.2 *
      (ordinaryStrideShift K d q * Y t.1) t.2 t.2
    have h2 : ∑ t ∈ s ×ˢ (Finset.univ : Finset (Fin d)), f t = 0 := by
      rw [Finset.sum_product]; exact hsum
    have hmem : (x, i) ∈ s ×ˢ (Finset.univ : Finset (Fin d)) := by simp [hx]
    rw [← Finset.add_sum_erase _ f hmem] at h2
    have hsq1 : IsSumSq (∑ t ∈ (s ×ˢ (Finset.univ : Finset (Fin d))).erase (x, i), f t) := by
      refine IsSumSq.sum fun t _ => ?_
      exact IsSumSq.mul_self _
    have := IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self
      ((ordinaryStrideShift K d q * Y x) i i)) hsq1 h2
    exact this
  have h1 := hsq x hx b
  have h2 := mul_self_eq_zero.mp h1
  rw [shift_mul_apply] at h2
  rw [dite_eq_left (by have := hab; omega)] at h2
  have e : (⟨b.val - q, by have := b.isLt; omega⟩ : Fin d) = a := Fin.ext (by simp only; omega)
  rwa [e] at h2

/-- **A vanishing energy at every shift kills every offset `≥ 0`.**  Descending in `q`, if along the
run the energies at shift `q` vanish for every `q < d` whenever nothing lies above offset `q`, then
every entry on or above the diagonal of every matrix of the run is zero. -/
theorem upper_zero_of_energies {ι : Type*} (s : Finset ι) (Y : ι → Matrix (Fin d) (Fin d) K)
    (hE : ∀ q < d, (∀ x ∈ s, ∀ a b : Fin d, a.val + q < b.val → Y x a b = 0) →
      ∑ x ∈ s, tracePair (ordinaryStrideShift K d q) (ordinaryStrideShift K d q) (Y x) (Y x) = 0) :
    ∀ x ∈ s, ∀ a b : Fin d, a.val ≤ b.val → Y x a b = 0 := by
  -- claim: for every `q`, entries with offset `≥ q` vanish
  have key : ∀ m : ℕ, ∀ x ∈ s, ∀ a b : Fin d, a.val + (d - m) ≤ b.val → Y x a b = 0 := by
    intro m
    induction m with
    | zero =>
      intro x _ a b h
      have := b.isLt; omega
    | succ m ih =>
      intro x hx a b hab
      by_cases hle : m + 1 ≤ d
      · have hq : d - (m + 1) < d := by
          have := a.isLt; omega
        have hup : ∀ x ∈ s, ∀ a b : Fin d, a.val + (d - (m + 1)) < b.val → Y x a b = 0 := by
          intro x hx a b h
          exact ih x hx a b (by omega)
        have := offset_killed_of_energy (d - (m + 1)) s Y hup (hE _ hq hup)
        by_cases heq : a.val + (d - (m + 1)) = b.val
        · exact this x hx a b heq
        · exact hup x hx a b (by omega)
      · exact ih x hx a b (by omega)
  intro x hx a b hab
  exact key d x hx a b (by omega)

end Real

end SkewRestorationBash
