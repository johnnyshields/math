/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedLocalEnergy
import SkewRestorationBash.Exit.ValuationSquares
import SkewRestorationBash.Exit.RawEntrySimplePole
import SkewRestorationBash.Exit.PoleOfEntries
import SkewRestorationBash.Exit.WindowEntryForm

/-!
# The energy of adjacent window changes at a prime that is not the terminal one

Let `A j` be windows of a read, `B` an offset with no entry of any adjacent change above it, and
`c` a selected coordinate for which every diagonal entry of an adjacent change at the offset `B`,
cleared by the monic, is the image of a local element, and the stride-one coefficient is the image
of a local element divisible by the monic (residue zero).  Then the energy identity of the marked
traces gives that the sum of the squares of the residues of those local elements is zero, hence
every residue is zero (the residue field is formally real), and every entry at the offset `B`
is regular at `c`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

section Copied

variable {d : ℕ}

private theorem shift_diag (q : ℕ) (X : Matrix (Fin d) (Fin d) CohField) (i j : Fin d)
    (h : j.val = i.val + q) : (ordinaryStrideShift CohField d q * X) j j = X i j := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [ordinaryStrideShift, h]
  · intro k _ hk
    have hk' : j.val ≠ k.val + q := by
      intro h'
      apply hk
      exact Fin.ext (by omega)
    simp [ordinaryStrideShift, hk']
  · simp

private theorem shift_diag_zero (q : ℕ) (X : Matrix (Fin d) (Fin d) CohField) (j : Fin d)
    (h : j.val < q) : (ordinaryStrideShift CohField d q * X) j j = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk' : j.val ≠ k.val + q := by omega
  simp [ordinaryStrideShift, hk']

private theorem sum_trace' (A : ℕ → Matrix (Fin d) (Fin d) CohField) (q L : ℕ) :
    (∑ j : Fin L, Matrix.trace (ordinaryStrideShift CohField d q * (A (j.val + 1) - A j.val))) =
      Matrix.trace (ordinaryStrideShift CohField d q * (A L - A 0)) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => Matrix.trace (ordinaryStrideShift CohField d q * (A (j + 1) - A j)))]
  simpa only [mul_sub, Matrix.trace_sub] using
    Finset.sum_range_sub (fun j => Matrix.trace (ordinaryStrideShift CohField d q * A j)) L

end Copied

/-- **Every entry at the offset `B` of an adjacent change is regular, from local elements for the
diagonal entries and a normalizer of residue zero.** -/
theorem change_entries_regular_of_locals {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD) {M w' : ℕ}
    (A : ℕ → Matrix (Fin (w' + 1)) (Fin (w' + 1)) CohField) (cc : ℕ → ℕ → CohField) {w : ℕ}
    (obs : BalancedPrivateTraces A cc M w) (B : ℕ) (hB : B < w' + 1)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut B (A (j + 1) - A j))
    (zc : c.RegularRing)
    (hzc : privatePhysicalLocal c zc = privatePhysicalLocal c (selectedBirthMonic c) * cc 1 B)
    (hres : c.regularResidue zc = 0)
    (hloc : ∀ (j : Fin (M - 1)) (i : Fin (w' + 1)), ∃ z : c.RegularRing,
      privatePhysicalLocal c z = privatePhysicalLocal c (selectedBirthMonic c) *
        (ordinaryStrideShift CohField (w' + 1) B * (A (j.val + 1) - A j.val)) i i) :
    ∀ (j : Fin (M - 1)) (i : Fin (w' + 1)), ∃ z : c.RegularRing,
      privatePhysicalLocal c z = privatePhysicalLocal c (selectedBirthMonic c) *
        (ordinaryStrideShift CohField (w' + 1) B * (A (j.val + 1) - A j.val)) i i ∧
      c.regularResidue z = 0 := by
  classical
  choose z hz1 using hloc
  have hE := ordinary_balanced_adjacent_private_energy (d := w' + 1) A cc obs B hB hUpper
  have htr : Matrix.trace (ordinaryStrideShift CohField (w' + 1) B * (A (M - 1) - A 0)) =
      ∑ j : Fin (M - 1), ∑ i : Fin (w' + 1),
        (ordinaryStrideShift CohField (w' + 1) B * (A (j.val + 1) - A j.val)) i i := by
    rw [← sum_trace' A B (M - 1)]
    simp only [Matrix.trace, Matrix.diag_apply]
  rw [htr] at hE
  have key := energy_residue_of_embedding (privatePhysicalLocal c)
    (private_physical_local_injective c) c.regularResidue Finset.univ
    (selectedBirthMonic c) zc (fun x : Fin (M - 1) × Fin (w' + 1) => z x.1 x.2)
    (fun x => (ordinaryStrideShift CohField (w' + 1) B * (A (x.1.val + 1) - A x.1.val)) x.2 x.2)
    (cc 1 B) (fun x => hz1 x.1 x.2) hzc (by simp only [Fintype.sum_prod_type]; exact hE)
  rw [hres, zero_mul] at key
  have hzero := otherField_sum_sq_eq_zero Finset.univ
    (fun x : Fin (M - 1) × Fin (w' + 1) => c.regularResidue (z x.1 x.2)) key
  intro j i
  exact ⟨z j i, hz1 j i, hzero (j, i) (Finset.mem_univ _)⟩

/-- **An entry at the offset `B` of an adjacent change has a local element of residue zero.** -/
theorem change_entry_residue_zero {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD) {M w' : ℕ}
    (A : ℕ → Matrix (Fin (w' + 1)) (Fin (w' + 1)) CohField) (cc : ℕ → ℕ → CohField) {w : ℕ}
    (obs : BalancedPrivateTraces A cc M w) (B : ℕ) (hB : B < w' + 1)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut B (A (j + 1) - A j))
    (zc : c.RegularRing)
    (hzc : privatePhysicalLocal c zc = privatePhysicalLocal c (selectedBirthMonic c) * cc 1 B)
    (hres : c.regularResidue zc = 0)
    (hloc : ∀ (j : Fin (M - 1)) (i : Fin (w' + 1)), ∃ z : c.RegularRing,
      privatePhysicalLocal c z = privatePhysicalLocal c (selectedBirthMonic c) *
        (ordinaryStrideShift CohField (w' + 1) B * (A (j.val + 1) - A j.val)) i i)
    (j : Fin (M - 1)) (i k : Fin (w' + 1)) (hik : k.val = i.val + B) :
    ∃ z : c.RegularRing, privatePhysicalLocal c z = privatePhysicalLocal c (selectedBirthMonic c) *
        (A (j.val + 1) - A j.val) i k ∧ c.regularResidue z = 0 := by
  obtain ⟨z, hz1, hz2⟩ := change_entries_regular_of_locals c A cc obs B hB hUpper zc hzc hres hloc j k
  exact ⟨z, by rw [hz1, shift_diag B _ i k hik], hz2⟩

/-- **The diagonal entries at the offset `B > 0` of a window change, cleared by the monic, are local
elements.**  Each is the difference of two raw private entries, and a raw private entry has at most a
simple pole. -/
theorem window_diag_locals {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {N : ℕ} (H : NoTailRead N) (hH : IsConnectedSkew H.diagram)
    {w a b : ℕ} (ha : a + (w + 1) ≤ N + 1) (hb : b + (w + 1) ≤ N + 1)
    (a₀ : HasPhysicalSquareCutBefore H.diagram a)
    (a₁ : HasPhysicalSquareCutBefore H.diagram (a + (w + 1)))
    (b₀ : HasPhysicalSquareCutBefore H.diagram b)
    (b₁ : HasPhysicalSquareCutBefore H.diagram (b + (w + 1))) {B : ℕ} (hB0 : 0 < B)
    (hcut : BalancedPrivateUpperCut B (noTailWindow H b (w + 1) - noTailWindow H a (w + 1)))
    (i : Fin (w + 1)) :
    ∃ z : c.RegularRing, privatePhysicalLocal c z = privatePhysicalLocal c (selectedBirthMonic c) *
      (ordinaryStrideShift CohField (w + 1) B *
        (noTailWindow H b (w + 1) - noTailWindow H a (w + 1))) i i := by
  classical
  by_cases hi : B ≤ i.val
  · have hisz : i.val - B < w + 1 := by have := i.isLt; omega
    let i' : Fin (w + 1) := ⟨i.val - B, hisz⟩
    rw [shift_diag B _ i' i (by simp only [i']; omega)]
    obtain ⟨-, hd⟩ := ordinary_balanced_actual_raw_diagonal H ha hb a₀ a₁ b₀ b₁ hcut
    rw [hd i' i (by simp only [i']; omega)]
    obtain ⟨z₂, hz₂⟩ := ordinary_private_raw_monic_local c H hH (strideWindow hb i')
      (strideWindow hb i) (by change b + (i.val - B) < b + i.val; omega)
    obtain ⟨z₁, hz₁⟩ := ordinary_private_raw_monic_local c H hH (strideWindow ha i')
      (strideWindow ha i) (by change a + (i.val - B) < a + i.val; omega)
    exact ⟨z₂ - z₁, by rw [map_sub, hz₂, hz₁, ← mul_sub]; rfl⟩
  · refine ⟨0, ?_⟩
    rw [shift_diag_zero B _ i (by omega), map_zero, mul_zero]

end SkewRestorationBash
