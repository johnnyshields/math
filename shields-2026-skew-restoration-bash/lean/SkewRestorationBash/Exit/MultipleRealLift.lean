/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleConstRun

/-!
# The realness lift of the low matrices

The run energy vanishes in the residue field, but the squares-sum argument needs a formally real
field.  The paper lifts the low matrices to the real field `ℚ(h_1, …, h_{p-1})` ("only its low
matrices are lifted from the residue") and runs the greatest-offset argument there.  This module is
the lift for any injective ring homomorphism `φ : S → K` from a formally real field `S`: if the
matrices of the run have entries in `S` and the energy identities hold in `K` between their images,
every entry of the run on or above the diagonal vanishes in `S` (hence in `K`).  The instance for
the low subfield of the residue field is supplied by the entries-in-the-low-field facts of the
windows and the formal reality of that field.

This lift has no consumer: `OtherField N` is itself formally real (`otherField_isFormallyReal`), so
`run_upper_zero_residue` applies to the residue field directly.  It is kept as a general statement.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

section Lift

variable {S K : Type*} [Field S] [Field K] [IsFormallyReal S] (φ : S →+* K)
  {d : ℕ}

/-- A ring map carries the shift matrix to the shift matrix. -/
theorem map_ordinaryStrideShift (q : ℕ) :
    φ.mapMatrix (ordinaryStrideShift S d q) = ordinaryStrideShift K d q := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ordinaryStrideShift, Matrix.of_apply]
  split_ifs <;> simp

/-- A ring map carries `tracePair` of the shift to `tracePair` of the shift. -/
theorem map_tracePair_shift (q : ℕ) (Y : Matrix (Fin d) (Fin d) S) :
    φ (tracePair (ordinaryStrideShift S d q) (ordinaryStrideShift S d q) Y Y) =
      tracePair (ordinaryStrideShift K d q) (ordinaryStrideShift K d q)
        (φ.mapMatrix Y) (φ.mapMatrix Y) := by
  unfold tracePair
  rw [← map_ordinaryStrideShift φ q]
  have h := AddMonoidHom.map_trace φ.toAddMonoidHom
    (ordinaryStrideShift S d q * Y * ordinaryStrideShift S d q * Y)
  change φ (Matrix.trace _) = Matrix.trace (Matrix.map _ φ) at h
  rw [h]
  congr 1
  simp only [RingHom.mapMatrix_apply]
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul]

/-- **The lift.**  If the energies of the images vanish in `K` whenever nothing lies above the
offset in the images, every entry on or above the diagonal of every matrix of the run vanishes in
`S`. -/
theorem upper_zero_of_energies_lift (hφ : Function.Injective φ) {ι : Type*} (s : Finset ι) (Y : ι → Matrix (Fin d) (Fin d) S)
    (hE : ∀ q < d, (∀ x ∈ s, ∀ a b : Fin d, a.val + q < b.val → φ.mapMatrix (Y x) a b = 0) →
      ∑ x ∈ s, tracePair (ordinaryStrideShift K d q) (ordinaryStrideShift K d q)
        (φ.mapMatrix (Y x)) (φ.mapMatrix (Y x)) = 0) :
    ∀ x ∈ s, ∀ a b : Fin d, a.val ≤ b.val → Y x a b = 0 := by
  refine upper_zero_of_energies s Y fun q hq hup => ?_
  have hK := hE q hq (fun x hx a b hab => by
    simp [RingHom.mapMatrix_apply, hup x hx a b hab])
  apply hφ
  rw [map_zero, map_sum]
  simp only [map_tracePair_shift φ]
  exact hK

/-- **A constant-reference run returns every entry on and above the diagonal, lifted.**  The run
`A` and the reference `F` have entries in the formally real field `S`; the energy identities are
those of their images in `K`. -/
theorem run_upper_zero_const_lift (hφ : Function.Injective φ) (A : ℕ → Matrix (Fin d) (Fin d) S)
    (F : Matrix (Fin d) (Fin d) S) (s L : ℕ) (h₀ : A s = F)
    (hE : ∀ q < d, (∀ i ∈ Finset.range L, ∀ a b : Fin d, a.val + q < b.val →
        φ.mapMatrix ((A (s + i + 1) - F) - (A (s + i) - F)) a b = 0) →
      ∑ i ∈ Finset.range L, tracePair (ordinaryStrideShift K d q) (ordinaryStrideShift K d q)
        (φ.mapMatrix ((A (s + i + 1) - F) - (A (s + i) - F)))
        (φ.mapMatrix ((A (s + i + 1) - F) - (A (s + i) - F))) = 0) :
    ∀ i ≤ L, ∀ a b : Fin d, a.val ≤ b.val → (A (s + i) - F) a b = 0 := by
  have hinc := upper_zero_of_energies_lift φ hφ (Finset.range L)
    (fun i => (A (s + i + 1) - F) - (A (s + i) - F)) hE
  intro i
  induction i with
  | zero =>
    intro _ a b _
    simp [h₀]
  | succ i ih =>
    intro hi a b hab
    have h1 := ih (by omega) a b hab
    have h2 := hinc i (Finset.mem_range.mpr (by omega)) a b hab
    have : (A (s + (i + 1)) - F) a b = (A (s + i) - F) a b +
        ((A (s + i + 1) - F) - (A (s + i) - F)) a b := by
      simp only [Matrix.sub_apply]; ring
    rw [this, h1, h2, add_zero]

end Lift

end SkewRestorationBash
