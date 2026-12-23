/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailDiagResidue
import SkewRestorationBash.OrdinaryBalancedPrivate

/-!
# The adjacent double residue in the selected local ring

The adjacent private energy of `ordinary_balanced_adjacent_private_energy` is a polynomial identity
in the actual physical raws.  Clearing the squares by the square of the monic of a selected prime
and reading the residue at that prime in the selected local ring (which carries every higher raw as
a unit) gives, for the changes of the placed-prime indicators on the offset-`B` corners of the
private windows, the sum of the squares of the changes equal to the residue of the stride-one
connection coefficient times the first count minus the last count.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

section Generic

/-- **The clearing step.**  If the entries `e i` of a square-sum identity `∑ e² = cc ∑ e` are the
images, up to a common factor `φ m`, of elements `z i` of a ring embedded in the ambient one, and
the coefficient `cc` likewise, then the identity holds for the `z i` and `zc` in the small ring, and
therefore for every ring map out of it. -/
theorem energy_residue_of_embedding {R S K ι : Type*} [CommRing R] [CommRing S] [CommRing K]
    (φ : R →+* S) (hφ : Function.Injective φ) (ρ : R →+* K) (s : Finset ι) (m zc : R)
    (z : ι → R) (e : ι → S) (cc : S) (hz : ∀ i, φ (z i) = φ m * e i) (hzc : φ zc = φ m * cc)
    (hE : ∑ i ∈ s, e i ^ 2 = cc * ∑ i ∈ s, e i) :
    ∑ i ∈ s, ρ (z i) ^ 2 = ρ zc * ∑ i ∈ s, ρ (z i) := by
  have h : ∑ i ∈ s, z i ^ 2 = zc * ∑ i ∈ s, z i := by
    apply hφ
    simp only [map_sum, map_pow, map_mul, hz, hzc]
    have h1 : ∑ i ∈ s, (φ m * e i) ^ 2 = φ m ^ 2 * ∑ i ∈ s, e i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : φ m * cc * ∑ i ∈ s, φ m * e i = φ m ^ 2 * (cc * ∑ i ∈ s, e i) := by
      rw [← Finset.mul_sum]
      ring
    rw [h1, h2, hE]
  have := congrArg ρ h
  simpa only [map_sum, map_pow, map_mul] using this

end Generic

section Private

variable {d : ℕ}

-- TODO-COPIED: `balanced_private_shift_diagonal` and `balanced_private_sum_trace` of
-- `OrdinaryBalancedPrivate.lean`, where they are private.
private theorem shift_diagonal (q : ℕ) (X : Matrix (Fin d) (Fin d) CohField) (i j : Fin d)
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

private theorem shift_diagonal_zero (q : ℕ) (X : Matrix (Fin d) (Fin d) CohField) (j : Fin d)
    (h : j.val < q) : (ordinaryStrideShift CohField d q * X) j j = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk' : j.val ≠ k.val + q := by omega
  simp [ordinaryStrideShift, hk']

private theorem sum_trace (A : ℕ → Matrix (Fin d) (Fin d) CohField) (q L : ℕ) :
    (∑ j : Fin L, Matrix.trace (ordinaryStrideShift CohField d q * (A (j.val + 1) - A j.val))) =
      Matrix.trace (ordinaryStrideShift CohField d q * (A L - A 0)) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => Matrix.trace (ordinaryStrideShift CohField d q * (A (j + 1) - A j)))]
  simpa only [mul_sub, Matrix.trace_sub] using
    Finset.sum_range_sub (fun j => Matrix.trace (ordinaryStrideShift CohField d q * A j)) L

/-- The placed-prime indicator at the offset-`B` corner of the diagonal position `i` (the pair of
seats `(a + i - B, a + i)`) of the private window starting at `a`; zero when the position is below
`B`. -/
noncomputable def windowBit {N : ℕ} (R : NoTailRead N) (π : Lambda) (a B : ℕ) (i : ℕ) : ℤ :=
  if h : B ≤ i ∧ a + i < N + 1 then
    placedBit R ⟨a + (i - B), by omega⟩ ⟨a + i, h.2⟩ π
  else 0

/-- **The adjacent double residue of the private windows.**  Let `a j` be the starts of the private
windows `j < M` of a read `R`, of common width `d = w' + 1`, with the greatest displacement of every
adjacent window change at most `B = span D`, and `B < d`.  If the stride-one coefficient `cc 1 B` is
the image of a local element `zc` cleared by the monic, then the sum over the adjacent edges of
the squares of the changes of the placed-prime indicators equals the residue of `zc` times the first
count minus the last count. -/
theorem private_local_double_residue {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {N M w' : ℕ} (R : NoTailRead N)
    (hR : IsConnectedSkew R.diagram) (a : ℕ → ℕ)
    (ha : ∀ j < M, a j + (w' + 1) ≤ N + 1) (ha0 : ∀ j < M, 0 < a j)
    (hc0 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j))
    (hc1 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j + (w' + 1)))
    (hB : CornerGluing.span D < w' + 1) {w : ℕ} (cc : ℕ → ℕ → CohField)
    (obs : BalancedPrivateTraces (fun j => noTailWindow R (a j) (w' + 1)) cc M w)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut (CornerGluing.span D)
      (noTailWindow R (a (j + 1)) (w' + 1) - noTailWindow R (a j) (w' + 1)))
    (zc : c.RegularRing)
    (hzc : privatePhysicalLocal c zc =
      privatePhysicalLocal c (selectedBirthMonic c) * cc 1 (CornerGluing.span D)) :
    ∑ j : Fin (M - 1), ∑ i : Fin (w' + 1),
        (((windowBit R (CornerGluing.cellSchur D hD.1) (a j.val) (CornerGluing.span D) i.val -
          windowBit R (CornerGluing.cellSchur D hD.1) (a (j.val + 1)) (CornerGluing.span D)
            i.val : ℤ) : OtherField c.top)) ^ 2 =
      c.regularResidue zc *
        (∑ j : Fin (M - 1), ∑ i : Fin (w' + 1),
          (((windowBit R (CornerGluing.cellSchur D hD.1) (a j.val) (CornerGluing.span D) i.val -
            windowBit R (CornerGluing.cellSchur D hD.1) (a (j.val + 1)) (CornerGluing.span D)
              i.val : ℤ) : OtherField c.top))) := by
  classical
  set B := CornerGluing.span D with hBdef
  set π := CornerGluing.cellSchur D hD.1 with hπ
  let A : ℕ → Matrix (Fin (w' + 1)) (Fin (w' + 1)) CohField :=
    fun j => noTailWindow R (a j) (w' + 1)
  -- the local element of every diagonal entry
  have hloc : ∀ (j : Fin (M - 1)) (i : Fin (w' + 1)),
      ∃ z : c.RegularRing, privatePhysicalLocal c z =
          privatePhysicalLocal c (selectedBirthMonic c) *
            (ordinaryStrideShift CohField (w' + 1) B * (A (j.val + 1) - A j.val)) i i ∧
        c.regularResidue z =
          (((windowBit R π (a j.val) B i.val - windowBit R π (a (j.val + 1)) B i.val : ℤ)) :
            OtherField c.top) := by
    intro j i
    have hj : j.val + 1 < M := by have := j.isLt; omega
    by_cases hi : B ≤ i.val
    · have hisz : i.val - B < w' + 1 := by omega
      obtain ⟨z, hz1, hz2⟩ := window_diag_residue c R hR (w := w') (a := a j.val)
        (b := a (j.val + 1)) (ha j.val (by omega)) (ha (j.val + 1) hj) (ha0 j.val (by omega))
        (ha0 (j.val + 1) hj) (hc0 j.val (by omega)) (hc1 j.val (by omega)) (hc0 _ hj) (hc1 _ hj)
        (hUpper j.val hj) ⟨i.val - B, hisz⟩ i (by simp only; omega)
      refine ⟨z, ?_, ?_⟩
      · rw [hz1, shift_diagonal B _ ⟨i.val - B, hisz⟩ i (by simp only; omega)]
      · rw [hz2]
        have e1 : windowBit R π (a j.val) B i.val =
            placedBit R (strideWindow (ha j.val (by omega)) ⟨i.val - B, hisz⟩)
              (strideWindow (ha j.val (by omega)) i) π := by
          unfold windowBit
          have hh : B ≤ i.val ∧ a j.val + i.val < N + 1 := ⟨hi, by
            have := ha j.val (by omega); omega⟩
          simp only [hh, and_self, ↓reduceDIte]
          rfl
        have e2 : windowBit R π (a (j.val + 1)) B i.val =
            placedBit R (strideWindow (ha (j.val + 1) hj) ⟨i.val - B, hisz⟩)
              (strideWindow (ha (j.val + 1) hj) i) π := by
          unfold windowBit
          have hh : B ≤ i.val ∧ a (j.val + 1) + i.val < N + 1 := ⟨hi, by
            have := ha (j.val + 1) hj; omega⟩
          simp only [hh, and_self, ↓reduceDIte]
          rfl
        rw [e1, e2]
        push_cast
        ring
    · refine ⟨0, ?_, ?_⟩
      · rw [map_zero, shift_diagonal_zero B _ i (by omega), mul_zero]
      · have e1 : windowBit R π (a j.val) B i.val = 0 := by
          unfold windowBit; rw [dite_eq_right_iff.mpr (fun h => absurd h.1 hi)]
        have e2 : windowBit R π (a (j.val + 1)) B i.val = 0 := by
          unfold windowBit; rw [dite_eq_right_iff.mpr (fun h => absurd h.1 hi)]
        rw [map_zero, e1, e2]
        simp
  choose z hz1 hz2 using hloc
  -- the energy identity in the ambient field
  have hE := ordinary_balanced_adjacent_private_energy (d := w' + 1) A cc obs B hB hUpper
  have htr : Matrix.trace (ordinaryStrideShift CohField (w' + 1) B * (A (M - 1) - A 0)) =
      ∑ j : Fin (M - 1), ∑ i : Fin (w' + 1),
        (ordinaryStrideShift CohField (w' + 1) B * (A (j.val + 1) - A j.val)) i i := by
    rw [← sum_trace A B (M - 1)]
    simp only [Matrix.trace, Matrix.diag_apply]
  rw [htr] at hE
  have key := energy_residue_of_embedding (privatePhysicalLocal c)
    (private_physical_local_injective c) c.regularResidue Finset.univ
    (selectedBirthMonic c) zc (fun x : Fin (M - 1) × Fin (w' + 1) => z x.1 x.2)
    (fun x => (ordinaryStrideShift CohField (w' + 1) B * (A (x.1.val + 1) - A x.1.val)) x.2 x.2)
    (cc 1 B) (fun x => hz1 x.1 x.2) hzc (by simp only [Fintype.sum_prod_type]; exact hE)
  simp only [hz2, Fintype.sum_prod_type] at key
  exact key

end Private

end SkewRestorationBash
