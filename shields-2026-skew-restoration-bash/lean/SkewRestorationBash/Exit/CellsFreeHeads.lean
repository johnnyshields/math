/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsSourceStarts
import SkewRestorationBash.Exit.TerminalMatrixEnergy
import SkewRestorationBash.PathEnergy

/-!
# The algebra of a run of bad free heads

A maximal run of bad double-free pairs carries normalized differences `X_j`, zero outside the
run, with the adjacent equation `R(X_{j+1}, X_j) = 0` (the entrance and the exit are its two end
cases, since the exterior values are zero) and the same-index equation `R(X_j, X_j) = 0`, where
`R(A, B) = A K + K' B + 2 A T B`.  Subtracting and summing telescopes the linear part and leaves
the energy identity `2 Σ_j X_j T (X_j − X_{j-1}) = 0`.  This is the operator-free part of the run
argument: the equations are inputs.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

/-- The bilinear form of the paired Riccati equation. -/
def pairedRiccati {R : Type*} [CommRing R] {d : ℕ} (K K' T A B : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin d) (Fin d) R :=
  A * K + K' * B + 2 • (A * T * B)

/-- Telescoping of the paired Riccati equations along a run with zero exterior values. -/
theorem run_energy_identity {R : Type*} [CommRing R] {d : ℕ}
    (K K' T : Matrix (Fin d) (Fin d) R) (X : ℕ → Matrix (Fin d) (Fin d) R) (r : ℕ)
    (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hedge : ∀ j ≤ r, pairedRiccati K K' T (X (j + 1)) (X j) = 0)
    (hsame : ∀ j ≤ r, pairedRiccati K K' T (X (j + 1)) (X (j + 1)) = 0) :
    2 • (∑ j ∈ Finset.range (r + 1), X (j + 1) * T * (X (j + 1) - X j)) = 0 := by
  have hterm : ∀ j ∈ Finset.range (r + 1),
      pairedRiccati K K' T (X (j + 1)) (X (j + 1)) - pairedRiccati K K' T (X (j + 1)) (X j) =
        K' * (X (j + 1) - X j) + 2 • (X (j + 1) * T * (X (j + 1) - X j)) := by
    intro j _
    unfold pairedRiccati
    simp only [Matrix.mul_sub, smul_sub]
    abel
  have hsum := Finset.sum_congr rfl hterm
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub,
    ← Finset.smul_sum] at hsum
  have hl : ∑ j ∈ Finset.range (r + 1), pairedRiccati K K' T (X (j + 1)) (X (j + 1)) = 0 :=
    Finset.sum_eq_zero fun j hj => hsame j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hm : ∑ j ∈ Finset.range (r + 1), pairedRiccati K K' T (X (j + 1)) (X j) = 0 :=
    Finset.sum_eq_zero fun j hj => hedge j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [hl, hm, hr, h0] at hsum
  simpa using hsum.symm

theorem tracePair_self_symm {R : Type*} [CommRing R] {d : ℕ} (T A B : Matrix (Fin d) (Fin d) R) :
    tracePair T T A B = tracePair T T B A := by
  unfold tracePair
  have := Matrix.trace_mul_comm (T * A) (T * B)
  simp only [Matrix.mul_assoc] at this ⊢
  exact this

/-- Tracing the run identity against a shift `Td` gives the square energy of the run.  The
connection is `T = Td - ρ • Tw`, and the `Tw` part is assumed to have zero trace against the
differences (the paper's "the \\(T_w\\) part has zero trace since \\(w>m\\)").  With zero
exterior values the sum of the traces of the squares of consecutive differences is zero, the form
consumed by `central_upper_stationary_of_square_energies`. -/
theorem run_trace_square {R : Type*} [CommRing R] {d : ℕ}
    (Td Tw K K' : Matrix (Fin d) (Fin d) R) (ρ : R) (X : ℕ → Matrix (Fin d) (Fin d) R) (r : ℕ)
    (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hedge : ∀ j ≤ r, pairedRiccati K K' (Td - ρ • Tw) (X (j + 1)) (X j) = 0)
    (hsame : ∀ j ≤ r, pairedRiccati K K' (Td - ρ • Tw) (X (j + 1)) (X (j + 1)) = 0)
    (hTw : ∀ j ≤ r, Matrix.trace (Td * (X (j + 1) * Tw * (X (j + 1) - X j))) = 0) :
    ∑ j ∈ Finset.range (r + 1),
        tracePair Td Td (X (j + 1) - X j) (X (j + 1) - X j) = 0 := by
  have hid := run_energy_identity K K' (Td - ρ • Tw) X r h0 hr hedge hsame
  have htr := congrArg (fun M => Matrix.trace (Td * M)) hid
  simp only [Matrix.mul_zero, Matrix.trace_zero, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_sum, Matrix.trace_sum] at htr
  have hterm : ∀ j ∈ Finset.range (r + 1),
      tracePair Td Td (X (j + 1) - X j) (X (j + 1) - X j) =
        2 • Matrix.trace (Td * (X (j + 1) * (Td - ρ • Tw) * (X (j + 1) - X j))) -
          (tracePair Td Td (X (j + 1)) (X (j + 1)) - tracePair Td Td (X j) (X j)) := by
    intro j hj
    have hjr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hz := hTw j hjr
    have hsw := tracePair_self_symm Td (X (j + 1)) (X j)
    unfold tracePair at hsw ⊢
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc] at hz hsw ⊢
    rw [smul_sub]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    linear_combination hsw + 2 * ρ * hz
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hs1 : ∑ j ∈ Finset.range (r + 1),
      2 • Matrix.trace (Td * (X (j + 1) * (Td - ρ • Tw) * (X (j + 1) - X j))) = 0 := by
    rw [← Finset.smul_sum]
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc] at htr ⊢
    simp only [Matrix.trace_sub, Matrix.trace_smul] at htr ⊢
    exact htr
  have hs2 : ∑ j ∈ Finset.range (r + 1),
      (tracePair Td Td (X (j + 1)) (X (j + 1)) - tracePair Td Td (X j) (X j)) = 0 := by
    rw [Finset.sum_range_sub (fun j => tracePair Td Td (X j) (X j)) (r + 1), hr, h0]
    simp [tracePair]
  rw [hs1, hs2]
  simp

end SkewRestorationBash
