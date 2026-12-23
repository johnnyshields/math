/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SlotLow
import SkewRestorationBash.CommonCut

/-!
# The truncation of an invertible profile at a square cut

If `(rows, cols, B)` has `H.submatrix rows cols * B = 1` for a lower triangular raw matrix `H`, and
the flags have a square cut at `L`, then the flags below `L` form an invertible profile of their own
with inverse `B` restricted to them, and both inverse laws hold.  The left law is the restriction of
the left law of the whole, because the retained rows below `L` meet no column at or above `L`; the
right law follows from the left by squareness.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

namespace Rational

variable {K : Type*} [Field K]

/-- **Truncation at a square cut.** -/
theorem cut_truncation {N : ℕ} (raw : ℕ → K) {K0 : Type*} [Fintype K0] [DecidableEq K0]
    (rows cols : K0 ↪ Fin N) (B : Matrix K0 K0 K)
    (hAB : (Shields.toeplitzLower raw N).submatrix rows cols * B = 1) {L : ℕ}
    (hL : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) L) :
    let J := {i : K0 // (rows i).val < L}
    let e : J ↪ K0 := ⟨Subtype.val, Subtype.val_injective⟩
    (Shields.toeplitzLower raw N).submatrix (e.trans rows) (e.trans cols) * B.submatrix e e = 1 ∧
      B.submatrix e e * (Shields.toeplitzLower raw N).submatrix (e.trans rows) (e.trans cols) = 1 := by
  intro J e
  have hleft : (Shields.toeplitzLower raw N).submatrix (e.trans rows) (e.trans cols) *
      B.submatrix e e = 1 := by
    ext i j
    have h := congrFun (congrFun hAB i.val) j.val
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply]
    have hsum : ∑ k : J, ((Shields.toeplitzLower raw N).submatrix (e.trans rows) (e.trans cols)) i k *
        (B.submatrix e e) k j =
        ∑ k : K0, ((Shields.toeplitzLower raw N).submatrix rows cols) i.val k * B k j.val := by
      refine Fintype.sum_of_injective e e.injective _ _ ?_ (fun k => rfl)
      intro k hk
      have hkL : ¬ (rows k).val < L := fun hh => hk ⟨⟨k, hh⟩, rfl⟩
      have hcL : ¬ (cols k).val < L := fun hh => hkL ((hL k).mpr hh)
      have hz : (Shields.toeplitzLower raw N).submatrix rows cols i.val k = 0 := by
        simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply]
        rw [ite_eq_right]
        have := i.property
        omega
      rw [hz, zero_mul]
    rw [hsum, h]
    by_cases hij : i = j
    · subst hij; simp
    · have : i.val ≠ j.val := fun hh => hij (Subtype.ext hh)
      simp [hij, this]
  exact ⟨hleft, mul_eq_one_comm.mp hleft⟩

end Rational

end SkewRestorationBash
