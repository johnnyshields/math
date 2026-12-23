/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryUnitSeat
import SkewRestorationBash.PhysicalRawShift
import SkewRestorationBash.EmbeddedInverse

/-!
# The gauge conjugation of a block behind a square cut

A matrix with a square cut at `c` (no entry above the diagonal block structure: `P i j = 0` for
`i < c ≤ j`) conjugated by a lower triangular Toeplitz gauge has, on the diagonal block
`[c, n)`, the conjugation of the block by the gauge truncated to the size of the block.  Only
the first `n - c` coefficients of the gauge enter.

Sorry-free.
-/

namespace SkewRestorationBash

section BlockGauge

variable {K : Type*} [Field K]

/-- The window of size `d` at offset `c` of a matrix of size `c + d`. -/
def blockEmb (c d : ℕ) : Fin d → Fin (c + d) := fun x => ⟨c + x.val, by omega⟩

private theorem sum_block {c d : ℕ} (f : Fin (c + d) → K)
    (h0 : ∀ i : Fin (c + d), i.val < c → f i = 0) :
    (∑ i, f i) = ∑ x : Fin d, f (blockEmb c d x) := by
  have hinj : Function.Injective (blockEmb c d) := by
    intro x y h
    apply Fin.ext
    have := congrArg Fin.val h
    simp only [blockEmb] at this
    omega
  symm
  calc (∑ x : Fin d, f (blockEmb c d x)) =
      ∑ i ∈ (Finset.univ : Finset (Fin d)).image (blockEmb c d), f i :=
        (Finset.sum_image hinj.injOn).symm
    _ = ∑ i, f i := by
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
      by_cases hc : i.val < c
      · exact h0 i hc
      · exfalso
        apply hi
        refine Finset.mem_image.mpr ⟨⟨i.val - c, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        simp only [blockEmb]
        omega

/-- **The block of a conjugation behind a square cut.** -/
theorem normalized_block_of_cut {c d : ℕ} (g : ℕ → K) (hg : g 0 = 1)
    (P : Matrix (Fin (c + d)) (Fin (c + d)) K)
    (hcut : ∀ i j : Fin (c + d), i.val < c → c ≤ j.val → P i j = 0) :
    (normalizedInverse (toeplitzGaugeUnit (c + d) hg) P).submatrix (blockEmb c d)
        (blockEmb c d) =
      normalizedInverse (toeplitzGaugeUnit d hg) (P.submatrix (blockEmb c d) (blockEmb c d)) := by
  ext i j
  change ((Shields.toeplitzLower (Shields.recipCoeff g) (c + d) * P *
    Shields.toeplitzLower g (c + d)) (blockEmb c d i) (blockEmb c d j)) =
    ((Shields.toeplitzLower (Shields.recipCoeff g) d *
      P.submatrix (blockEmb c d) (blockEmb c d) * Shields.toeplitzLower g d) i j)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hT : ∀ (a : ℕ → K) (x y : Fin d),
      Shields.toeplitzLower a (c + d) (blockEmb c d x) (blockEmb c d y) =
        Shields.toeplitzLower a d x y := by
    intro a x y
    rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
    simp only [blockEmb]
    by_cases h : y.val ≤ x.val
    · have h' : c + y.val ≤ c + x.val := by omega
      simp only [h, h', ite_true]
      congr 1
      omega
    · have h' : ¬ c + y.val ≤ c + x.val := by omega
      simp [h, h']
  have hG : ∀ l : Fin (c + d), l.val < c →
      Shields.toeplitzLower g (c + d) l (blockEmb c d j) = 0 := by
    intro l hl
    rw [Shields.toeplitzLower_apply, ite_eq_right]
    simp only [blockEmb]
    omega
  have hP : ∀ k : Fin (c + d), k.val < c → ∀ y : Fin d, P k (blockEmb c d y) = 0 :=
    fun k hk y => hcut k _ hk (by simp [blockEmb])
  rw [sum_block (c := c) (d := d) _ (fun l hl => by rw [hG l hl, mul_zero])]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [hT g y j, Matrix.mul_apply, Matrix.mul_apply,
    sum_block (c := c) (d := d) _ (fun k hk => by rw [hP k hk y, mul_zero])]
  simp only [hT, Matrix.submatrix_apply]

end BlockGauge

end SkewRestorationBash
