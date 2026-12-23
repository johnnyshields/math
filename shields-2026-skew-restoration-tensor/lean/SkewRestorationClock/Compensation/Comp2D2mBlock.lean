/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2D2mBlock.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.Cut
import SkewRestorationClock.Domino.RegisterRank

/-!
# The first `μ` sites of a cut square

For a lower triangular `M` and a padded inverse `L` on `(C, I)` with a cut after `μ - 1` (no entry
`L c b` with `c < μ ≤ b`), the leading `μ × μ` block of `L` is a padded inverse of the leading block
of `M` on the selections inside `[0, μ)`, and for lower triangular `A`, `B` the leading block of
`A L B` is the product of the leading blocks.

* `padded_block`: the block of a cut square;
* `block_mul`: the block of the gauge product.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- The leading block of a matrix. -/
def blk (μ : ℕ) (h : μ ≤ n) (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin μ) (Fin μ) K :=
  X.submatrix (Fin.castLE h) (Fin.castLE h)

/-- The selection restricted to the first `μ` sites. -/
def sel (μ : ℕ) (h : μ ≤ n) (C : Finset (Fin n)) : Finset (Fin μ) :=
  Finset.univ.filter fun a => Fin.castLE h a ∈ C

theorem mem_sel {μ : ℕ} (h : μ ≤ n) {C : Finset (Fin n)} {a : Fin μ} :
    a ∈ sel μ h C ↔ Fin.castLE h a ∈ C := by simp [sel]

theorem padded_block {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    (hL : IsPaddedInverse M L C I) (hM : ∀ i c : Fin n, i < c → M i c = 0) {μ : ℕ} (h : μ ≤ n)
    (hcut : ∀ c b : Fin n, (c : ℕ) < μ → μ ≤ (b : ℕ) → L c b = 0) :
    IsPaddedInverse (blk μ h M) (blk μ h L) (sel μ h C) (sel μ h I) := by
  classical
  have hsum : ∀ (S : Finset (Fin n)) (f : Fin n → K), (∀ x ∈ S, μ ≤ (x : ℕ) → f x = 0) →
      ∑ x ∈ S, f x = ∑ a ∈ sel μ h S, f (Fin.castLE h a) := by
    intro S f hf
    rw [← Finset.sum_image (f := f) (g := Fin.castLE h) (fun a _ b _ hab => Fin.castLE_injective h hab)]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact (mem_sel h).1 ha
    · intro x hx hxn
      apply hf x hx
      by_contra hlt
      push_neg at hlt
      apply hxn
      exact Finset.mem_image.2 ⟨⟨x, hlt⟩, (mem_sel h).2 (by simpa using hx), rfl⟩
  refine ⟨fun c hc i => ?_, fun c i hi => ?_, fun c hc c' hc' => ?_, fun i hi i' hi' => ?_⟩
  · exact hL.row_eq_zero _ (fun h' => hc ((mem_sel h).2 h')) _
  · exact hL.col_eq_zero _ _ (fun h' => hi ((mem_sel h).2 h'))
  · have := hL.left (Fin.castLE h c) ((mem_sel h).1 hc) (Fin.castLE h c') ((mem_sel h).1 hc')
    rw [hsum I _ (fun x _ hx => by rw [hcut _ _ c.2 hx, zero_mul])] at this
    simpa [blk, Fin.castLE_inj] using this
  · have := hL.right (Fin.castLE h i) ((mem_sel h).1 hi) (Fin.castLE h i') ((mem_sel h).1 hi')
    rw [hsum C _ (fun x _ hx => by rw [hM _ _ (by simp [Fin.lt_def]; omega), zero_mul])] at this
    simpa [blk, Fin.castLE_inj] using this

theorem sum_castLE {μ : ℕ} (h : μ ≤ n) (f : Fin n → K) (hf : ∀ x : Fin n, μ ≤ (x : ℕ) → f x = 0) :
    ∑ x, f x = ∑ x : Fin μ, f (Fin.castLE h x) := by
  rw [← Finset.sum_image (f := f) (g := Fin.castLE h) (fun a _ b _ hab => Fin.castLE_injective h hab)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hxn => hf x ?_
  by_contra hlt
  push_neg at hlt
  exact hxn (Finset.mem_image.2 ⟨⟨x, hlt⟩, Finset.mem_univ _, rfl⟩)

theorem block_mul {A L B : Matrix (Fin n) (Fin n) K} (hA : ∀ a c : Fin n, a < c → A a c = 0)
    {μ : ℕ} (h : μ ≤ n)
    (hcut : ∀ c b : Fin n, (c : ℕ) < μ → μ ≤ (b : ℕ) → L c b = 0) :
    blk μ h (A * L * B) = blk μ h A * blk μ h L * blk μ h B := by
  ext a b
  simp only [blk, Matrix.submatrix_apply, Matrix.mul_apply]
  have hin : ∀ d : Fin n, ∑ c, A (Fin.castLE h a) c * L c d =
      ∑ c : Fin μ, A (Fin.castLE h a) (Fin.castLE h c) * L (Fin.castLE h c) d := fun d =>
    sum_castLE h (fun c => A (Fin.castLE h a) c * L c d) (fun x hx => by
      rw [hA _ _ (by simp [Fin.lt_def]; omega), zero_mul])
  simp only [hin]
  exact sum_castLE h (fun d => (∑ c : Fin μ, A (Fin.castLE h a) (Fin.castLE h c) * L (Fin.castLE h c) d) *
      B d (Fin.castLE h b)) (fun x hx => by
    rw [Finset.sum_eq_zero (fun c _ => by rw [hcut _ _ c.2 hx, mul_zero]), zero_mul])

end SkewRestorationClock.Compensation
