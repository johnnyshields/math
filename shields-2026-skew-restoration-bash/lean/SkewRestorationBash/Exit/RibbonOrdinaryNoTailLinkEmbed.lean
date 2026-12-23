/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkJacobi
import SkewRestorationBash.LiveCapAssembly

/-!
# Entries of the embedded negative inverse

The embedded negative inverse of a flag board has entry \(-B_{ji}\) at the pair of coordinates
of its column flag \(j\) and row flag \(i\), and zero elsewhere.  Restricting the flag lists
to the complement of one column and one row is the same as extending the inverse by zero.
-/

open scoped Matrix

namespace SkewRestorationBash

section Embed

variable {ι I C K : Type*} [DecidableEq ι] [Fintype ι] [Fintype I] [Fintype C] [CommRing K]
  [DecidableEq I] [DecidableEq C]

/-- The entry formula for the embedded negative inverse. -/
theorem embed_apply (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) (a b : ι) :
    embeddedNegativeInverse rows cols B a b =
      -∑ j, ∑ i, (if cols j = a then (if rows i = b then B j i else 0) else 0) := by
  change (-(((1 : Matrix ι ι K).submatrix cols id)ᵀ * B *
    ((1 : Matrix ι ι K).submatrix rows id))) a b = _
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id, Matrix.one_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp_all

/-- The entry at a column flag and a row flag. -/
theorem embed_apply_flags (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) (j : C) (i : I) :
    embeddedNegativeInverse rows cols B (cols j) (rows i) = -B j i := by
  rw [embed_apply]
  congr 1
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [rows.injective.ne hi']
    · simp
  · intro j' _ hj'
    simp [cols.injective.ne hj']
  · simp

/-- Off the column flags the entry vanishes. -/
theorem embed_apply_not_col (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) {a : ι}
    (h : a ∉ Set.range cols) (b : ι) : embeddedNegativeInverse rows cols B a b = 0 := by
  rw [embed_apply]
  have : ∀ j, cols j ≠ a := fun j hj => h ⟨j, hj⟩
  simp [this]

/-- Off the row flags the entry vanishes. -/
theorem embed_apply_not_row (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) (a : ι) {b : ι}
    (h : b ∉ Set.range rows) : embeddedNegativeInverse rows cols B a b = 0 := by
  rw [embed_apply]
  have : ∀ i, rows i ≠ b := fun i hi => h ⟨i, hi⟩
  simp [this]

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- The row flags with one flag removed. -/
def rowsWithout (rows : s ↪ ι) (top : s) : {i // i ≠ top} ↪ ι :=
  (Function.Embedding.subtype _).trans rows

/-- The column flags with one flag removed. -/
def colsWithout (cols : s ↪ ι) (bot : s) : {j // j ≠ bot} ↪ ι :=
  (Function.Embedding.subtype _).trans cols

/-- The extension of a matrix on the deleted index sets by zero. -/
def extendZero (top bot : s) (N : Matrix {j // j ≠ bot} {i // i ≠ top} K) : Matrix s s K :=
  Matrix.of fun j i => if h : j ≠ bot ∧ i ≠ top then N ⟨j, h.1⟩ ⟨i, h.2⟩ else 0

/-- Restricting the flag lists is extension by zero. -/
theorem embed_extendZero (rows cols : s ↪ ι) (top bot : s)
    (N : Matrix {j // j ≠ bot} {i // i ≠ top} K) :
    embeddedNegativeInverse (rowsWithout rows top) (colsWithout cols bot) N =
      embeddedNegativeInverse rows cols (extendZero top bot N) := by
  ext a b
  by_cases ha : a ∈ Set.range cols
  · by_cases hb : b ∈ Set.range rows
    · obtain ⟨j, rfl⟩ := ha
      obtain ⟨i, rfl⟩ := hb
      rw [embed_apply_flags]
      by_cases hj : j = bot
      · subst hj
        rw [embed_apply_not_col]
        · simp [extendZero]
        · rintro ⟨j', hj'⟩
          exact j'.2 (cols.injective hj')
      · by_cases hi : i = top
        · subst hi
          rw [embed_apply_not_row]
          · simp [extendZero]
          · rintro ⟨i', hi'⟩
            exact i'.2 (rows.injective hi')
        · have := embed_apply_flags (rowsWithout rows top) (colsWithout cols bot) N ⟨j, hj⟩ ⟨i, hi⟩
          rw [show colsWithout cols bot ⟨j, hj⟩ = cols j from rfl,
            show rowsWithout rows top ⟨i, hi⟩ = rows i from rfl] at this
          rw [this]
          simp [extendZero, hj, hi]
    · rw [embed_apply_not_row rows cols _ a hb,
        embed_apply_not_row (rowsWithout rows top) (colsWithout cols bot) N a
          (fun ⟨i', hi'⟩ => hb ⟨i'.1, hi'⟩)]
  · rw [embed_apply_not_col rows cols _ ha,
      embed_apply_not_col (rowsWithout rows top) (colsWithout cols bot) N
        (fun ⟨j', hj'⟩ => ha ⟨j'.1, hj'⟩)]

/-- The embedded negative inverse is additive. -/
theorem embed_add (rows : I ↪ ι) (cols : C ↪ ι) (B B' : Matrix C I K) :
    embeddedNegativeInverse rows cols (B + B') =
      embeddedNegativeInverse rows cols B + embeddedNegativeInverse rows cols B' := by
  simp only [embeddedNegativeInverse, Matrix.mul_add, Matrix.add_mul, neg_add]

/-- The embedded negative inverse commutes with scalars. -/
theorem embed_smul (rows : I ↪ ι) (cols : C ↪ ι) (x : K) (B : Matrix C I K) :
    embeddedNegativeInverse rows cols (x • B) = x • embeddedNegativeInverse rows cols B := by
  simp only [embeddedNegativeInverse, Matrix.mul_smul, Matrix.smul_mul, smul_neg]

end Embed

end SkewRestorationBash
