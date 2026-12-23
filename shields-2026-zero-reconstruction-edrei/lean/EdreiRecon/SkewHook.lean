/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.SchurBridge
import EdreiRecon.HausdorffToeplitz
import EdreiRecon.Transfer

/-!
# The skew-hook estimate of `thm:transfer`

`thm:transfer` says the exterior transfer block `K̂_{n,k}` is oscillatory on a strict rank-`k`
stratum with `k < R`.  `Transfer` proves the first two Gantmacher--Krein hypotheses, total
nonnegativity and nonsingularity, and reduces the third -- positivity on the first sub- and
super-diagonals -- to strict positivity of the minors of the window obtained by deleting one row
and one column at adjacent index pairs (`oscillatoryCriterion_transferBlock_of_minors`, `hhook`).
That estimate is what this file works on.

## What the minor is

`symbolWindow d k n` is `[d_{k+i-j}]`, the transposed Toeplitz block, so deleting row `v` and
column `k+u` leaves the **skew test of the staircase `((k+1)^{k+u}, k^{s-k-u})` against the single
column `(1^v)`** (`det_submatrix_symbolWindow_succAbove`).  The deleted column fixes the staircase
and the deleted row fixes the column shape.  Being a single column, the skew shape needs Pieri and
not Littlewood--Richardson.

## Pieri against a single column, proved

`SchurBridge` records that passing from skew shapes back to straight ones is the
Littlewood--Richardson expansion, and that Mathlib carries no such coefficients.  For a single
column the expansion is available without them, and `skewJacobiTrudi_colShape_eq_sum` proves it:
the skew test of `lam` against `(1^c)` is the sum of the straight tests of the shapes obtained by
deleting a vertical strip of size `c`.

The proof is one polynomial read two ways.  The straight test of `lam` for the coefficient
sequence of `f(t)(1 + w t)` -- adding one odd variable -- expands by row multilinearity over the
ways of deleting a box from each of a set of rows (`jacobiTrudi_shiftAdd_rows`), and by column
multilinearity over the ways of shifting a set of columns (`jacobiTrudi_shiftAdd_cols`).  The
column expansion collapses: a shifted set that is not an initial segment leaves two columns of the
determinant equal, so only one term of each cardinality survives
(`sum_powersetCard_skewJacobiTrudi`).  Comparing coefficients of `w^c` over `R[X]` matches the two.
The terms of the row expansion whose shape is not a partition vanish the same way, two rows
coinciding, so no partition-hood side condition is needed.

## A consequence beyond `thm:transfer`

The same Pieri identity settles `lem:app-skew-Schur`'s missing direction for a single column:
`skewJacobiTrudi_colShape_nonneg` deduces nonnegativity of a single-column skew test from total
nonnegativity alone, which `SchurBridge.toeplitzMinorOn_nonneg_of_skew` had to assume for every
skew shape.  The general shape still needs Littlewood--Richardson.

## What the estimate reduces to

`oscillatoryCriterion_transferBlock_of_windowShapes` proves the oscillation criterion from
positivity of the `k + 2` straight tests of the staircases `((k+1)^j, k^{s-j})` with `j ≤ k + 1`.
The witness for the pair `(u, v)` is the staircase at `j = k + u - v`, obtained by deleting the
bottom `v` rows of the `(k+1)`-run, and every other term of the Pieri expansion is nonnegative
because the straight test of a partition is a minor of a totally nonnegative Toeplitz array.

Adjacency of the index pair is exactly what makes this work: it gives `v ≤ k + u`, which keeps the
witness a partition, and it bounds `k + u - v` by `k + 1`.  Both bounds are sharp -- a pair past
`k + u - v = k + 1` has a vanishing minor even on a strict stratum, and at `k = R` an adjacent pair
vanishes too.  `scripts/check_skew_hook.py` carries the shape identity, the two expansions, the
witness, and those two boundary cases.

## What stays open

Positivity of the `k + 2` staircases.  With shape monotonicity of strict positivity -- `ν ⊆ λ` and
a positive test at `λ` giving a positive test at `ν` -- the whole family follows from its largest
member, `((k+1)^{k+1}, k^{s-k-1})` (`forall_windowShape_pos_of_shapeMonotone`).  `ShapeMonotone` is
stated here as a hypothesis and **proved** in `ShapeMonotone`, which then also closes the
oscillation claim outright whenever the rectangle `((k+1)^s)` has a positive test.  That rectangle
is not always available -- `Δ_{s,k+1}` vanishes inside the theorem's scope, at `k = 1` for a symbol
with one numerator and two denominator factors -- and the stratum it misses is `k = a < b` at sizes
`s > b`, which stays with the hook law.

Nothing downstream consumes oscillation: `Transfer.charpoly_roots_pos` and
`logistic_mem_Ioo_of_charpoly_root` get the paper's conclusion from total nonnegativity and
nonsingularity alone.

Sorry-free.
-/

open Finset
open scoped Matrix

namespace EdreiRecon

variable {R : Type*} [CommRing R]

/-! ## Two-term expansions of a determinant -/

section Expansion

variable {p : ℕ}

/-- The indicator bijection between subsets and Boolean-valued functions. -/
private def boolArrowEquivFinset : (Fin p → Bool) ≃ Finset (Fin p) where
  toFun r := Finset.univ.filter fun i => r i = true
  invFun s := fun i => decide (i ∈ s)
  left_inv r := by funext i; simp
  right_inv s := by ext i; simp

@[simp] private theorem mem_boolArrowEquivFinset {r : Fin p → Bool} {i : Fin p} :
    i ∈ boolArrowEquivFinset r ↔ r i = true := by
  simp [boolArrowEquivFinset]

/-- The determinant is multilinear in the rows, so a determinant whose rows are two-term sums
expands over the `2 ^ p` choices of summand. -/
private theorem det_eq_sum_bool (h : Fin p → Bool → (Fin p → R)) :
    (Matrix.of fun i => ∑ b : Bool, h i b).det
      = ∑ r : Fin p → Bool, (Matrix.of fun i => h i (r i)).det :=
  (Matrix.detRowAlternating (R := R) (n := Fin p)).toMultilinearMap.map_sum h

/-- Scaling a chosen set of rows by `w` multiplies the determinant by `w ^ |s|`. -/
theorem det_rowScale (s : Finset (Fin p)) (w : R) (M : Matrix (Fin p) (Fin p) R) :
    (Matrix.of fun i j => if i ∈ s then w * M i j else M i j).det = w ^ s.card * M.det := by
  classical
  have hfac : (Matrix.of fun i j => if i ∈ s then w * M i j else M i j)
      = Matrix.diagonal (fun i => if i ∈ s then w else 1) * M := by
    ext i j
    by_cases hi : i ∈ s <;> simp [Matrix.diagonal_mul, hi]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

/-- **The two-term row expansion of a determinant.**  A determinant each of whose rows is a sum
`A i + w • B i` expands over the `2 ^ p` ways of choosing, in each row, which summand to take;
the choice is recorded as the set of rows where the second summand is taken. -/
theorem det_add_smul_rows (w : R) (A B : Matrix (Fin p) (Fin p) R) :
    (Matrix.of fun i j => A i j + w * B i j).det
      = ∑ T : Finset (Fin p),
          w ^ T.card * (Matrix.of fun i j => if i ∈ T then B i j else A i j).det := by
  classical
  have hsplit : (Matrix.of fun i j => A i j + w * B i j)
      = Matrix.of fun i =>
          ∑ b : Bool, (fun j => if b = true then w * B i j else A i j) := by
    ext i j
    simp [add_comm]
  have hterm : ∀ r : Fin p → Bool,
      (Matrix.of fun i => (fun j => if r i = true then w * B i j else A i j)).det
        = w ^ (boolArrowEquivFinset r).card *
          (Matrix.of fun i j => if i ∈ boolArrowEquivFinset r then B i j else A i j).det := by
    intro r
    rw [show (Matrix.of fun i => (fun j => if r i = true then w * B i j else A i j))
        = (Matrix.of fun i j => if i ∈ boolArrowEquivFinset r then
              w * ((Matrix.of fun i j =>
                if i ∈ boolArrowEquivFinset r then B i j else A i j) i j)
            else ((Matrix.of fun i j =>
                if i ∈ boolArrowEquivFinset r then B i j else A i j) i j))
        from by ext i j; by_cases hi : r i = true <;> simp [hi]]
    exact det_rowScale _ _ _
  rw [hsplit, det_eq_sum_bool]
  refine (Finset.sum_congr rfl fun r _ => hterm r).trans ?_
  exact Fintype.sum_equiv boolArrowEquivFinset _ _ fun _ => rfl

/-- **The two-term column expansion**, the transpose of `det_add_smul_rows`. -/
theorem det_add_smul_cols (w : R) (A B : Matrix (Fin p) (Fin p) R) :
    (Matrix.of fun i j => A i j + w * B i j).det
      = ∑ T : Finset (Fin p),
          w ^ T.card * (Matrix.of fun i j => if j ∈ T then B i j else A i j).det := by
  classical
  rw [← Matrix.det_transpose (Matrix.of fun i j => A i j + w * B i j)]
  have htr : (Matrix.of fun i j => A i j + w * B i j)ᵀ
      = Matrix.of fun i j => Aᵀ i j + w * Bᵀ i j := by
    ext i j; simp [Matrix.transpose_apply]
  rw [htr, det_add_smul_rows]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Matrix.det_transpose (Matrix.of fun i j => if j ∈ T then B i j else A i j)]
  congr 2

end Expansion

/-! ## The two expansions of a straight test after adding one odd variable -/

section Branching

/-- The coefficient sequence of `f(t)(1 + w t)`. -/
def shiftAdd (w : R) (d : ℤ → R) : ℤ → R := fun m => d m + w * d (m - 1)

/-- The single-column shape `(1^c)`, presented on `Fin p`. -/
def colShape (p c : ℕ) : Fin p → ℤ := fun j => if (j : ℕ) < c then 1 else 0

/-- `lam` with one box removed from each row in `T`.  A term of the row expansion below is the
straight test at `rowDrop lam T`, and it vanishes unless `lam / rowDrop lam T` is a vertical
strip -- two rows of the determinant coincide otherwise. -/
def rowDrop {p : ℕ} (lam : Fin p → ℤ) (T : Finset (Fin p)) : Fin p → ℤ :=
  fun i => lam i - if i ∈ T then 1 else 0

/-- The Jacobi--Trudi matrix, named so that the expansions above can be applied to it. -/
private def jtMat (d : ℤ → R) {p : ℕ} (lam : Fin p → ℤ) : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i j => d (lam i - (i : ℕ) + (j : ℕ))

private theorem jacobiTrudi_eq_det (d : ℤ → R) {p : ℕ} (lam : Fin p → ℤ) :
    jacobiTrudi d lam = (jtMat d lam).det := rfl

private theorem jtMat_split (w : R) (d : ℤ → R) {p : ℕ} (lam : Fin p → ℤ) :
    jacobiTrudi (shiftAdd w d) lam
      = (Matrix.of fun i j =>
          jtMat d lam i j + w * jtMat d (fun i => lam i - 1) i j).det := by
  rw [jacobiTrudi_eq_det]
  congr 1
  ext i j
  simp only [jtMat, Matrix.of_apply, shiftAdd]
  congr 2
  ring

/-- **The row expansion.**  Adding one odd variable expands the straight test over the ways of
deleting a box from each of a set of rows. -/
theorem jacobiTrudi_shiftAdd_rows (w : R) (d : ℤ → R) {p : ℕ} (lam : Fin p → ℤ) :
    jacobiTrudi (shiftAdd w d) lam
      = ∑ T : Finset (Fin p), w ^ T.card * jacobiTrudi d (rowDrop lam T) := by
  classical
  rw [jtMat_split, det_add_smul_rows]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 2
  ext i j
  by_cases hi : i ∈ T <;> simp [jtMat, rowDrop, hi]

/-- **The column expansion.**  The same polynomial, expanded over the ways of shifting a set of
columns, and each term is the skew test against the indicator of that set. -/
theorem jacobiTrudi_shiftAdd_cols (w : R) (d : ℤ → R) {p : ℕ} (lam : Fin p → ℤ) :
    jacobiTrudi (shiftAdd w d) lam
      = ∑ T : Finset (Fin p),
          w ^ T.card * skewJacobiTrudi d lam (fun j => if j ∈ T then 1 else 0) := by
  classical
  rw [jtMat_split, det_add_smul_cols]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 2
  ext i j
  by_cases hj : j ∈ T <;> simp only [jtMat, Matrix.of_apply, hj, ite_true, ite_false]
  congr 1
  ring

/-! ### The column expansion collapses onto the initial segments

A term of the column expansion vanishes unless the shifted set of columns is an initial segment:
if column `j` is unshifted and column `j+1` is shifted, the two coincide.  There is exactly one
initial segment of each cardinality, so the surviving terms are indexed by `c` alone. -/

/-- The number of indices below `c`. -/
private theorem card_initial (p c : ℕ) :
    (Finset.univ.filter fun j : Fin p => (j : ℕ) < c).card = min c p := by
  classical
  rw [← Finset.card_map Fin.valEmbedding]
  have h : (Finset.univ.filter fun j : Fin p => (j : ℕ) < c).map Fin.valEmbedding
      = Finset.range (min c p) := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, j.isLt⟩
    · rintro ⟨hc, hp⟩
      exact ⟨⟨m, hp⟩, hc, rfl⟩
  rw [h, Finset.card_range]

/-- A set of the right cardinality that is not the initial segment has a **gap**: a missing index
immediately below a present one. -/
private theorem exists_gap {p c : ℕ} (T : Finset (Fin p)) (hcard : T.card = c)
    (hne : T ≠ Finset.univ.filter fun j : Fin p => (j : ℕ) < c) :
    ∃ (j : Fin p) (hj : (j : ℕ) + 1 < p),
      j ∉ T ∧ (⟨(j : ℕ) + 1, hj⟩ : Fin p) ∈ T := by
  classical
  have hcp : c ≤ p := by
    rw [← hcard]
    simpa using Finset.card_le_univ T
  by_cases hsub : ∀ j ∈ T, (j : ℕ) < c
  · refine absurd (Finset.eq_of_subset_of_card_le ?_ ?_) hne
    · exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsub j hj⟩
    · rw [card_initial, hcard, min_eq_left hcp]
  · push Not at hsub
    obtain ⟨j₀, hj₀T, hj₀c⟩ := hsub
    have hVne : ((Finset.Iic j₀).filter fun i => i ∉ T).Nonempty := by
      rw [Finset.filter_nonempty_iff]
      by_contra h
      push Not at h
      have hle := Finset.card_le_card (fun i hi => h i hi)
      rw [Fin.card_Iic, hcard] at hle
      omega
    set V := (Finset.Iic j₀).filter fun i => i ∉ T with hVdef
    have hi₀V : V.max' hVne ∈ V := V.max'_mem hVne
    have hi₀le : V.max' hVne ≤ j₀ := Finset.mem_Iic.mp (Finset.mem_filter.mp hi₀V).1
    have hi₀T : V.max' hVne ∉ T := (Finset.mem_filter.mp hi₀V).2
    have hlt : ((V.max' hVne : Fin p) : ℕ) < (j₀ : ℕ) := by
      rcases lt_or_eq_of_le hi₀le with h | h
      · exact h
      · exact absurd (h ▸ hj₀T) hi₀T
    have hsucc : ((V.max' hVne : Fin p) : ℕ) + 1 < p := lt_of_le_of_lt hlt j₀.isLt
    refine ⟨V.max' hVne, hsucc, hi₀T, ?_⟩
    by_contra hnot
    have hmem : (⟨((V.max' hVne : Fin p) : ℕ) + 1, hsucc⟩ : Fin p) ∈ V :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by exact hlt), hnot⟩
    have := V.le_max' _ hmem
    exact absurd this (by simp [Fin.le_def])

/-- A skew test with a gap in its shifted column set vanishes: the two columns coincide. -/
private theorem skewJacobiTrudi_eq_zero_of_gap {p : ℕ} (d : ℤ → R) (lam nu : Fin p → ℤ)
    {j : Fin p} {hj : (j : ℕ) + 1 < p} (h0 : nu j = 0)
    (h1 : nu (⟨(j : ℕ) + 1, hj⟩ : Fin p) = 1) : skewJacobiTrudi d lam nu = 0 := by
  refine Matrix.det_zero_of_column_eq (i := j) (j := ⟨(j : ℕ) + 1, hj⟩) ?_ ?_
  · intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  · intro i
    simp only [Matrix.of_apply, h0, h1]
    congr 1
    push_cast
    ring

/-- **The column expansion has one surviving term per cardinality.**  The initial segment of size
`c` is the only set of that size whose term does not vanish. -/
theorem sum_powersetCard_skewJacobiTrudi {p c : ℕ} (hc : c ≤ p) (d : ℤ → R)
    (lam : Fin p → ℤ) :
    ∑ T ∈ Finset.powersetCard c (Finset.univ : Finset (Fin p)),
        skewJacobiTrudi d lam (fun j => if j ∈ T then 1 else 0)
      = skewJacobiTrudi d lam (colShape p c) := by
  classical
  have hSmem : (Finset.univ.filter fun j : Fin p => (j : ℕ) < c)
      ∈ Finset.powersetCard c (Finset.univ : Finset (Fin p)) := by
    rw [Finset.mem_powersetCard_univ, card_initial, min_eq_left hc]
  rw [Finset.sum_eq_single_of_mem _ hSmem ?_]
  · congr 1
    funext j
    by_cases hj : (j : ℕ) < c <;> simp [colShape, hj]
  · intro T hT hTne
    obtain ⟨j, hj, hjT, hjT'⟩ :=
      exists_gap T (Finset.mem_powersetCard_univ.mp hT) hTne
    exact skewJacobiTrudi_eq_zero_of_gap d lam _ (j := j) (hj := hj)
      (by simp [hjT]) (by simp [hjT'])

/-! ### Pieri for a single column, proved -/

private theorem jacobiTrudi_map {S : Type*} [CommRing S] (φ : R →+* S) (d : ℤ → R)
    {p : ℕ} (lam : Fin p → ℤ) :
    jacobiTrudi (fun m => φ (d m)) lam = φ (jacobiTrudi d lam) := by
  unfold jacobiTrudi
  rw [RingHom.map_det]
  congr 1

private theorem skewJacobiTrudi_map {S : Type*} [CommRing S] (φ : R →+* S) (d : ℤ → R)
    {p : ℕ} (lam nu : Fin p → ℤ) :
    skewJacobiTrudi (fun m => φ (d m)) lam nu = φ (skewJacobiTrudi d lam nu) := by
  unfold skewJacobiTrudi
  rw [RingHom.map_det]
  congr 1

private theorem coeff_sum_pow_card (c : ℕ) {p : ℕ} (a : Finset (Fin p) → R) :
    (∑ T : Finset (Fin p),
        (Polynomial.X : Polynomial R) ^ T.card * Polynomial.C (a T)).coeff c
      = ∑ T ∈ Finset.powersetCard c (Finset.univ : Finset (Fin p)), a T := by
  classical
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ T : Finset (Fin p),
      ((Polynomial.X : Polynomial R) ^ T.card * Polynomial.C (a T)).coeff c
        = if T.card = c then a T else 0 := by
    intro T
    rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
  rw [Finset.sum_congr rfl fun T _ => hterm T, ← Finset.sum_filter]
  congr 1
  ext T
  simp

/-- **Pieri against a single column, at the level of determinants.**  The skew test of `lam`
against the one-column shape `(1^c)` is the sum of the straight tests of the shapes obtained by
deleting a vertical strip of size `c` from `lam` -- the terms whose shape is not a partition
vanish on their own, two rows of the determinant coinciding.

No Littlewood--Richardson coefficient enters: `mu` being a single column, the expansion is the
comparison of the row and column expansions of one polynomial, the straight test of `lam` for
the sequence of `f(t)(1 + w t)`. -/
theorem skewJacobiTrudi_colShape_eq_sum {p c : ℕ} (hc : c ≤ p) (d : ℤ → R)
    (lam : Fin p → ℤ) :
    skewJacobiTrudi d lam (colShape p c)
      = ∑ T ∈ Finset.powersetCard c (Finset.univ : Finset (Fin p)),
          jacobiTrudi d (rowDrop lam T) := by
  classical
  set D : ℤ → Polynomial R := fun m => Polynomial.C (d m) with hD
  have hrows := jacobiTrudi_shiftAdd_rows (Polynomial.X : Polynomial R) D lam
  have hcols := jacobiTrudi_shiftAdd_cols (Polynomial.X : Polynomial R) D lam
  have hcoeffRow : (jacobiTrudi (shiftAdd (Polynomial.X : Polynomial R) D) lam).coeff c
      = ∑ T ∈ Finset.powersetCard c (Finset.univ : Finset (Fin p)),
          jacobiTrudi d (rowDrop lam T) := by
    rw [hrows]
    rw [show (fun T : Finset (Fin p) =>
          (Polynomial.X : Polynomial R) ^ T.card * jacobiTrudi D (rowDrop lam T))
        = fun T : Finset (Fin p) => (Polynomial.X : Polynomial R) ^ T.card *
            Polynomial.C (jacobiTrudi d (rowDrop lam T)) from ?_]
    · exact coeff_sum_pow_card c _
    · funext T
      rw [hD, jacobiTrudi_map (Polynomial.C : R →+* Polynomial R)]
  have hcoeffCol : (jacobiTrudi (shiftAdd (Polynomial.X : Polynomial R) D) lam).coeff c
      = skewJacobiTrudi d lam (colShape p c) := by
    rw [hcols]
    rw [show (fun T : Finset (Fin p) => (Polynomial.X : Polynomial R) ^ T.card *
          skewJacobiTrudi D lam (fun j => if j ∈ T then 1 else 0))
        = fun T : Finset (Fin p) => (Polynomial.X : Polynomial R) ^ T.card *
            Polynomial.C (skewJacobiTrudi d lam (fun j => if j ∈ T then 1 else 0)) from ?_]
    · rw [coeff_sum_pow_card c _, sum_powersetCard_skewJacobiTrudi hc]
    · funext T
      rw [hD, skewJacobiTrudi_map (Polynomial.C : R →+* Polynomial R)]
  rw [← hcoeffCol, hcoeffRow]

end Branching

/-! ## The deleted minors of the transfer block -/

section Window

/-- The staircase `((k+1)^j, k^{s-j})`.  At `j = 0` it is the rectangle `(k^s)` and at `j = s`
the rectangle `((k+1)^s)`; the family in between is what the deleted minors need. -/
def windowShape (s k j : ℕ) : Fin s → ℤ :=
  fun a => if (a : ℕ) < j then (k : ℤ) + 1 else (k : ℤ)

@[simp] theorem windowShape_zero (s k : ℕ) : windowShape s k 0 = fun _ => (k : ℤ) := by
  funext a; simp [windowShape]

/-- The staircase `((k+1)^j, k^{s-j})` over `ℕ`, so that it can be handed to a statement about
partitions. -/
def natWindowShape (s k j : ℕ) : Fin s → ℕ := fun a => if (a : ℕ) < j then k + 1 else k

theorem windowShape_eq_natWindowShape (s k j : ℕ) :
    windowShape s k j = fun a => ((natWindowShape s k j a : ℕ) : ℤ) := by
  funext a
  simp only [windowShape, natWindowShape]
  split <;> push_cast <;> ring

theorem antitone_natWindowShape (s k j : ℕ) : Antitone (natWindowShape s k j) := by
  intro a b hab
  simp only [natWindowShape]
  have : (a : ℕ) ≤ (b : ℕ) := hab
  split <;> split <;> omega

/-- The bottom rectangle of the family is the Toeplitz minor `Δ_{s,k}`. -/
theorem jacobiTrudi_windowShape_zero (d : ℤ → R) (s k : ℕ) :
    jacobiTrudi d (windowShape s k 0) = toeplitzMinor d s (k : ℤ) := by
  rw [windowShape_zero, jacobiTrudi_const]

/-- The window as a coefficient of the extended sequence: `symbolWindow` is `[d_{k+i-j}]`, the
transpose of the paper's `T_{n,k}`, and the `if` in its definition is the padding of `extendZ`. -/
theorem symbolWindow_apply (d : ℕ → R) (k n : ℕ) (i j : Fin n) :
    symbolWindow d k n i j = extendZ d ((k : ℤ) + (i : ℕ) - (j : ℕ)) := by
  rw [symbolWindow, Matrix.of_apply]
  by_cases h : k + (i : ℕ) < (j : ℕ)
  · rw [ite_eq_left h, extendZ_of_neg d (by omega)]
  · rw [ite_eq_right h, extendZ_of_nonneg d (by omega)]
    congr 1
    omega

/-- **The shape of a deleted minor of the window.**  Deleting row `v` and column `k+u` from
`symbolWindow d k (s+1)` leaves the skew test of the staircase `((k+1)^{k+u}, k^{s-k-u})`
against the single column `(1^v)`.

The two shapes are read off the two index sets: the deleted *column* fixes the staircase and the
deleted *row* fixes the column shape, the window being the transposed Toeplitz block. -/
theorem det_submatrix_symbolWindow_succAbove {k m s : ℕ} (hn : k + m = s + 1)
    (hm : m + k = s + 1) (d : ℕ → R) (u v : Fin m) :
    ((symbolWindow d k (s + 1)).submatrix (lowIdx hm v).succAbove
        (highIdx hn u).succAbove).det
      = skewJacobiTrudi (extendZ d) (windowShape s k (k + (u : ℕ))) (colShape s (v : ℕ)) := by
  rw [← Matrix.det_transpose]
  unfold skewJacobiTrudi
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.submatrix_apply, symbolWindow_apply, Matrix.of_apply]
  congr 1
  have hrow : (((lowIdx hm v).succAbove j : Fin (s + 1)) : ℕ)
      = (j : ℕ) + (if (v : ℕ) ≤ (j : ℕ) then 1 else 0) := by
    by_cases h : (j : ℕ) < (v : ℕ)
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
      simp [ite_eq_right (by omega : ¬ (v : ℕ) ≤ (j : ℕ))]
    · rw [Fin.succAbove_of_le_castSucc _ _
        (by simpa [Fin.le_def] using (by omega : (v : ℕ) ≤ (j : ℕ)))]
      simp [ite_eq_left (by omega : (v : ℕ) ≤ (j : ℕ))]
  have hcol : (((highIdx hn u).succAbove i : Fin (s + 1)) : ℕ)
      = (i : ℕ) + (if k + (u : ℕ) ≤ (i : ℕ) then 1 else 0) := by
    by_cases h : (i : ℕ) < k + (u : ℕ)
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
      simp [ite_eq_right (by omega : ¬ k + (u : ℕ) ≤ (i : ℕ))]
    · rw [Fin.succAbove_of_le_castSucc _ _
        (by simpa [Fin.le_def] using (by omega : k + (u : ℕ) ≤ (i : ℕ)))]
      simp [ite_eq_left (by omega : k + (u : ℕ) ≤ (i : ℕ))]
  rw [hrow, hcol]
  unfold windowShape colShape
  push_cast
  split_ifs <;> omega

/-- The witness set: the bottom `cp` rows of the `(k+1)`-run of `windowShape s k vp`. -/
def witnessSet (s vp cp : ℕ) : Finset (Fin s) :=
  Finset.univ.filter fun a => vp - cp ≤ (a : ℕ) ∧ (a : ℕ) < vp

theorem card_witnessSet {s vp cp : ℕ} (hcp : cp ≤ vp) (hvp : vp ≤ s) :
    (witnessSet s vp cp).card = cp := by
  classical
  rw [← Finset.card_map Fin.valEmbedding]
  have h : (witnessSet s vp cp).map Fin.valEmbedding = Finset.Ico (vp - cp) vp := by
    ext mm
    simp only [witnessSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨mm, by omega⟩, ⟨h1, h2⟩, rfl⟩
  rw [h, Nat.card_Ico]
  omega

/-- Deleting the witness strip from `windowShape s k vp` shortens the `(k+1)`-run by `cp`. -/
theorem rowDrop_windowShape_witnessSet {s k vp cp : ℕ} (hcp : cp ≤ vp) :
    rowDrop (windowShape s k vp) (witnessSet s vp cp) = windowShape s k (vp - cp) := by
  classical
  funext a
  simp only [rowDrop, windowShape, witnessSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : (a : ℕ) < vp - cp
  · rw [ite_eq_left (by omega : (a : ℕ) < vp), ite_eq_left h1,
      ite_eq_right (by omega : ¬ (vp - cp ≤ (a : ℕ) ∧ (a : ℕ) < vp))]
    ring
  · by_cases h2 : (a : ℕ) < vp
    · rw [ite_eq_left h2, ite_eq_right h1,
        ite_eq_left (by omega : (vp - cp ≤ (a : ℕ) ∧ (a : ℕ) < vp))]
      ring
    · rw [ite_eq_right h2, ite_eq_right h1,
        ite_eq_right (by omega : ¬ (vp - cp ≤ (a : ℕ) ∧ (a : ℕ) < vp))]
      ring

/-- A straight test whose shape rises by exactly one across a step vanishes: the two rows of the
determinant coincide.  This is what kills the terms of the Pieri expansion whose shape is not a
partition. -/
theorem jacobiTrudi_eq_zero_of_succ {p : ℕ} (d : ℤ → R) (lam : Fin (p + 1) → ℤ) {a : Fin p}
    (h : lam a.castSucc + 1 = lam a.succ) : jacobiTrudi d lam = 0 := by
  refine Matrix.det_zero_of_row_eq (i := a.castSucc) (j := a.succ)
    (ne_of_lt Fin.castSucc_lt_succ) ?_
  funext j
  simp only [Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
  congr 1
  omega

end Window

/-! ## `hhook`, from the staircase tests -/

section Hook

variable {d : ℕ → ℝ}

/-- **Every term of a single-column Pieri expansion is nonnegative.**  Either the dropped shape
is still a partition, and its straight test is a minor of a totally nonnegative Toeplitz array,
or it is not, and the test vanishes outright because two rows of the determinant coincide.

`hpos` keeps the drop inside `ℕ`; without it a row of the shape could go negative, where the
padding convention zeroes a row rather than giving a partition. -/
theorem jacobiTrudi_rowDrop_nonneg (hTN : IsTN (toeplitzMat (extendZ d))) {p : ℕ}
    (lam : Fin p → ℕ) (hanti : Antitone lam) (hpos : ∀ a, 1 ≤ lam a) (T : Finset (Fin p)) :
    0 ≤ jacobiTrudi (extendZ d) (rowDrop (fun a => (lam a : ℤ)) T) := by
  classical
  cases p with
  | zero => simp [jacobiTrudi]
  | succ q =>
    set g : Fin (q + 1) → ℕ := fun a => lam a - (if a ∈ T then 1 else 0) with hg
    have hcast : ∀ a, ((g a : ℕ) : ℤ) = rowDrop (fun a => (lam a : ℤ)) T a := by
      intro a
      have := hpos a
      simp only [hg, rowDrop]
      split_ifs <;> omega
    have hshape : rowDrop (fun a => (lam a : ℤ)) T = fun a => ((g a : ℕ) : ℤ) :=
      funext fun a => (hcast a).symm
    by_cases hant : Antitone g
    · rw [hshape]
      exact jacobiTrudi_nonneg_of_isTN hTN g hant
    · rw [Fin.antitone_iff_succ_le] at hant
      push Not at hant
      obtain ⟨i, hi⟩ := hant
      have hlam : lam i.succ ≤ lam i.castSucc :=
        hanti (by simp [Fin.le_def])
      have hbound : g i.succ ≤ g i.castSucc + 1 := by
        have h1 := hpos i.succ
        have h2 := hpos i.castSucc
        simp only [hg]
        split_ifs <;> omega
      have hzero : jacobiTrudi (extendZ d) (rowDrop (fun a => (lam a : ℤ)) T) = 0 := by
        refine jacobiTrudi_eq_zero_of_succ (a := i) (extendZ d) _ ?_
        rw [← hcast, ← hcast]
        have hEq : g i.succ = g i.castSucc + 1 := by omega
        rw [hEq]
        push_cast
        ring
      rw [hzero]

/-- **`lem:app-skew-Schur`'s missing direction, for a single column.**  `SchurBridge`'s
`toeplitzMinorOn_nonneg_of_skew` asks for nonnegativity of *every* skew test and records that
deducing it from the straight tests is the Littlewood--Richardson expansion, absent from
Mathlib.  When the removed shape is a single column, Pieri supplies it, and the straight tests
it needs are exactly the minors total nonnegativity already gives. -/
theorem skewJacobiTrudi_colShape_nonneg (hTN : IsTN (toeplitzMat (extendZ d))) {p c : ℕ}
    (hc : c ≤ p) (lam : Fin p → ℕ) (hanti : Antitone lam) (hpos : ∀ a, 1 ≤ lam a) :
    0 ≤ skewJacobiTrudi (extendZ d) (fun a => (lam a : ℤ)) (colShape p c) := by
  rw [skewJacobiTrudi_colShape_eq_sum hc]
  exact Finset.sum_nonneg fun T _ => jacobiTrudi_rowDrop_nonneg hTN lam hanti hpos T

/-- `windowShape` is a partition with every row at least `k`, so it feeds the two lemmas
above. -/
theorem jacobiTrudi_rowDrop_windowShape_nonneg (hTN : IsTN (toeplitzMat (extendZ d)))
    {k : ℕ} (hk : 1 ≤ k) (s vp : ℕ) (T : Finset (Fin s)) :
    0 ≤ jacobiTrudi (extendZ d) (rowDrop (windowShape s k vp) T) := by
  rw [windowShape_eq_natWindowShape]
  exact jacobiTrudi_rowDrop_nonneg hTN _ (antitone_natWindowShape s k vp)
    (fun a => by simp only [natWindowShape]; split <;> omega) T

/-- **The skew-hook estimate, from the staircase tests.**  A deleted minor of the window is
strictly positive as soon as the straight test of its witness staircase is: the Pieri expansion
has that staircase as one term and every other term is nonnegative. -/
theorem skewJacobiTrudi_windowShape_pos (hTN : IsTN (toeplitzMat (extendZ d)))
    {k s vp cp : ℕ} (hk : 1 ≤ k) (hcp : cp ≤ vp) (hvp : vp ≤ s)
    (hwit : 0 < jacobiTrudi (extendZ d) (windowShape s k (vp - cp))) :
    0 < skewJacobiTrudi (extendZ d) (windowShape s k vp) (colShape s cp) := by
  classical
  rw [skewJacobiTrudi_colShape_eq_sum (le_trans hcp hvp)]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun T => jacobiTrudi (extendZ d) (rowDrop (windowShape s k vp) T))
    (fun T _ => jacobiTrudi_rowDrop_windowShape_nonneg hTN hk s vp T)
    (Finset.mem_powersetCard_univ.mpr (card_witnessSet hcp hvp)))
  rwa [rowDrop_windowShape_witnessSet hcp]

/-- **`thm:transfer`, the oscillation claim, reduced to the staircase tests.**  The third
Gantmacher--Krein hypothesis holds once the `k + 2` staircases
`((k+1)^j, k^{s-j})`, `j ≤ k + 1`, have positive straight tests.

Adjacency of the index pair is what bounds the witness parameter `k + u - v` by `k + 1`, so only
that initial part of the family is used; the bound is sharp, a pair past it having a vanishing
minor even on a strict stratum. -/
theorem oscillatoryCriterion_transferBlock_of_windowShapes {k m s : ℕ} (hn : k + m = s + 1)
    (hm : m + k = s + 1) (hk : 1 ≤ k) (hTN : IsTN (toeplitzMat (extendZ d)))
    (hW : ∀ r, MinorsNonneg r (symbolWindow d k (s + 1)))
    (hdet : 0 < (symbolWindow d k (s + 1)).det)
    (hc : ((symbolWindow d k (s + 1)).submatrix (highIdx hm) (lowIdx hn)).det ≠ 0)
    (hstep : ∀ j ≤ k + 1, 0 < jacobiTrudi (extendZ d) (windowShape s k j)) :
    OscillatoryCriterion (transferBlock hn hm (symbolWindow d k (s + 1))) := by
  refine oscillatoryCriterion_transferBlock_of_minors hn hm hW hdet hc fun u v huv => ?_
  rw [det_submatrix_symbolWindow_succAbove hn hm]
  have hu : (u : ℕ) < m := u.isLt
  have hv : (v : ℕ) < m := v.isLt
  refine skewJacobiTrudi_windowShape_pos hTN hk (by omega) (by omega) (hstep _ (by omega))

/-! ### Reducing the family to its largest member -/

/-- Shape monotonicity of strict positivity: a straight test at a partition inherits it from any
partition that contains it.  For a rational Schoenberg--Edrei symbol this is the monotonicity of
the hook law, `ν ⊆ λ` forcing `ν_{b+1} ≤ λ_{b+1}`; it is stated as a hypothesis because the hook
law itself is not formalized here.

Both shapes have to be partitions.  Dropping that gives a *false* statement rather than a weaker
one: `ν ≡ -1` against `λ ≡ 0` has `𝒮_λ = 1` and `𝒮_ν = d_{-1} = 0`, the padding convention
zeroing a row. -/
def ShapeMonotone (d : ℤ → ℝ) : Prop :=
  ∀ (p : ℕ) (lam nu : Fin p → ℕ), Antitone lam → Antitone nu → (∀ i, nu i ≤ lam i) →
    0 < jacobiTrudi d (fun i => (lam i : ℤ)) → 0 < jacobiTrudi d (fun i => (nu i : ℤ))

/-- With shape monotonicity, the whole staircase family follows from its largest member
`((k+1)^{k+1}, k^{s-k-1})`.

The rectangle `((k+1)^s)` would be the obvious dominating shape and is **not** available: its
test vanishes inside the theorem's scope, `Δ_{s,k+1} = 0` already at `k = 1` for a symbol with
one numerator and two denominator factors. -/
theorem forall_windowShape_pos_of_shapeMonotone {k s : ℕ} (hmono : ShapeMonotone (extendZ d))
    (htop : 0 < jacobiTrudi (extendZ d) (windowShape s k (k + 1))) :
    ∀ j ≤ k + 1, 0 < jacobiTrudi (extendZ d) (windowShape s k j) := by
  intro j hj
  rw [windowShape_eq_natWindowShape]
  refine hmono s (natWindowShape s k (k + 1)) (natWindowShape s k j)
    (antitone_natWindowShape s k (k + 1)) (antitone_natWindowShape s k j) (fun i => ?_) ?_
  · simp only [natWindowShape]
    split <;> split <;> omega
  · rwa [windowShape_eq_natWindowShape] at htop

end Hook

end EdreiRecon
