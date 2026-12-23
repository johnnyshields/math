/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.ColumnPieri
import Shields.LinearAlgebra.Matrix.CauchyBinet

/-!
# Straight tests carry the skew tests at a single row

`ColumnPieri` proves `HausdorffToeplitz.SkewNonnegOfStraight` when the inner shape is a single
**column**.  This module proves the other Pieri shape, a single **row**, and the two together
exhaust the inner shapes whose Littlewood--Richardson coefficients are all `0` or `1`:
`scripts/check_row_pieri.py` §(vii) counts those coefficients straight from the rule, finds them
`0` or `1` at every single-row and single-column inner shape, and finds one at least `2` at every
other inner shape it tests.

The vehicle is the geometric deformation `d ↦ d·(1-wt)^{-1}`, which is to a single row what
`SkewHook`'s `d ↦ d·(1+wt)` is to a single column, and it is read twice.

* `jacobiTrudi_geomConv_eq_sum` is the **column** reading.  The deformed sequence satisfies
  `D_n = d_n + w·D_{n-1}` at every integer index, so multiplying the Jacobi--Trudi matrix on the
  right by the bidiagonal `bidiagInv` clears every column but the first, and expanding that one
  column by multilinearity gives `𝒮_λ(D) = Σ_c w^c·𝒮_{λ/(c)}(d)`.
* `jacobiTrudi_geomConv_eq_sum_selections` is the **row** reading, and it is Cauchy--Binet.  The
  lower-triangular Toeplitz matrix of a product is the product of the two Toeplitz matrices, so a
  straight test of `D` expands over the inner index selections `f` as `Σ_f G_f · 𝒮_{μ_f}(d)`, in
  which `𝒮_{μ_f}(d)` is a *straight* test of `d` and `G_f` a minor of the geometric symbol.
* `geomMinor_det_eq_zero_or_pow` evaluates that minor.  It vanishes unless the two index families
  interlace, and is a single power of `w` when they do.  Nothing more is needed of it: the
  interlacing condition is exactly the horizontal-strip condition relating `μ_f` to `λ`, and no
  step here has to say so, which is what keeps Littlewood--Richardson out of the argument.

Two things bound the mechanism, and `scripts/check_lr_deformation_limit.py` measures both.  A
deformation in several parameters expands with *Schur* coefficients rather than monomials, and
their monomial coefficients are Kostka numbers, so matching a monomial returns the target skew
test plus corrections from every dominating shape; and those corrections cannot be removed by
evaluating at positive parameters, since a positive combination can be positive on the whole
quadrant with a negative coefficient -- `2s_{(2)} - s_{(1,1)} = 2w_1^2 + w_1w_2 + 2w_2^2`.  The
mixed deformation `d ↦ d·(1+wt)/(1-vt)`, whose expansion is supported on hooks, does not help
either: its hook coefficients are binomials, `w^2v + wv^2` at `(2,1)`, and no shape has a monomial
coefficient there.  Monomial matching is available exactly at the two shapes proved here and in
`ColumnPieri`.

Reading the coefficient of `X^c` off both expansions over `ℝ[X]` gives
`skewJacobiTrudi_rowShape_nonneg_of_straight`: a single-row skew test is nonnegative as soon as
every straight test is, with no hypothesis on the rows of the outer shape.

What stays open is unchanged, and is stated in `ColumnPieri`: an inner shape that is neither a
single row nor a single column has coefficients exceeding `1`, and no Pieri rule reaches them.

Sorry-free.
-/

namespace EdreiRecon

open Finset

/-! ## A zero block too large for a permutation to miss -/

section ZeroBlock

variable {R : Type*} [CommRing R]

/-- A determinant vanishes when the matrix is zero on a block `s × t` with `s.card + t.card`
exceeding the size: every term of the Leibniz expansion has to send some row of `s` to some
column of `t`. -/
theorem det_eq_zero_of_zero_block {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n R} (s t : Finset n) (hcard : Fintype.card n < s.card + t.card)
    (hzero : ∀ i ∈ s, ∀ j ∈ t, M i j = 0) : M.det = 0 := by
  classical
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have hcardA : (s.image (τ.symm : n → n)).card = s.card :=
    Finset.card_image_of_injective _ (Equiv.injective _)
  have hunion : ((s.image (τ.symm : n → n)) ∪ t).card ≤ Fintype.card n :=
    Finset.card_le_univ _
  have hsplit := Finset.card_union_add_card_inter (s.image (τ.symm : n → n)) t
  have hpos : 0 < ((s.image (τ.symm : n → n)) ∩ t).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_inter, Finset.mem_image] at hi
  obtain ⟨⟨a, ha, hai⟩, hit⟩ := hi
  have hτ : τ i = a := by rw [← hai]; exact τ.apply_symm_apply a
  have hz : M (τ i) i = 0 := by rw [hτ]; exact hzero a ha i hit
  exact smul_eq_zero_of_right _
    (Finset.prod_eq_zero (f := fun x => M (τ x) x) (Finset.mem_univ i) hz)

end ZeroBlock

/-! ## Straight tests at an integer shape

`StraightNonneg` is stated at a shape with natural-number rows.  A shape with a negative row
has a vanishing Jacobi--Trudi determinant, so nonnegativity extends to integer shapes with no
hypothesis on the rows -- which is what lets the Cauchy--Binet expansion below range over every
index selection rather than only the admissible ones. -/

section StraightZ

variable {R : Type*} [CommRing R]

/-- A Jacobi--Trudi determinant vanishes at a shape with a negative row: from that row down, the
matrix is zero on every column up to it. -/
theorem jacobiTrudi_eq_zero_of_neg {d : ℕ → R} {q : ℕ} (lam : Fin q → ℤ) (hanti : Antitone lam)
    {i₀ : Fin q} (h : lam i₀ < 0) : jacobiTrudi (extendZ d) lam = 0 := by
  unfold jacobiTrudi
  refine det_eq_zero_of_zero_block (Finset.Ici i₀) (Finset.Iic i₀) ?_ ?_
  · have := i₀.isLt
    simp only [Fin.card_Ici, Fin.card_Iic, Fintype.card_fin]
    omega
  · intro i hi j hj
    have hii : i₀ ≤ i := Finset.mem_Ici.mp hi
    have hi' : (i₀ : ℕ) ≤ (i : ℕ) := hii
    have hjj : j ≤ i₀ := Finset.mem_Iic.mp hj
    have hj' : (j : ℕ) ≤ (i₀ : ℕ) := hjj
    have hlam : lam i ≤ lam i₀ := hanti hii
    rw [Matrix.of_apply]
    exact extendZ_of_neg _ (by omega)

end StraightZ

section StraightReal

variable {d : ℕ → ℝ}

/-- Nonnegativity of the straight tests at an integer shape. -/
theorem jacobiTrudi_nonneg_of_straight (hstraight : StraightNonneg (extendZ d)) {q : ℕ}
    (lam : Fin q → ℤ) (hanti : Antitone lam) : 0 ≤ jacobiTrudi (extendZ d) lam := by
  by_cases h : ∀ i, 0 ≤ lam i
  · have hcast : lam = fun i => (((lam i).toNat : ℕ) : ℤ) :=
      funext fun i => (Int.toNat_of_nonneg (h i)).symm
    rw [hcast]
    refine hstraight q (fun i => (lam i).toNat) fun i j hij => ?_
    change (lam j).toNat ≤ (lam i).toNat
    have h1 := hanti hij
    have h2 := h i
    have h3 := h j
    omega
  · push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    rw [jacobiTrudi_eq_zero_of_neg lam hanti hi₀]

end StraightReal

/-! ## The geometric deformation -/

section Geom

variable {R : Type*} [CommRing R]

/-- The coefficient sequence of `f(t)·(1-wt)^{-1}`: the convolution of `d` with the geometric
series. -/
def geomConv (d : ℕ → R) (w : R) : ℕ → R :=
  fun n => ∑ m ∈ range (n + 1), w ^ (n - m) * d m

@[simp] theorem geomConv_zero (d : ℕ → R) (w : R) : geomConv d w 0 = d 0 := by
  simp [geomConv]

theorem geomConv_succ (d : ℕ → R) (w : R) (n : ℕ) :
    geomConv d w (n + 1) = d (n + 1) + w * geomConv d w n := by
  simp only [geomConv, Finset.mul_sum]
  rw [Finset.sum_range_succ, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← mul_assoc, ← pow_succ']
    congr 2
    omega

/-- The deformed sequence satisfies `D_n = d_n + w·D_{n-1}` at *every* integer index, the negative
ones included.  This is the one property of the deformation the column reading uses. -/
theorem extendZ_geomConv_succ (d : ℕ → R) (w : R) (n : ℤ) :
    extendZ (geomConv d w) n = extendZ d n + w * extendZ (geomConv d w) (n - 1) := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [extendZ_of_neg _ hn, extendZ_of_neg _ hn, extendZ_of_neg _ (by omega : n - 1 < 0)]
    ring
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = (N : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    cases N with
    | zero =>
        rw [extendZ_of_nonneg _ (by norm_num), extendZ_of_nonneg _ (by norm_num),
          extendZ_of_neg _ (by norm_num : ((0 : ℕ) : ℤ) - 1 < 0)]
        simp
    | succ M =>
        rw [extendZ_of_nonneg _ (by positivity), extendZ_of_nonneg _ (by positivity),
          show ((M + 1 : ℕ) : ℤ) - 1 = ((M : ℕ) : ℤ) by push_cast; ring,
          extendZ_of_nonneg _ (by positivity)]
        simp only [Int.toNat_natCast]
        exact geomConv_succ d w M

/-- The deformed coefficient as a finite geometric sum, over any range that reaches the index. -/
theorem extendZ_geomConv_eq_sum (d : ℕ → R) (w : R) {C : ℕ} {n : ℤ} (hn : n ≤ (C : ℤ)) :
    extendZ (geomConv d w) n = ∑ c ∈ range (C + 1), w ^ c * extendZ d (n - c) := by
  rcases lt_or_ge n 0 with hneg | hpos
  · rw [extendZ_of_neg _ hneg]
    refine (Finset.sum_eq_zero fun c hc => ?_).symm
    rw [extendZ_of_neg _ (by omega : n - (c : ℕ) < 0), mul_zero]
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = (N : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hpos).symm⟩
    have hNC : N ≤ C := by exact_mod_cast hn
    have hsub : ∑ c ∈ range (C + 1), w ^ c * extendZ d ((N : ℤ) - c)
        = ∑ c ∈ range (N + 1), w ^ c * extendZ d ((N : ℤ) - c) := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_range] at hx ⊢
        omega
      · intro x hx hx'
        simp only [Finset.mem_range] at hx hx'
        rw [extendZ_of_neg _ (by omega : (N : ℤ) - (x : ℕ) < 0), mul_zero]
    rw [hsub, extendZ_of_nonneg _ hpos, Int.toNat_natCast]
    simp only [geomConv]
    rw [← Finset.sum_range_reflect (fun c => w ^ c * extendZ d ((N : ℤ) - c)) (N + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hidx : (N : ℤ) - ((N + 1 - 1 - m : ℕ) : ℤ) = ((m : ℕ) : ℤ) := by omega
    have hexp : N + 1 - 1 - m = N - m := by omega
    rw [hidx, extendZ_of_nonneg _ (by positivity), Int.toNat_natCast, hexp]

end Geom

/-! ## Pieri at a single row: the column reading -/

section ColumnReading

variable {R : Type*} [CommRing R]

/-- The inner shape consisting of a single row of `c` boxes. -/
def rowShape (p c : ℕ) : Fin p → ℤ := fun j => if (j : ℕ) = 0 then (c : ℤ) else 0

theorem rowShape_of_eq_zero {p c : ℕ} {j : Fin p} (hj : (j : ℕ) = 0) :
    rowShape p c j = (c : ℤ) := by simp [rowShape, hj]

theorem rowShape_of_ne_zero {p c : ℕ} {j : Fin p} (hj : (j : ℕ) ≠ 0) :
    rowShape p c j = 0 := by simp [rowShape, hj]

@[simp] theorem rowShape_zero (p : ℕ) : rowShape p 0 = fun _ => (0 : ℤ) := by
  funext j; simp [rowShape]

/-- The transpose of the Toeplitz matrix of `1 - wt`: bidiagonal, upper unitriangular, and the
inverse of the geometric convolution.  Multiplying a Jacobi--Trudi matrix of the deformed sequence
by it on the right therefore clears every column but the first. -/
def bidiagInv (w : R) (q : ℕ) : Matrix (Fin q) (Fin q) R :=
  Matrix.of fun k j => if (k : ℕ) = (j : ℕ) then 1 else if (k : ℕ) + 1 = (j : ℕ) then -w else 0

theorem det_bidiagInv (w : R) (q : ℕ) : (bidiagInv w q).det = 1 := by
  have htri : (bidiagInv w q).BlockTriangular id := by
    intro i j hji
    have h : (j : ℕ) < (i : ℕ) := hji
    simp only [bidiagInv, Matrix.of_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [bidiagInv]

/-- Clearing the columns.  Every column but the first becomes a column of the undeformed
sequence, because `D_n - w·D_{n-1} = d_n`. -/
theorem jacobiTrudiMat_geomConv_mul_bidiagInv (d : ℕ → R) (w : R) {q : ℕ} (lam : Fin q → ℤ) :
    (Matrix.of fun i j : Fin q => extendZ (geomConv d w) (lam i - (i : ℕ) + (j : ℕ)))
        * bidiagInv w q
      = Matrix.of fun i j : Fin q =>
          if (j : ℕ) = 0 then extendZ (geomConv d w) (lam i - (i : ℕ))
          else extendZ d (lam i - (i : ℕ) + (j : ℕ)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [ite_eq_left hj, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) ?_]
    · simp [bidiagInv, hj]
    · intro b _ hb
      have hbj : (b : ℕ) ≠ (j : ℕ) := fun h => hb (Fin.ext h)
      simp only [bidiagInv, Matrix.of_apply]
      rw [ite_eq_right hbj, ite_eq_right (by omega), mul_zero]
  · obtain ⟨j', hj'⟩ : ∃ j' : ℕ, (j : ℕ) = j' + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have hj'lt : j' < q := by have := j.isLt; omega
    have hne : j ≠ (⟨j', hj'lt⟩ : Fin q) := fun h => by
      rw [h] at hj'; simp only at hj'; omega
    rw [ite_eq_right (by omega),
      Finset.sum_eq_add_of_mem j (⟨j', hj'lt⟩ : Fin q) (Finset.mem_univ j) (Finset.mem_univ _)
        hne ?_]
    · have h1 : bidiagInv w q j j = 1 := by simp [bidiagInv]
      have h2 : bidiagInv w q (⟨j', hj'lt⟩ : Fin q) j = -w := by
        simp only [bidiagInv, Matrix.of_apply]
        rw [ite_eq_right (by omega : ¬ (j' = (j : ℕ))), ite_eq_left (by omega : j' + 1 = (j : ℕ))]
      simp only [Matrix.of_apply]
      rw [h1, h2, mul_one]
      have hstep := extendZ_geomConv_succ d w (lam i - (i : ℕ) + ((j : ℕ) : ℤ))
      have hprev : lam i - (i : ℕ) + ((j : ℕ) : ℤ) - 1
          = lam i - (i : ℕ) + (((⟨j', hj'lt⟩ : Fin q) : ℕ) : ℤ) := by
        change lam i - (i : ℕ) + ((j : ℕ) : ℤ) - 1 = lam i - (i : ℕ) + ((j' : ℕ) : ℤ)
        omega
      rw [hprev] at hstep
      rw [hstep]
      ring
    · intro b _ hb
      have hbj : (b : ℕ) ≠ (j : ℕ) := fun h => hb.1 (Fin.ext h)
      have hbp : (b : ℕ) ≠ j' := fun h => hb.2 (Fin.ext (by simpa using h))
      simp only [bidiagInv, Matrix.of_apply]
      rw [ite_eq_right hbj, ite_eq_right (by omega), mul_zero]

/-- Multilinearity of the determinant in one column, over a finite sum. -/
theorem det_updateCol_finsetSum {n ι : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (j : n) (s : Finset ι) (v : ι → n → R) :
    (A.updateCol j fun k => ∑ c ∈ s, v c k).det = ∑ c ∈ s, (A.updateCol j (v c)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_column_eq_zero j fun i => by simp
  | insert a s ha ih =>
      have hsplit : (fun k => ∑ c ∈ insert a s, v c k)
          = v a + fun k => ∑ c ∈ s, v c k := by
        funext k
        simp [Finset.sum_insert ha]
      rw [hsplit, Matrix.det_updateCol_add, ih, Finset.sum_insert ha]

/-- **The column reading of the geometric deformation.**  A straight test of `d·(1-wt)^{-1}` is
the generating polynomial in `w` of the single-row skew tests of `d`. -/
theorem jacobiTrudi_geomConv_eq_sum (d : ℕ → R) (w : R) {p C : ℕ} (lam : Fin (p + 1) → ℤ)
    (hC : ∀ i, lam i - ((i : ℕ) : ℤ) ≤ (C : ℤ)) :
    jacobiTrudi (extendZ (geomConv d w)) lam
      = ∑ c ∈ range (C + 1), w ^ c * skewJacobiTrudi (extendZ d) lam (rowShape (p + 1) c) := by
  classical
  set N : Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
    Matrix.of fun i j => extendZ d (lam i - (i : ℕ) + (j : ℕ)) with hN
  have hNc : ∀ c : ℕ,
      N.updateCol (0 : Fin (p + 1)) (fun i => extendZ d (lam i - (i : ℕ) - c))
        = Matrix.of fun i j : Fin (p + 1) =>
            extendZ d (lam i - rowShape (p + 1) c j - (i : ℕ) + (j : ℕ)) := by
    intro c
    ext i j
    by_cases hj : j = 0
    · subst hj
      rw [Matrix.updateCol_self, Matrix.of_apply,
        rowShape_of_eq_zero (show ((0 : Fin (p + 1)) : ℕ) = 0 from rfl)]
      congr 1
      rw [show ((0 : Fin (p + 1)) : ℕ) = 0 from rfl]
      push_cast
      ring
    · have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext (by simpa using h))
      rw [Matrix.updateCol_ne hj, hN, Matrix.of_apply, Matrix.of_apply,
        rowShape_of_ne_zero hj0]
      congr 1
      ring
  have hclear : jacobiTrudi (extendZ (geomConv d w)) lam
      = (N.updateCol (0 : Fin (p + 1))
          (fun i => extendZ (geomConv d w) (lam i - (i : ℕ)))).det := by
    unfold jacobiTrudi
    have h1 : ((Matrix.of fun i j : Fin (p + 1) =>
          extendZ (geomConv d w) (lam i - (i : ℕ) + (j : ℕ))) * bidiagInv w (p + 1)).det
        = (Matrix.of fun i j : Fin (p + 1) =>
            extendZ (geomConv d w) (lam i - (i : ℕ) + (j : ℕ))).det := by
      rw [Matrix.det_mul, det_bidiagInv, mul_one]
    rw [← h1, jacobiTrudiMat_geomConv_mul_bidiagInv]
    congr 1
    ext i j
    by_cases hj : j = 0
    · subst hj
      rw [Matrix.of_apply, ite_eq_left (show ((0 : Fin (p + 1)) : ℕ) = 0 from rfl),
        Matrix.updateCol_self]
    · have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext (by simpa using h))
      rw [Matrix.of_apply, ite_eq_right hj0, Matrix.updateCol_ne hj, hN, Matrix.of_apply]
  rw [hclear]
  have hcol : (fun i : Fin (p + 1) => extendZ (geomConv d w) (lam i - (i : ℕ)))
      = fun i => ∑ c ∈ range (C + 1), w ^ c * extendZ d (lam i - (i : ℕ) - c) := by
    funext i
    exact extendZ_geomConv_eq_sum d w (hC i)
  rw [hcol, det_updateCol_finsetSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsmul : (fun i : Fin (p + 1) => w ^ c * extendZ d (lam i - (i : ℕ) - c))
      = w ^ c • fun i : Fin (p + 1) => extendZ d (lam i - (i : ℕ) - c) := by
    funext i; simp [smul_eq_mul]
  rw [hsmul, Matrix.det_updateCol_smul, hNc c]
  rfl

end ColumnReading

/-! ## The staircase minor of the geometric symbol -/

section GeomMinor

variable {R : Type*} [CommRing R]

/-- A minor of the Toeplitz matrix of `(1-wt)^{-1}`, on rows `r` and columns `sig`. -/
def geomMinor (w : R) {q : ℕ} (r sig : Fin q → ℤ) : Matrix (Fin q) (Fin q) R :=
  Matrix.of fun i k => if sig k ≤ r i then w ^ (r i - sig k).toNat else 0

/-- **The minor is a single power of `w`, or zero.**  It is a power exactly when the two index
families interlace, `sig i ≤ r i < sig (i-1)`, and vanishes otherwise -- above the diagonal by a
zero block too large for a permutation to miss, below it because two rows become proportional.

Only the disjunction is used downstream.  Interlacing is exactly the horizontal-strip condition
relating the two shapes the families name, and nothing here has to say so, which is what keeps
Littlewood--Richardson out of the argument. -/
theorem geomMinor_det_eq_zero_or_pow (w : R) {q : ℕ} (r sig : Fin q → ℤ)
    (hr : StrictAnti r) (hsig : StrictAnti sig) :
    (geomMinor w r sig).det = 0 ∨ ∃ e : ℕ, (geomMinor w r sig).det = w ^ e := by
  classical
  by_cases hdiag : ∀ i, sig i ≤ r i
  · by_cases hstrict : ∀ i j : Fin q, i < j → r j < sig i
    · right
      refine ⟨∑ i, (r i - sig i).toNat, ?_⟩
      have htri : (geomMinor w r sig).BlockTriangular id := by
        intro i k hki
        simp only [geomMinor, Matrix.of_apply]
        exact ite_eq_right (not_le.mpr (hstrict k i hki))
      rw [Matrix.det_of_isUpperTriangular htri, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [geomMinor, Matrix.of_apply]
      exact ite_eq_left (hdiag i)
    · left
      push Not at hstrict
      obtain ⟨i, j, hij, hji⟩ := hstrict
      have hijv : (i : ℕ) < (j : ℕ) := hij
      have hi1 : (i : ℕ) + 1 < q := by have := j.isLt; omega
      have hex : ∃ m : ℕ, ∃ a b : Fin q, (a : ℕ) = m ∧ (b : ℕ) = m + 1 ∧ sig a ≤ r b := by
        refine ⟨(i : ℕ), i, ⟨(i : ℕ) + 1, hi1⟩, rfl, rfl, le_trans hji ?_⟩
        exact hr.antitone (Fin.le_def.mpr (by simpa using hijv))
      obtain ⟨a, b, hav, hbv, hab⟩ := Nat.find_spec hex
      have hmin : ∀ m, m < Nat.find hex →
          ¬ ∃ a b : Fin q, (a : ℕ) = m ∧ (b : ℕ) = m + 1 ∧ sig a ≤ r b :=
        fun m hm => Nat.find_min hex hm
      have hrba : r b ≤ r a := hr.antitone (Fin.le_def.mpr (by omega))
      have hprop : ∀ k, geomMinor w r sig a k = w ^ (r a - r b).toNat * geomMinor w r sig b k := by
        intro k
        simp only [geomMinor, Matrix.of_apply]
        by_cases hk : sig k ≤ r b
        · rw [ite_eq_left hk, ite_eq_left (le_trans hk hrba), ← pow_add]
          congr 1
          omega
        · rw [ite_eq_right hk, mul_zero]
          refine ite_eq_right ?_
          push Not
          rcases Nat.lt_or_ge (k : ℕ) (Nat.find hex) with hkm | hkm
          · have hk1 : (k : ℕ) + 1 < q := by have := b.isLt; omega
            have hnot : ¬ (sig k ≤ r (⟨(k : ℕ) + 1, hk1⟩ : Fin q)) := fun hle =>
              hmin (k : ℕ) hkm ⟨k, ⟨(k : ℕ) + 1, hk1⟩, rfl, rfl, hle⟩
            have hle2 : r a ≤ r (⟨(k : ℕ) + 1, hk1⟩ : Fin q) :=
              hr.antitone (Fin.le_def.mpr (by simpa using (by omega : (k : ℕ) + 1 ≤ (a : ℕ))))
            omega
          · exact absurd (le_trans (hsig.antitone (Fin.le_def.mpr (by omega))) hab) hk
      have hne : a ≠ b := by intro h; rw [h] at hav; omega
      have hupd := Matrix.det_updateRow_add_smul_self (geomMinor w r sig) hne
        (-(w ^ (r a - r b).toNat))
      rw [← hupd]
      refine Matrix.det_eq_zero_of_row_eq_zero a fun k => ?_
      rw [Matrix.updateRow_self]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hprop k]
      ring
  · left
    push Not at hdiag
    obtain ⟨i₀, hi₀⟩ := hdiag
    refine det_eq_zero_of_zero_block (Finset.Ici i₀) (Finset.Iic i₀) ?_ ?_
    · have := i₀.isLt
      simp only [Fin.card_Ici, Fin.card_Iic, Fintype.card_fin]
      omega
    · intro i hi k hk
      have h1 : r i ≤ r i₀ := hr.antitone (Finset.mem_Ici.mp hi)
      have h2 : sig i₀ ≤ sig k := hsig.antitone (Finset.mem_Iic.mp hk)
      simp only [geomMinor, Matrix.of_apply]
      exact ite_eq_right (by omega)

end GeomMinor

/-! ## Pieri at a single row: the row reading -/

section RowReading

variable {R : Type*} [CommRing R]

/-- The deformed coefficient as a Toeplitz product.  The inner index runs over a decreasing
window `Cb, Cb-1, …, 1-q`, which is wide enough to carry every nonzero term of the convolution at
every row of a `q`-row Jacobi--Trudi matrix. -/
theorem extendZ_geomConv_eq_sum_index (d : ℕ → R) (w : R) {Cb q : ℕ} {r : ℤ} {j : ℕ}
    (hr : r ≤ (Cb : ℤ)) (hj : j < q) :
    extendZ (geomConv d w) (r + j)
      = ∑ s : Fin (Cb + q),
          (if (Cb : ℤ) - ((s : ℕ) : ℤ) ≤ r then w ^ (r - ((Cb : ℤ) - ((s : ℕ) : ℤ))).toNat else 0)
            * extendZ d ((Cb : ℤ) - ((s : ℕ) : ℤ) + (j : ℕ)) := by
  classical
  set g : ℕ → R := fun t =>
    (if (Cb : ℤ) - (t : ℤ) ≤ r then w ^ (r - ((Cb : ℤ) - (t : ℤ))).toNat else 0)
      * extendZ d ((Cb : ℤ) - (t : ℤ) + (j : ℕ)) with hg
  rw [Fin.sum_univ_eq_sum_range g (Cb + q)]
  rcases lt_or_ge (r + (j : ℤ)) 0 with hneg | hpos
  · rw [extendZ_of_neg _ hneg]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    simp only [hg]
    by_cases hc : (Cb : ℤ) - (t : ℤ) ≤ r
    · rw [extendZ_of_neg _ (by omega : (Cb : ℤ) - (t : ℤ) + (j : ℕ) < 0), mul_zero]
    · rw [ite_eq_right hc, zero_mul]
  · set L : ℕ := ((Cb : ℤ) - r).toNat with hL
    set n : ℕ := (r + (j : ℤ)).toNat with hn
    have hLr : (Cb : ℤ) - (L : ℤ) = r := by omega
    have hLn : L + n = Cb + j := by omega
    have hsub : ∑ t ∈ range (Cb + q), g t = ∑ t ∈ Finset.Ico L (L + n + 1), g t := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro t ht
        simp only [Finset.mem_Ico] at ht
        simp only [Finset.mem_range]
        omega
      · intro t ht ht'
        simp only [Finset.mem_range] at ht
        simp only [Finset.mem_Ico] at ht'
        simp only [hg]
        rcases Nat.lt_or_ge t L with htL | htL
        · rw [ite_eq_right (by omega), zero_mul]
        · rw [extendZ_of_neg _ (by omega : (Cb : ℤ) - (t : ℤ) + (j : ℕ) < 0), mul_zero]
    rw [hsub, Finset.sum_Ico_eq_sum_range,
      extendZ_geomConv_eq_sum d w (C := n) (by omega)]
    have hlen : L + n + 1 - L = n + 1 := by omega
    rw [hlen]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [hg]
    have hidx : (Cb : ℤ) - ((L + c : ℕ) : ℤ) = r - (c : ℤ) := by push_cast; omega
    rw [hidx, ite_eq_left (by omega)]
    congr 2
    · omega
    · omega

/-- **The row reading of the geometric deformation.**  Cauchy--Binet over the inner index window:
a straight test of `d·(1-wt)^{-1}` is a sum, over the increasing index selections, of a minor of
the geometric symbol times a *straight* test of `d`. -/
theorem jacobiTrudi_geomConv_eq_sum_selections (d : ℕ → R) (w : R) {q Cb : ℕ}
    (lam : Fin q → ℤ) (hCb : ∀ i, lam i - ((i : ℕ) : ℤ) ≤ (Cb : ℤ)) :
    jacobiTrudi (extendZ (geomConv d w)) lam
      = ∑ f ∈ Shields.increasingSelections q (Cb + q),
          (geomMinor w (fun i => lam i - ((i : ℕ) : ℤ))
              (fun a => (Cb : ℤ) - ((f a : ℕ) : ℤ))).det
            * jacobiTrudi (extendZ d) (fun a => (Cb : ℤ) - ((f a : ℕ) : ℤ) + ((a : ℕ) : ℤ)) := by
  classical
  have hgram := Shields.det_gram_eq_sum_increasing
    (F := fun (i : Fin q) (s : Fin (Cb + q)) =>
      if (Cb : ℤ) - ((s : ℕ) : ℤ) ≤ lam i - ((i : ℕ) : ℤ)
        then w ^ ((lam i - ((i : ℕ) : ℤ)) - ((Cb : ℤ) - ((s : ℕ) : ℤ))).toNat else 0)
    (G := fun (j : Fin q) (s : Fin (Cb + q)) =>
      extendZ d ((Cb : ℤ) - ((s : ℕ) : ℤ) + ((j : ℕ) : ℤ)))
  rw [show jacobiTrudi (extendZ (geomConv d w)) lam
      = (Matrix.of fun (i j : Fin q) => ∑ s : Fin (Cb + q),
          (if (Cb : ℤ) - ((s : ℕ) : ℤ) ≤ lam i - ((i : ℕ) : ℤ)
            then w ^ ((lam i - ((i : ℕ) : ℤ)) - ((Cb : ℤ) - ((s : ℕ) : ℤ))).toNat else 0)
            * extendZ d ((Cb : ℤ) - ((s : ℕ) : ℤ) + ((j : ℕ) : ℤ))).det from ?_, hgram]
  · refine Finset.sum_congr rfl fun f hf => ?_
    congr 1
    unfold jacobiTrudi
    rw [← Matrix.det_transpose (Matrix.of fun (j a : Fin q) =>
      extendZ d ((Cb : ℤ) - ((f a : ℕ) : ℤ) + ((j : ℕ) : ℤ)))]
    congr 1
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    congr 1
    ring
  · unfold jacobiTrudi
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact extendZ_geomConv_eq_sum_index d w (hCb i) j.isLt

end RowReading

/-! ## The fragment -/

section Fragment

theorem extendZ_map_C (d : ℕ → ℝ) (m : ℤ) :
    extendZ (fun n => Polynomial.C (d n)) m = Polynomial.C (extendZ d m) := by
  rcases lt_or_ge m 0 with h | h
  · rw [extendZ_of_neg _ h, extendZ_of_neg _ h, map_zero]
  · rw [extendZ_of_nonneg _ h, extendZ_of_nonneg _ h]

theorem jacobiTrudi_map_C (d : ℕ → ℝ) {q : ℕ} (lam : Fin q → ℤ) :
    jacobiTrudi (extendZ fun n => Polynomial.C (d n)) lam
      = Polynomial.C (jacobiTrudi (extendZ d) lam) := by
  unfold jacobiTrudi
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [extendZ_map_C]

theorem skewJacobiTrudi_map_C (d : ℕ → ℝ) {q : ℕ} (lam nu : Fin q → ℤ) :
    skewJacobiTrudi (extendZ fun n => Polynomial.C (d n)) lam nu
      = Polynomial.C (skewJacobiTrudi (extendZ d) lam nu) := by
  unfold skewJacobiTrudi
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [extendZ_map_C]

variable {d : ℕ → ℝ}

/-- **`lem:app-skew-Schur`'s missing direction, at a single row, from the straight tests alone.**
When the removed shape is a single row, Pieri supplies the expansion in the same way `ColumnPieri`
gets it at a single column: the coefficient of `X^c` in a straight test of the geometrically
deformed symbol is the skew test on the left and a sum of straight tests on the right.

No hypothesis on the rows of `lam`, and none relating `c` to the number of rows. -/
theorem skewJacobiTrudi_rowShape_nonneg_of_straight (hstraight : StraightNonneg (extendZ d))
    {p c : ℕ} (lam : Fin p → ℕ) (hanti : Antitone lam) :
    0 ≤ skewJacobiTrudi (extendZ d) (fun a => (lam a : ℤ)) (rowShape p c) := by
  classical
  cases p with
  | zero =>
      rw [skewJacobiTrudi, Matrix.det_fin_zero]
      exact zero_le_one
  | succ pp =>
    set lamZ : Fin (pp + 1) → ℤ := fun a => (lam a : ℤ) with hlamZ
    set dP : ℕ → Polynomial ℝ := fun n => Polynomial.C (d n) with hdP
    set Cb : ℕ := max c (lam 0) with hCbdef
    have hcCb : c ≤ Cb := le_max_left _ _
    have hCb : ∀ i, lamZ i - ((i : ℕ) : ℤ) ≤ (Cb : ℤ) := by
      intro i
      have h1 : lam i ≤ lam 0 := hanti (Fin.zero_le i)
      have h2 : lam 0 ≤ Cb := le_max_right _ _
      simp only [hlamZ]
      omega
    -- the column reading, with the coefficients pulled out of `Polynomial.C`
    have hA : jacobiTrudi (extendZ (geomConv dP Polynomial.X)) lamZ
        = ∑ c' ∈ range (Cb + 1), Polynomial.monomial c'
            (skewJacobiTrudi (extendZ d) lamZ (rowShape (pp + 1) c')) := by
      rw [jacobiTrudi_geomConv_eq_sum dP Polynomial.X lamZ hCb]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [hdP, skewJacobiTrudi_map_C, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
    -- the row reading, whose every term has a nonnegative `X^c` coefficient
    have hB : 0 ≤ (jacobiTrudi (extendZ (geomConv dP Polynomial.X)) lamZ).coeff c := by
      rw [jacobiTrudi_geomConv_eq_sum_selections dP Polynomial.X lamZ hCb,
        Polynomial.finsetSum_coeff]
      refine Finset.sum_nonneg fun f hf => ?_
      have hmono : StrictMono f := Shields.mem_increasingSelections.mp hf
      have hstr : StrictAnti fun a : Fin (pp + 1) => (Cb : ℤ) - ((f a : ℕ) : ℤ) := by
        intro a b hab
        have hlt : (f a : ℕ) < (f b : ℕ) := hmono hab
        change (Cb : ℤ) - ((f b : ℕ) : ℤ) < (Cb : ℤ) - ((f a : ℕ) : ℤ)
        omega
      have hrow : StrictAnti fun i : Fin (pp + 1) => lamZ i - ((i : ℕ) : ℤ) := by
        intro a b hab
        have h1 : lam b ≤ lam a := hanti hab.le
        have h2 : (a : ℕ) < (b : ℕ) := hab
        change lamZ b - ((b : ℕ) : ℤ) < lamZ a - ((a : ℕ) : ℤ)
        simp only [hlamZ]
        omega
      have hmu : Antitone fun a : Fin (pp + 1) => (Cb : ℤ) - ((f a : ℕ) : ℤ) + ((a : ℕ) : ℤ) := by
        rw [Fin.antitone_iff_succ_le]
        intro i
        have hlt : (f i.castSucc : ℕ) < (f i.succ : ℕ) := hmono (Fin.castSucc_lt_succ (i := i))
        have h1 : ((i.succ : Fin (pp + 1)) : ℕ) = (i : ℕ) + 1 := rfl
        have h2 : ((i.castSucc : Fin (pp + 1)) : ℕ) = (i : ℕ) := rfl
        simp only [h1, h2]
        omega
      rw [hdP, jacobiTrudi_map_C, Polynomial.coeff_mul_C]
      refine mul_nonneg ?_ (jacobiTrudi_nonneg_of_straight hstraight _ hmu)
      rcases geomMinor_det_eq_zero_or_pow (Polynomial.X : Polynomial ℝ)
        (fun i => lamZ i - ((i : ℕ) : ℤ)) (fun a => (Cb : ℤ) - ((f a : ℕ) : ℤ)) hrow hstr with
        h0 | ⟨e, he⟩
      · rw [h0, Polynomial.coeff_zero]
      · rw [he, Polynomial.coeff_X_pow]
        split <;> norm_num
  -- read the coefficient of `X^c` off the column reading
    rw [hA, Polynomial.finsetSum_coeff] at hB
    have hsingle : ∑ c' ∈ range (Cb + 1),
        (Polynomial.monomial c'
          (skewJacobiTrudi (extendZ d) lamZ (rowShape (pp + 1) c'))).coeff c
        = skewJacobiTrudi (extendZ d) lamZ (rowShape (pp + 1) c) := by
      rw [Finset.sum_eq_single_of_mem c (Finset.mem_range.mpr (by omega))]
      · rw [Polynomial.coeff_monomial, ite_eq_left rfl]
      · intro b _ hb
        rw [Polynomial.coeff_monomial, ite_eq_right hb]
    rw [hsingle] at hB
    exact hB

/-- The same fragment on a totally nonnegative symbol, where the straight tests are minors. -/
theorem skewJacobiTrudi_rowShape_nonneg_of_isTN (hTN : IsTN (toeplitzMat (extendZ d)))
    {p c : ℕ} (lam : Fin p → ℕ) (hanti : Antitone lam) :
    0 ≤ skewJacobiTrudi (extendZ d) (fun a => (lam a : ℤ)) (rowShape p c) :=
  skewJacobiTrudi_rowShape_nonneg_of_straight (straightNonneg_of_isTN hTN) lam hanti

end Fragment

end EdreiRecon
