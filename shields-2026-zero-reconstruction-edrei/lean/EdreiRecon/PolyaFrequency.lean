/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.HausdorffToeplitz
import EdreiRecon.DualJacobiTrudi
import Shields.LinearAlgebra.Matrix.TotallyNonneg.PolyaFrequency
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Quadratic
import Shields.LinearAlgebra.Matrix.TotallyNonneg.RatioRoot
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The Aissen--Schoenberg--Whitney direction, for finite Schoenberg--Edrei symbols

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §4.2
(`thm:Hausdorff-Toeplitz`), the leg `(1) ⟹ (2)` for a symbol with finitely many parameters:
`D(z) = e^{γ z} ∏_{i<a}(1 + α_i z) / ∏_{j<b}(1 - β_j z)`, every parameter nonnegative.  All
three factor types are covered, each for its own reason.

Three ingredients, all of them already in the tree:

* `T(a) · T(b) = T(a ⋆ b)` holds **exactly** on the `n × n` truncation
  (`EdreiRecon.toeplitzLower_mul`), because the convolution sum for entry `(i,j)` runs over
  `j ≤ ℓ ≤ i`, which lies wholly inside the window.  So the truncated Toeplitz matrix of a
  product of factors is the product of their truncated Toeplitz matrices, with no window
  enlargement.
* Nonnegative minors are closed under products by Cauchy--Binet
  (`Shields.MinorsNonneg.mul`), and a root factor is bidiagonal with a nonnegative
  subdiagonal, so each of its minors is `0` or a power of `α_i`
  (`Shields.minorsNonneg_rootFactor`).
* Every minor of the semi-infinite `[d̂_{i-j}]` lives inside some `n × n` window
  (`isTN_of_forall_minorsNonneg_toeplitzLower`), so nonnegativity at every truncation is
  total nonnegativity.

The denominator needed no new theory either, which is the one step worth naming.
`1/(1 - β z)` is not a product of root factors with nonnegative parameters, so the second
bullet does not reach it.  But the geometric Toeplitz matrix is the **checkerboard conjugate
of the inverse** of the root factor `1 + β z` (`sigmaConj_inv_rootFactor`), and Jacobi's
complementary-minor identity already gives that `Σ A⁻¹ Σ` inherits nonnegative minors from a
nonsingular `A` that has them (`Shields.minorsNonneg_sigmaConj_inv`).  The signs cancel
exactly: `(-1)^{i+j}(-β)^{i-j} = β^{i-j}` below the diagonal, since `i + j` and `i - j` have
the same parity.

The consequence worth having is what this does to the paper's remaining gap.
`SkewNonnegOfStraight` — Littlewood--Richardson positivity, the one input `(3) ⟹ (2)` is
conditional on — **holds outright for every symbol of this class**
(`skewNonnegOfStraight_seSeq`): total nonnegativity gives the skew tests directly through
`skewJacobiTrudi_nonneg_of_isTN`, with no expansion `s_{λ/ν} = Σ_κ c^λ_{νκ} s_κ` and no
Littlewood--Richardson coefficients, which Mathlib does not carry.  So the hypothesis is not
merely satisfiable at `D ≡ 1`; it is satisfied on the whole finite-parameter class, and
`isTN_iff_forall_jacobiTrudi_nonneg` is unconditional there.  **This reaches the conclusion
without the expansion rather than proving it**, so it says nothing about a symbol outside
the class.

The exponential factor is a limit rather than a product.  `e^{γz}` is not rational, so
neither of the first two arguments reaches it; it is the entrywise limit of `(1 + γz/N)^N`,
whose coefficients are the binomial ones and whose Toeplitz matrix is a product of `N` root
factors at the nonnegative parameter `γ/N`.  `MinorsNonneg` is a closed condition — a minor is
a polynomial in the entries by the Leibniz expansion, and `0 ≤ ·` is closed — so the limit
inherits it (`minorsNonneg_of_tendsto`).  The entry limit `C(N,k)(γ/N)^k → γ^k/k!` is
elementary, written as `∏_{i<k}(1 - i/N)/k!`.

What is **not** proved: the passage to **infinite** products, where the symbol's convergence
has to be established before its Toeplitz matrix is even defined.  Nor is the Edrei direction
`(2) ⟹ (1)` — that total nonnegativity *forces* a Schoenberg--Edrei factorization — touched
anywhere in this development; it is the classification the paper cites to [Aissen1952].

The `Witnesses` section computes the coefficient sequences at small parameters, so that the
class is visibly nonempty and `convSeqList` is visibly the coefficients of the product rather
than a formal placeholder.

Sorry-free.
-/

open Finset Filter Topology

namespace EdreiRecon

section RootFactors

variable {R : Type*} [CommRing R]

/-- The coefficient sequence of a single root factor `1 + x z`. -/
def rootSeq (x : R) : ℕ → R := fun m => if m = 0 then 1 else if m = 1 then x else 0

@[simp] theorem rootSeq_zero (x : R) : rootSeq x 0 = 1 := rfl

@[simp] theorem rootSeq_one (x : R) : rootSeq x 1 = x := rfl

theorem rootSeq_of_two_le {x : R} {m : ℕ} (hm : 2 ≤ m) : rootSeq x m = 0 := by
  rw [rootSeq, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The truncated Toeplitz matrix of a root factor is the bidiagonal matrix
`Shields.rootFactor`, which is where the nonnegativity of its minors is proved. -/
theorem toeplitzLower_rootSeq (x : R) (n : ℕ) :
    toeplitzLower (rootSeq x) n = Shields.rootFactor x n := by
  ext i j
  rw [toeplitzLower_apply, Shields.rootFactor]
  simp only [Matrix.of_apply]
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · rw [ite_eq_left hji, rootSeq]
    by_cases h0 : (i : ℕ) - j = 0
    · rw [ite_eq_left h0, ite_eq_left (by omega : (i : ℕ) = j)]
    · rw [ite_eq_right h0, ite_eq_right (by omega : ¬ (i : ℕ) = j)]
      by_cases h1 : (i : ℕ) - j = 1
      · rw [ite_eq_left h1, ite_eq_left (by omega : (i : ℕ) = (j : ℕ) + 1)]
      · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ (i : ℕ) = (j : ℕ) + 1)]
  · rw [ite_eq_right hji, ite_eq_right (by omega : ¬ (i : ℕ) = j),
      ite_eq_right (by omega : ¬ (i : ℕ) = (j : ℕ) + 1)]

/-- The coefficient sequence of `1/(1 - b z)`: the geometric sequence. -/
def geomSeq (b : R) : ℕ → R := fun m => b ^ m

@[simp] theorem geomSeq_apply (b : R) (m : ℕ) : geomSeq b m = b ^ m := rfl

/-- The Cauchy convolution of a list of coefficient sequences, which is the coefficient
sequence of the product of their symbols.  The empty product is `δ₀`, the convolution unit.

Named `convSeqList` rather than `convList`, which `EdreiRecon.CountLaw` already uses for the
convolution of a list of *probability laws* -- a different object, and the build rejects the
clash rather than letting two of them answer to one name. -/
def convSeqList : List (ℕ → R) → (ℕ → R)
  | [] => rootSeq 0
  | f :: fs => convCoeff f (convSeqList fs)

@[simp] theorem convSeqList_nil : convSeqList ([] : List (ℕ → R)) = rootSeq 0 := rfl

@[simp] theorem convSeqList_cons (f : ℕ → R) (fs : List (ℕ → R)) :
    convSeqList (f :: fs) = convCoeff f (convSeqList fs) := rfl

/-- The coefficient sequence of `∏_{x ∈ l} (1 + x z)`. -/
def listSeq (l : List R) : ℕ → R := convSeqList (l.map rootSeq)

@[simp] theorem listSeq_nil : listSeq ([] : List R) = rootSeq 0 := rfl

@[simp] theorem listSeq_cons (x : R) (xs : List R) :
    listSeq (x :: xs) = convCoeff (rootSeq x) (listSeq xs) := rfl

theorem rootSeq_zero_eq_delta :
    rootSeq (0 : R) = fun m => if m = 0 then (1 : R) else 0 := by
  funext m
  rw [rootSeq]
  by_cases h : m = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_self]

/-- **The truncated Toeplitz matrix of a product is the product of the truncations.**
`toeplitzLower_mul` is exact on the truncation, so no window enlargement is needed. -/
theorem toeplitzLower_convSeqList (fs : List (ℕ → R)) (n : ℕ) :
    toeplitzLower (convSeqList fs) n = (fs.map fun f => toeplitzLower f n).prod := by
  induction fs with
  | nil => rw [convSeqList_nil, rootSeq_zero_eq_delta, toeplitzLower_one, List.map_nil,
      List.prod_nil]
  | cons f fs ih =>
      rw [convSeqList_cons, ← toeplitzLower_mul, ih, List.map_cons, List.prod_cons]

theorem toeplitzLower_listSeq (l : List R) (n : ℕ) :
    toeplitzLower (listSeq l) n = (l.map fun x => Shields.rootFactor x n).prod := by
  rw [listSeq, toeplitzLower_convSeqList, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => toeplitzLower_rootSeq x n

@[simp] theorem convSeqList_zero (fs : List (ℕ → R)) (h : ∀ f ∈ fs, f 0 = 1) :
    convSeqList fs 0 = 1 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      rw [convSeqList_cons, convCoeff]
      simp [h f (by simp), ih fun g hg => h g (by simp [hg])]

@[simp] theorem listSeq_zero (l : List R) : listSeq l 0 = 1 :=
  convSeqList_zero _ fun f hf => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hf
    rfl

/-! ### The symbol behind the sequence

`convCoeff` is the Cauchy convolution, so `PowerSeries.mk` carries it to multiplication.  The
whole convolution algebra -- commutativity, associativity, the empty product -- then comes from
the ring structure of `R⟦X⟧` rather than from index manipulation, which is what a Padé
certificate has to connect to. -/

open PowerSeries in
theorem mk_convCoeff (a b : ℕ → R) :
    PowerSeries.mk (convCoeff a b) = PowerSeries.mk a * PowerSeries.mk b := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j =>
      (PowerSeries.coeff i) (PowerSeries.mk a) * (PowerSeries.coeff j) (PowerSeries.mk b))]
  simp only [PowerSeries.coeff_mk, convCoeff]
  rw [← Finset.sum_range_reflect (fun m => a m * b (n - m)) (n + 1)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  congr 2
  omega

open PowerSeries in
theorem mk_rootSeq (a : R) :
    PowerSeries.mk (rootSeq a) = 1 + (PowerSeries.C a : PowerSeries R) * PowerSeries.X := by
  ext n
  rw [PowerSeries.coeff_mk, rootSeq, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X]
  match n with
  | 0 => simp
  | 1 => simp
  | (m + 2) => simp

open PowerSeries in
theorem mk_convSeqList (fs : List (ℕ → R)) :
    PowerSeries.mk (convSeqList fs) = (fs.map PowerSeries.mk).prod := by
  induction fs with
  | nil => rw [convSeqList_nil, List.map_nil, List.prod_nil, mk_rootSeq]; simp
  | cons f fs ih => rw [convSeqList_cons, mk_convCoeff, ih, List.map_cons, List.prod_cons]


end RootFactors

/-! ## From every truncation to the semi-infinite matrix -/

section Bridge

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

omit [PartialOrder R] [IsOrderedRing R] in
/-- The semi-infinite Toeplitz matrix restricted to the first `n` indices is the truncation.
Both sides are `a (i - j)` below the diagonal and `0` above it. -/
theorem toeplitzMat_submatrix_eq_toeplitzLower (a : ℕ → R) (n : ℕ) :
    (toeplitzMat (extendZ a)).submatrix (Fin.val : Fin n → ℕ) Fin.val = toeplitzLower a n := by
  ext i j
  rw [Matrix.submatrix_apply, toeplitzMat_apply, toeplitzLower_apply]
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · rw [ite_eq_left hji, extendZ_of_nonneg _ (by omega)]
    congr 1
    omega
  · rw [ite_eq_right hji, extendZ_of_neg _ (by omega)]

/-- Nonnegative minors are closed under a list product, by Cauchy--Binet at each step. -/
theorem minorsNonneg_prod {n r : ℕ} {L : List (Matrix (Fin n) (Fin n) R)}
    (h : ∀ M ∈ L, Shields.MinorsNonneg r M) : Shields.MinorsNonneg r L.prod :=
  Shields.MinorsNonneg.listProd h

/-- **`MinorsNonneg` is closed under entrywise limits.**  A minor is a polynomial in the
entries by the Leibniz expansion, and `0 ≤ ·` is a closed condition. -/
theorem minorsNonneg_of_tendsto {n r : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ N, Shields.MinorsNonneg r (A N))
    (hlim : ∀ i j, Tendsto (fun N => A N i j) atTop (𝓝 (B i j))) :
    Shields.MinorsNonneg r B := by
  intro f g hf hg
  have hdet : Tendsto (fun N => ((A N).submatrix f g).det) atTop
      (𝓝 ((B.submatrix f g).det)) := by
    simp only [Matrix.det_apply]
    refine tendsto_finsetSum _ fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => hlim _ _)
  exact ge_of_tendsto' hdet fun N => hA N f g hf hg

omit [IsOrderedRing R] in
/-- **Nonnegativity at every truncation is total nonnegativity.**  A `k × k` minor selects
finitely many rows and columns, so it lies inside the window of size
`max(ρ, σ) + 1` and is a minor of that truncation. -/
theorem isTN_of_forall_minorsNonneg_toeplitzLower {a : ℕ → R}
    (h : ∀ n r : ℕ, Shields.MinorsNonneg r (toeplitzLower a n)) :
    IsTN (toeplitzMat (extendZ a)) := by
  classical
  intro k ρ σ hρ hσ
  -- a window containing every selected index
  set n : ℕ := (univ.sup fun i : Fin k => max (ρ i) (σ i)) + 1 with hn
  have hρn : ∀ i, ρ i < n := fun i =>
    lt_of_le_of_lt (le_trans (le_max_left _ (σ i)) (Finset.le_sup (f := fun i : Fin k =>
      max (ρ i) (σ i)) (mem_univ i))) (by omega)
  have hσn : ∀ i, σ i < n := fun i =>
    lt_of_le_of_lt (le_trans (le_max_right (ρ i) _) (Finset.le_sup (f := fun i : Fin k =>
      max (ρ i) (σ i)) (mem_univ i))) (by omega)
  set ρ' : Fin k → Fin n := fun i => ⟨ρ i, hρn i⟩ with hρ'
  set σ' : Fin k → Fin n := fun i => ⟨σ i, hσn i⟩ with hσ'
  have hρ'mono : StrictMono ρ' := fun a b hab => Fin.mk_lt_mk.mpr (hρ hab)
  have hσ'mono : StrictMono σ' := fun a b hab => Fin.mk_lt_mk.mpr (hσ hab)
  have hsub : (toeplitzMat (extendZ a)).submatrix ρ σ
      = (toeplitzLower a n).submatrix ρ' σ' := by
    rw [← toeplitzMat_submatrix_eq_toeplitzLower a n]
    rfl
  rw [hsub]
  exact h n k ρ' σ' (Shields.mem_increasingSelections.mpr hρ'mono)
    (Shields.mem_increasingSelections.mpr hσ'mono)

end Bridge

/-! ## The polynomial stratum -/

section Polynomial

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- Every minor of the truncated Toeplitz matrix of `∏(1 + x z)` is nonnegative: the matrix
is a product of bidiagonal root factors, and Cauchy--Binet propagates the property. -/
theorem minorsNonneg_toeplitzLower_listSeq {l : List R} (hl : ∀ x ∈ l, 0 ≤ x) (n r : ℕ) :
    Shields.MinorsNonneg r (toeplitzLower (listSeq l) n) := by
  rw [toeplitzLower_listSeq]
  refine minorsNonneg_prod fun M hM => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hM
  exact Shields.minorsNonneg_rootFactor (hl x hx) r n

/-- **`thm:Hausdorff-Toeplitz`, `(1) ⟹ (2)` at the polynomial stratum.**  The Toeplitz
matrix of the coefficient sequence of `∏_{x ∈ l}(1 + x z)`, every `x ≥ 0`, is totally
nonnegative.

This is the Aissen--Schoenberg--Whitney half of the classification, restricted to symbols
with no denominator and no exponential factor.  The Edrei direction — that total
nonnegativity forces a Schoenberg--Edrei factorization — is not proved anywhere in this
development. -/
theorem isTN_toeplitzMat_listSeq {l : List R} (hl : ∀ x ∈ l, 0 ≤ x) :
    IsTN (toeplitzMat (extendZ (listSeq l))) :=
  isTN_of_forall_minorsNonneg_toeplitzLower fun n r =>
    minorsNonneg_toeplitzLower_listSeq hl n r

omit [PartialOrder R] [IsOrderedRing R] in
/-- The coefficient sequence of a polynomial Schoenberg--Edrei symbol is a coefficient
sequence in the sense of `eq:SE-symbol`: padded by zeros on the negatives, and normalized. -/
theorem isCoeffSeq_extendZ_listSeq (l : List R) : IsCoeffSeq (extendZ (listSeq l)) :=
  isCoeffSeq_extendZ (listSeq_zero l)

end Polynomial

/-! ## The denominator factors

`1/(1 - b z)` is not a product of root factors with nonnegative parameters, so its total
nonnegativity is not a corollary of the previous section.  It does not need a new argument
either: the geometric Toeplitz matrix is the **checkerboard conjugate of the inverse** of the
root factor `1 + b z`, and `Shields.minorsNonneg_sigmaConj_inv` — Jacobi's complementary-minor
identity — already says that `Σ A⁻¹ Σ` inherits nonnegative minors from a nonsingular `A`
that has them.  The sign bookkeeping is exact: `(-1)^{i+j}(-b)^{i-j} = b^{i-j}` below the
diagonal, since `i + j` and `i - j` have the same parity. -/

section Geometric

/-- `(1 + b z)·1/(1 + b z) = 1` at the level of coefficient sequences. -/
theorem convCoeff_rootSeq_geomSeq (b : ℝ) :
    convCoeff (rootSeq b) (geomSeq (-b)) = rootSeq 0 := by
  funext n
  rw [rootSeq_zero_eq_delta]
  match n with
  | 0 => simp [convCoeff, rootSeq, geomSeq]
  | (k + 1) =>
      change convCoeff (rootSeq b) (geomSeq (-b)) (k + 1) = if k + 1 = 0 then (1 : ℝ) else 0
      rw [ite_eq_right (Nat.succ_ne_zero k), convCoeff, Finset.sum_range_succ,
          Finset.sum_range_succ]
      have hzero : ∀ i ∈ Finset.range k, rootSeq b (k + 1 - i) * geomSeq (-b) i = 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [rootSeq_of_two_le (by omega), zero_mul]
      rw [Finset.sum_eq_zero hzero, zero_add,
        show k + 1 - k = 1 from by omega, show k + 1 - (k + 1) = 0 from by omega,
        rootSeq_one, rootSeq_zero, one_mul, geomSeq_apply, geomSeq_apply, pow_succ]
      ring

/-- The geometric Toeplitz matrix is the inverse of the root factor at the negated
parameter. -/
theorem inv_rootFactor (b : ℝ) (n : ℕ) :
    (Shields.rootFactor b n)⁻¹ = toeplitzLower (geomSeq (-b)) n := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← toeplitzLower_rootSeq, toeplitzLower_mul, convCoeff_rootSeq_geomSeq,
    rootSeq_zero_eq_delta, toeplitzLower_one]

/-- **The checkerboard conjugate of that inverse is the geometric Toeplitz matrix itself.**
Below the diagonal `(-1)^{i+j}(-b)^{i-j} = b^{i-j}`; above it both sides vanish. -/
theorem sigmaConj_inv_rootFactor (b : ℝ) (n : ℕ) :
    Shields.sigmaConj ((Shields.rootFactor b n)⁻¹) = toeplitzLower (geomSeq b) n := by
  rw [inv_rootFactor]
  ext i j
  rw [Shields.sigmaConj_apply, toeplitzLower_apply, toeplitzLower_apply]
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · rw [ite_eq_left hji, ite_eq_left hji, geomSeq_apply, geomSeq_apply, neg_pow b,
      ← mul_assoc, ← pow_add,
      show (i : ℕ) + (j : ℕ) + ((i : ℕ) - (j : ℕ)) = 2 * (i : ℕ) from by omega, pow_mul]
    norm_num
  · rw [ite_eq_right hji, ite_eq_right hji, mul_zero]

/-- **The Toeplitz matrix of `1/(1 - b z)` has nonnegative minors** for `b ≥ 0`. -/
theorem minorsNonneg_toeplitzLower_geomSeq {b : ℝ} (hb : 0 ≤ b) (n r : ℕ) :
    Shields.MinorsNonneg r (toeplitzLower (geomSeq b) n) := by
  rw [← sigmaConj_inv_rootFactor]
  refine Shields.minorsNonneg_sigmaConj_inv (fun r => Shields.minorsNonneg_rootFactor hb r n)
    ?_ r
  rw [Shields.det_rootFactor]
  exact one_pos

end Geometric

/-! ## The exponential factor

`e^{γz}` is not rational, so neither of the previous two sections reaches it.  It is the
entrywise limit of `(1 + γz/N)^N`, whose coefficient sequence is the binomial one and whose
Toeplitz matrix is a product of `N` root factors at the nonnegative parameter `γ/N`.  Since
`MinorsNonneg` is a closed condition -- a minor is a polynomial in the entries, and `0 ≤ ·`
is closed -- the limit inherits it.

The limit is elementary because the shift is nilpotent on the truncation, so only finitely
many coefficients matter and `C(N,k)(γ/N)^k → γ^k/k!` entry by entry.  Written as
`∏_{i<k}(1 - i/N) / k!`, which is what `Nat.descFactorial_eq_prod_range` gives. -/

section Exponential

/-- Convolution against a root sequence is the two-term recursion `g_k + x·g_{k-1}`. -/
theorem convCoeff_rootSeq_zero {R : Type*} [CommRing R] (x : R) (g : ℕ → R) :
    convCoeff (rootSeq x) g 0 = g 0 := by
  simp [convCoeff, rootSeq]

theorem convCoeff_rootSeq_succ {R : Type*} [CommRing R] (x : R) (g : ℕ → R) (k : ℕ) :
    convCoeff (rootSeq x) g (k + 1) = g (k + 1) + x * g k := by
  rw [convCoeff, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∀ i ∈ Finset.range k, rootSeq x (k + 1 - i) * g i = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [rootSeq_of_two_le (by omega), zero_mul]
  rw [Finset.sum_eq_zero hzero, zero_add, show k + 1 - k = 1 from by omega,
    show k + 1 - (k + 1) = 0 from by omega, rootSeq_one, rootSeq_zero, one_mul]
  ring

/-- **The coefficients of `(1 + x z)^N` are the binomial coefficients.**  Pascal's recursion
is exactly the convolution recursion above. -/
theorem listSeq_replicate {R : Type*} [CommRing R] (x : R) (N : ℕ) :
    ∀ k : ℕ, listSeq (List.replicate N x) k = (N.choose k : R) * x ^ k := by
  induction N with
  | zero =>
      intro k
      match k with
      | 0 => simp [listSeq]
      | (m + 1) => simp [listSeq, rootSeq]
  | succ N ih =>
      intro k
      rw [List.replicate_succ, listSeq_cons]
      match k with
      | 0 => rw [convCoeff_rootSeq_zero, ih 0]; simp
      | (m + 1) =>
          rw [convCoeff_rootSeq_succ, ih (m + 1), ih m, Nat.choose_succ_succ' N m]
          push_cast
          ring

/-- The coefficient sequence of `e^{γ z}`: the divided powers. -/
noncomputable def expSeq (g : ℝ) : ℕ → ℝ := fun k => g ^ k / (k).factorial

@[simp] theorem expSeq_zero (g : ℝ) : expSeq g 0 = 1 := by simp [expSeq]

/-- **`C(N,k)(γ/N)^k → γ^k/k!`.**  The binomial coefficient over `N^k` is
`∏_{i<k}(1 - i/N)/k!`, and every factor tends to `1`. -/
theorem tendsto_listSeq_replicate (g : ℝ) (k : ℕ) :
    Tendsto (fun N : ℕ => listSeq (List.replicate N (g / N)) k) atTop (𝓝 (expSeq g k)) := by
  have hprod : Tendsto (fun N : ℕ => ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (N : ℝ)))
      atTop (𝓝 1) := by
    have h : Tendsto (fun N : ℕ => ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (N : ℝ)))
        atTop (𝓝 (∏ _i ∈ Finset.range k, (1 : ℝ))) := by
      refine tendsto_finsetProd _ fun i _ => ?_
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ))
    simpa using h
  have hev : ∀ᶠ N : ℕ in atTop, (fun N : ℕ => ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (N : ℝ)))
      N * expSeq g k = listSeq (List.replicate N (g / N)) k := by
    filter_upwards [eventually_ge_atTop (max k 1)] with N hN
    have hNk : k ≤ N := le_trans (le_max_left _ _) hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdesc : ((N.descFactorial k : ℕ) : ℝ) = ∏ i ∈ Finset.range k, ((N : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact Nat.cast_sub (by omega)
    have hch : ((N.choose k : ℕ) : ℝ) * (k.factorial : ℝ) = ∏ i ∈ Finset.range k,
        ((N : ℝ) - (i : ℝ)) := by
      rw [← hdesc, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      ring
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hsplit : ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (N : ℝ))
        = (∏ i ∈ Finset.range k, ((N : ℝ) - (i : ℝ))) / (N : ℝ) ^ k := by
      have hterm : ∀ i : ℕ, (1 : ℝ) - (i : ℝ) / (N : ℝ) = ((N : ℝ) - (i : ℝ)) / (N : ℝ) :=
        fun i => by field_simp
      simp only [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    have hchoose : ((N.choose k : ℕ) : ℝ)
        = (∏ i ∈ Finset.range k, ((N : ℝ) - (i : ℝ))) / (k.factorial : ℝ) := by
      rw [eq_div_iff hfac]
      exact hch
    rw [listSeq_replicate, expSeq, hsplit, hchoose, div_pow]
    field_simp
  have hlim : Tendsto (fun N : ℕ =>
      (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (N : ℝ))) * expSeq g k) atTop (𝓝 (expSeq g k)) := by
    simpa using hprod.mul (tendsto_const_nhds (x := expSeq g k))
  exact Tendsto.congr' hev hlim

/-- **The Toeplitz matrix of `e^{γz}` has nonnegative minors** for `γ ≥ 0`: it is the entrywise
limit of products of root factors, and `MinorsNonneg` is closed. -/
theorem minorsNonneg_toeplitzLower_expSeq {g : ℝ} (hg : 0 ≤ g) (n r : ℕ) :
    Shields.MinorsNonneg r (toeplitzLower (expSeq g) n) := by
  refine minorsNonneg_of_tendsto
    (A := fun N => toeplitzLower (listSeq (List.replicate N (g / N))) n)
    (fun N => minorsNonneg_toeplitzLower_listSeq ?_ n r) ?_
  · intro x hx
    rw [List.eq_of_mem_replicate hx]
    positivity
  · intro i j
    rw [toeplitzLower_apply]
    by_cases hji : (j : ℕ) ≤ (i : ℕ)
    · simp only [toeplitzLower_apply, ite_eq_left hji]
      exact tendsto_listSeq_replicate g _
    · simp only [toeplitzLower_apply, ite_eq_right hji]
      exact tendsto_const_nhds

end Exponential

/-! ## The rational stratum -/

section Rational

/-- The coefficient sequence of a rational Schoenberg--Edrei symbol
`D(z) = ∏_{x ∈ num}(1 + x z) / ∏_{y ∈ den}(1 - y z)`. -/
def edreiSeq (num den : List ℝ) : ℕ → ℝ :=
  convSeqList (num.map rootSeq ++ den.map geomSeq)

@[simp] theorem edreiSeq_zero (num den : List ℝ) : edreiSeq num den 0 = 1 :=
  convSeqList_zero _ fun f hf => by
    rcases List.mem_append.mp hf with h | h
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp h; rfl
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp h; rfl

/-- Every minor of every truncation is nonnegative: the truncation is a product of root
factors and geometric factors, and Cauchy--Binet propagates the property across the
product. -/
theorem minorsNonneg_toeplitzLower_edreiSeq {num den : List ℝ}
    (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y) (n r : ℕ) :
    Shields.MinorsNonneg r (toeplitzLower (edreiSeq num den) n) := by
  rw [edreiSeq, toeplitzLower_convSeqList]
  refine minorsNonneg_prod fun M hM => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hM
  rcases List.mem_append.mp hf with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    rw [toeplitzLower_rootSeq]
    exact Shields.minorsNonneg_rootFactor (hnum x hx) r n
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact minorsNonneg_toeplitzLower_geomSeq (hden y hy) n r

/-- **`thm:Hausdorff-Toeplitz`, `(1) ⟹ (2)` at the rational stratum.**  The Toeplitz matrix
of the coefficient sequence of `∏(1 + x z) / ∏(1 - y z)`, every parameter nonnegative, is
totally nonnegative.

This is the Aissen--Schoenberg--Whitney half of the classification for symbols with no
exponential factor and finitely many parameters.  What is still absent is the factor
`e^{γz}` — its Toeplitz matrix is the divided-power sequence `γ^{i-j}/(i-j)!` — and the
passage to infinite products, which needs a limit argument.  The Edrei direction,
`(2) ⟹ (1)`, is untouched: that is the classification the paper cites to [Aissen1952]. -/
theorem isTN_toeplitzMat_edreiSeq {num den : List ℝ}
    (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y) :
    IsTN (toeplitzMat (extendZ (edreiSeq num den))) :=
  isTN_of_forall_minorsNonneg_toeplitzLower fun n r =>
    minorsNonneg_toeplitzLower_edreiSeq hnum hden n r

theorem isCoeffSeq_extendZ_edreiSeq (num den : List ℝ) :
    IsCoeffSeq (extendZ (edreiSeq num den)) :=
  isCoeffSeq_extendZ (edreiSeq_zero num den)

/-! ### The rational symbol, division-free

`powerSeries_edreiSeq` says what `edreiSeq` is the expansion of, in the form `Q · D = P`: no
power-series inverse appears, and the denominator factors are handled by `mk_geomSeq_mul`,
which is `convCoeff_rootSeq_geomSeq` read through `mk`. -/

open PowerSeries in
theorem mk_geomSeq_mul (b : ℝ) :
    (1 - (PowerSeries.C b : PowerSeries ℝ) * PowerSeries.X) * PowerSeries.mk (geomSeq b) = 1 := by
  have h := congrArg PowerSeries.mk (convCoeff_rootSeq_geomSeq (-b))
  rw [mk_convCoeff, mk_rootSeq, mk_rootSeq] at h
  simpa [neg_neg, sub_eq_add_neg, map_neg] using h

open PowerSeries in
theorem powerSeries_edreiSeq (num den : List ℝ) :
    (den.map fun b => 1 - (PowerSeries.C b : PowerSeries ℝ) * PowerSeries.X).prod
        * PowerSeries.mk (edreiSeq num den)
      = (num.map fun a => 1 + (PowerSeries.C a : PowerSeries ℝ) * PowerSeries.X).prod := by
  have hpair : (den.map fun b => 1 - (PowerSeries.C b : PowerSeries ℝ) * PowerSeries.X).prod
      * (den.map fun b => PowerSeries.mk (geomSeq b)).prod = 1 := by
    rw [← List.prod_map_mul,
      show (den.map fun b => (1 - (PowerSeries.C b : PowerSeries ℝ) * PowerSeries.X)
            * PowerSeries.mk (geomSeq b)) = den.map fun _ => (1 : PowerSeries ℝ) from
        List.map_congr_left fun b _ => mk_geomSeq_mul b]
    simp
  rw [edreiSeq, mk_convSeqList, List.map_append, List.prod_append, List.map_map, List.map_map,
    show ((PowerSeries.mk ∘ rootSeq) : ℝ → PowerSeries ℝ)
        = fun a => 1 + (PowerSeries.C a : PowerSeries ℝ) * PowerSeries.X from
      funext fun a => mk_rootSeq a]
  calc (den.map fun b => 1 - (PowerSeries.C b : PowerSeries ℝ) * PowerSeries.X).prod
        * ((num.map fun a => 1 + (PowerSeries.C a : PowerSeries ℝ) * PowerSeries.X).prod
            * (den.map (PowerSeries.mk ∘ geomSeq)).prod)
      = ((den.map fun b => 1 - (PowerSeries.C b : PowerSeries ℝ) * PowerSeries.X).prod
            * (den.map fun b => PowerSeries.mk (geomSeq b)).prod)
          * (num.map fun a => 1 + (PowerSeries.C a : PowerSeries ℝ) * PowerSeries.X).prod := by
        simp only [Function.comp_def]; ring
    _ = _ := by rw [hpair, one_mul]


end Rational

/-! ## The full finite Schoenberg--Edrei symbol -/

section FiniteEdrei

/-- Convolving with `δ₀` changes nothing, so the exponential factor at `γ = 0` drops out. -/
theorem convCoeff_rootSeq_zero_left {R : Type*} [CommRing R] (g : ℕ → R) :
    convCoeff (rootSeq (0 : R)) g = g := by
  funext k
  match k with
  | 0 => exact convCoeff_rootSeq_zero 0 g
  | (m + 1) => rw [convCoeff_rootSeq_succ, zero_mul, add_zero]

/-- The coefficient sequence of a finite Schoenberg--Edrei symbol
`D(z) = e^{γ z} ∏_{x ∈ num}(1 + x z) / ∏_{y ∈ den}(1 - y z)`. -/
noncomputable def seSeq (gam : ℝ) (num den : List ℝ) : ℕ → ℝ :=
  convSeqList (expSeq gam :: (num.map rootSeq ++ den.map geomSeq))

@[simp] theorem seSeq_zero (gam : ℝ) (num den : List ℝ) : seSeq gam num den 0 = 1 :=
  convSeqList_zero _ fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h
    · exact expSeq_zero gam
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp h; rfl
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp h; rfl

/-- At `γ = 0` the exponential factor is `δ₀` and the symbol is the rational one. -/
theorem seSeq_zero_gam (num den : List ℝ) : seSeq 0 num den = edreiSeq num den := by
  have hexp : expSeq (0 : ℝ) = rootSeq (0 : ℝ) := by
    funext k
    match k with
    | 0 => simp [expSeq, rootSeq]
    | (m + 1) => simp [expSeq, rootSeq]
  rw [seSeq, hexp, convSeqList_cons, convCoeff_rootSeq_zero_left, edreiSeq]

theorem minorsNonneg_toeplitzLower_seSeq {gam : ℝ} {num den : List ℝ} (hgam : 0 ≤ gam)
    (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y) (n r : ℕ) :
    Shields.MinorsNonneg r (toeplitzLower (seSeq gam num den) n) := by
  rw [seSeq, toeplitzLower_convSeqList]
  refine minorsNonneg_prod fun M hM => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hM
  rcases List.mem_cons.mp hf with rfl | h
  · exact minorsNonneg_toeplitzLower_expSeq hgam n r
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      rw [toeplitzLower_rootSeq]
      exact Shields.minorsNonneg_rootFactor (hnum x hx) r n
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact minorsNonneg_toeplitzLower_geomSeq (hden y hy) n r

/-- **`thm:Hausdorff-Toeplitz`, `(1) ⟹ (2)` for every finite Schoenberg--Edrei symbol.**  The
Toeplitz matrix of the coefficient sequence of `e^{γz} ∏(1 + x z)/∏(1 - y z)`, every parameter
nonnegative, is totally nonnegative.

This is the Aissen--Schoenberg--Whitney half of the classification, complete for finitely many
parameters: all three factor types are covered, each for its own reason -- a root factor is
bidiagonal, a denominator factor is a checkerboard-conjugated inverse, and the exponential is
a limit of products of root factors.  What is still absent is the passage to **infinite**
products, where the symbol's convergence has to be established before its Toeplitz matrix is
even defined.  The Edrei direction `(2) ⟹ (1)` is untouched: that is the classification the
paper cites to [Aissen1952]. -/
theorem isTN_toeplitzMat_seSeq {gam : ℝ} {num den : List ℝ} (hgam : 0 ≤ gam)
    (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y) :
    IsTN (toeplitzMat (extendZ (seSeq gam num den))) :=
  isTN_of_forall_minorsNonneg_toeplitzLower fun n r =>
    minorsNonneg_toeplitzLower_seSeq hgam hnum hden n r

theorem isCoeffSeq_extendZ_seSeq (gam : ℝ) (num den : List ℝ) :
    IsCoeffSeq (extendZ (seSeq gam num den)) :=
  isCoeffSeq_extendZ (seSeq_zero gam num den)

/-- **Littlewood--Richardson positivity for every finite Schoenberg--Edrei symbol.**  Total
nonnegativity gives the skew tests directly, so `SkewNonnegOfStraight` -- the one input the leg
`(3) ⟹ (2)` is conditional on -- is a theorem on the whole finite-parameter class, and
`(2) ⟺ (3)` is unconditional there.  As on the rational stratum this reaches the conclusion
without the expansion `s_{λ/ν} = Σ_κ c^λ_{νκ} s_κ` rather than proving it. -/
theorem skewNonnegOfStraight_seSeq {gam : ℝ} {num den : List ℝ} (hgam : 0 ≤ gam)
    (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y) :
    SkewNonnegOfStraight (extendZ (seSeq gam num den)) :=
  fun _ _ lam nu hlam hnu hle =>
    skewJacobiTrudi_nonneg_of_isTN (isTN_toeplitzMat_seSeq hgam hnum hden) lam nu hlam hnu hle

theorem jacobiTrudi_nonneg_seSeq {gam : ℝ} {num den : List ℝ} (hgam : 0 ≤ gam)
    (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y) {r : ℕ} (lam : Fin r → ℕ)
    (hlam : Antitone lam) :
    0 ≤ jacobiTrudi (extendZ (seSeq gam num den)) fun i => (lam i : ℤ) :=
  jacobiTrudi_nonneg_of_isTN (isTN_toeplitzMat_seSeq hgam hnum hden) lam hlam

/-- `(2) ⟺ (3)` unconditionally for every finite Schoenberg--Edrei symbol. -/
theorem isTN_iff_forall_jacobiTrudi_nonneg_seSeq {gam : ℝ} {num den : List ℝ} (hgam : 0 ≤ gam)
    (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y) :
    IsTN (toeplitzMat (extendZ (seSeq gam num den))) ↔
      ∀ (r : ℕ) (lam : Fin r → ℕ), Antitone lam →
        0 ≤ jacobiTrudi (extendZ (seSeq gam num den)) fun i => (lam i : ℤ) :=
  isTN_iff_forall_jacobiTrudi_nonneg (isCoeffSeq_extendZ_seSeq gam num den)
    (skewNonnegOfStraight_seSeq hgam hnum hden)

end FiniteEdrei

/-! ## What this does to the Littlewood--Richardson gap -/

section SkewTests

variable {num den : List ℝ}

/-- **`thm:Hausdorff-Toeplitz`, `(2) ⟹ (3)` on the rational stratum**, unconditionally:
every straight Schur test of a rational Schoenberg--Edrei symbol is nonnegative. -/
theorem jacobiTrudi_nonneg_edreiSeq (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y)
    {r : ℕ} (lam : Fin r → ℕ) (hlam : Antitone lam) :
    0 ≤ jacobiTrudi (extendZ (edreiSeq num den)) fun i => (lam i : ℤ) :=
  jacobiTrudi_nonneg_of_isTN (isTN_toeplitzMat_edreiSeq hnum hden) lam hlam

/-- **Littlewood--Richardson positivity holds outright on the rational stratum.**

`SkewNonnegOfStraight` is the one input the leg `(3) ⟹ (2)` of `thm:Hausdorff-Toeplitz` is
conditional on, and the paper reaches it through the expansion
`s_{λ/ν} = Σ_κ c^λ_{νκ} s_κ` with `c^λ_{νκ} ∈ ℕ₀`.  For a symbol in this class the expansion
is not needed: `isTN_toeplitzMat_edreiSeq` gives total nonnegativity outright, and a skew
Jacobi--Trudi determinant of a totally nonnegative Toeplitz matrix is one of its minors
(`skewJacobiTrudi_nonneg_of_isTN`).

So the hypothesis is not merely non-vacuous -- `skewNonnegOfStraight_delta` already showed
that at `D ≡ 1` -- but satisfied on the whole rational stratum, and
`isTN_iff_forall_jacobiTrudi_nonneg` is unconditional there.  Mathlib still carries no
Littlewood--Richardson coefficients, and nothing here supplies them: this route reaches the
conclusion without the expansion rather than proving it, so it says nothing about a symbol
outside the class. -/
theorem skewNonnegOfStraight_edreiSeq (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y) :
    SkewNonnegOfStraight (extendZ (edreiSeq num den)) :=
  fun _ _ lam nu hlam hnu hle =>
    skewJacobiTrudi_nonneg_of_isTN (isTN_toeplitzMat_edreiSeq hnum hden) lam nu hlam hnu hle

/-- `(2) ⟺ (3)` unconditionally on the rational stratum. -/
theorem isTN_iff_forall_jacobiTrudi_nonneg_edreiSeq
    (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y) :
    IsTN (toeplitzMat (extendZ (edreiSeq num den))) ↔
      ∀ (r : ℕ) (lam : Fin r → ℕ), Antitone lam →
        0 ≤ jacobiTrudi (extendZ (edreiSeq num den)) fun i => (lam i : ℤ) :=
  isTN_iff_forall_jacobiTrudi_nonneg (isCoeffSeq_extendZ_edreiSeq num den)
    (skewNonnegOfStraight_edreiSeq hnum hden)

/-- The polynomial stratum is the case with no denominator. -/
theorem edreiSeq_nil_right (l : List ℝ) : edreiSeq l [] = listSeq l := by
  rw [edreiSeq, listSeq, List.map_nil, List.append_nil]

end SkewTests

/-! ## The converse in degree two

For a symbol of degree at most two the Aissen--Schoenberg--Whitney implication reverses: total
nonnegativity of `T` forces the symbol to split into linear factors with nonnegative roots.  The
argument runs through the reciprocal series (`Shields.minorsNonneg_quadCoeff_iff`); the two
lemmas here only move between the semi-infinite matrix and its truncations, and between
`listSeq` and the shared `Shields.rootProdCoeff`.

Degree two is where the elementary route stops.  Nonnegativity of the alternated reciprocal
coefficients is strictly weaker in higher degree: `1 + z + z² + z³` has reciprocal
`1 - z + z⁴ - z⁵ + ⋯`, whose alternated coefficients are all nonnegative, while the `2 × 2` minor
of its Toeplitz matrix on rows `{1,2}` and columns `{0,1}` equals `-1`. -/

section Quadratic

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

omit [IsOrderedRing R] in
/-- The converse of `EdreiRecon.isTN_of_forall_minorsNonneg_toeplitzLower`: a minor of the
truncation of size `n` is a minor of the semi-infinite matrix, read at the same indices. -/
theorem minorsNonneg_toeplitzLower_of_isTN {a : ℕ → R}
    (h : IsTN (toeplitzMat (extendZ a))) (n r : ℕ) :
    Shields.MinorsNonneg r (toeplitzLower a n) := by
  intro f g hf hg
  have hfm : StrictMono fun i : Fin r => (f i : ℕ) := fun x y hxy =>
    Fin.lt_def.mp (Shields.mem_increasingSelections.mp hf hxy)
  have hgm : StrictMono fun i : Fin r => (g i : ℕ) := fun x y hxy =>
    Fin.lt_def.mp (Shields.mem_increasingSelections.mp hg hxy)
  have hd := h r (fun i => (f i : ℕ)) (fun i => (g i : ℕ)) hfm hgm
  have hsub : (toeplitzMat (extendZ a)).submatrix (fun i : Fin r => (f i : ℕ))
      (fun i : Fin r => (g i : ℕ)) = (toeplitzLower a n).submatrix f g := by
    rw [← toeplitzMat_submatrix_eq_toeplitzLower a n]
    rfl
  rwa [hsub] at hd

omit [PartialOrder R] [IsOrderedRing R] in
/-- A root factor's coefficient sequence is the shared quadratic with vanishing square term. -/
theorem rootSeq_eq_quadCoeff (x : R) : rootSeq x = Shields.quadCoeff x 0 := by
  funext m
  rw [rootSeq, Shields.quadCoeff]
  split_ifs <;> rfl

omit [PartialOrder R] [IsOrderedRing R] in
/-- `listSeq` on a pair agrees with the shared `Shields.rootProdCoeff`. -/
theorem listSeq_pair (y₁ y₂ : R) : listSeq [y₁, y₂] = Shields.rootProdCoeff [y₁, y₂] := by
  rw [Shields.rootProdCoeff_cons, Shields.rootProdCoeff_singleton, listSeq_cons, listSeq_cons,
    listSeq_nil, rootSeq_zero_eq_delta, Shields.convCoeff_delta_right, rootSeq_eq_quadCoeff,
    rootSeq_eq_quadCoeff]

/-- **The Aissen--Schoenberg--Whitney equivalence in degree two.**  For the symbol
`1 + p z + q z²` the semi-infinite Toeplitz matrix is totally nonnegative exactly when the symbol
is a product of two linear factors with nonnegative roots, i.e. exactly when `p, q ≥ 0` and
`4q ≤ p²`.  The forward leg is the Edrei direction, proved here for degree two. -/
theorem isTN_toeplitzMat_quadCoeff_iff {p q : ℝ} :
    IsTN (toeplitzMat (extendZ (Shields.quadCoeff p q))) ↔
      ∃ y₁ y₂ : ℝ, 0 ≤ y₁ ∧ 0 ≤ y₂ ∧ Shields.quadCoeff p q = listSeq [y₁, y₂] := by
  constructor
  · intro h
    obtain ⟨y₁, y₂, hy₁, hy₂, he⟩ :=
      Shields.minorsNonneg_quadCoeff_iff.mp fun n r => minorsNonneg_toeplitzLower_of_isTN h n r
    exact ⟨y₁, y₂, hy₁, hy₂, by rw [he, listSeq_pair]⟩
  · rintro ⟨y₁, y₂, hy₁, hy₂, he⟩
    refine isTN_of_forall_minorsNonneg_toeplitzLower fun n r => ?_
    exact Shields.minorsNonneg_quadCoeff_iff.mpr ⟨y₁, y₂, hy₁, hy₂, by rw [he, listSeq_pair]⟩ n r

end Quadratic

/-! ## The characteristic root of a totally nonnegative symbol

The classical Aissen--Schoenberg--Whitney argument locates a real root of the symbol's denominator
with Pringsheim's theorem.  `Shields.exists_nonneg_root_of_minorsNonneg_rec` reaches the same root
from log-concavity of the alternated reciprocal coefficients, which is a `2 \times 2` Toeplitz
minor; this is that statement in the vocabulary used here.
-/

section CharacteristicRoot

/-- **A totally nonnegative symbol has a nonnegative characteristic root.**  If the alternated
coefficients of the reciprocal of a totally nonnegative symbol are strictly positive and satisfy a
linear recursion of order `n`, then that recursion's characteristic polynomial has a nonnegative
real root.  Strict positivity is not removable: a nonnegative log-concave sequence with zeros can
have a characteristic polynomial with no nonnegative real root of the ratio kind. -/
theorem exists_nonneg_root_of_isTN {a : ℕ → ℝ} {n : ℕ} {p : ℕ → ℝ} (ha : a 0 = 1)
    (h : IsTN (toeplitzMat (extendZ a)))
    (hpos : ∀ k, 0 < Shields.altSeq (Shields.recipCoeff a) k)
    (hrec : ∀ k, Shields.altSeq (Shields.recipCoeff a) (k + n)
      = ∑ i ∈ Finset.range n, p i * Shields.altSeq (Shields.recipCoeff a) (k + i)) :
    ∃ L : ℝ, 0 ≤ L ∧ L ^ n = ∑ i ∈ Finset.range n, p i * L ^ i :=
  Shields.exists_nonneg_root_of_minorsNonneg_rec hpos
    (fun m => Shields.minorsNonneg_toeplitzLower_altSeq ha (Shields.convCoeff_recipCoeff ha)
      (fun r => minorsNonneg_toeplitzLower_of_isTN h m r) 2) hrec

end CharacteristicRoot

/-! ## Non-vacuity

The class is not empty and the sequence is not a formal placeholder: these are the
coefficients the symbols actually have. -/

section Witnesses

/-- `(1 + z)(1 + 2z) = 1 + 3z + 2z²`. -/
example : listSeq [(1 : ℝ), 2] 1 = 3 := by
  norm_num [listSeq, convSeqList, convCoeff, rootSeq, Finset.sum_range_succ]

example : listSeq [(1 : ℝ), 2] 2 = 2 := by
  norm_num [listSeq, convSeqList, convCoeff, rootSeq, Finset.sum_range_succ]

example : listSeq [(1 : ℝ), 2] 3 = 0 := by
  norm_num [listSeq, convSeqList, convCoeff, rootSeq, Finset.sum_range_succ]

/-- `(1 + 2z)(1 + 3z)(1 + 5z) = 1 + 10z + 31z² + 30z³`. -/
example : listSeq [(2 : ℝ), 3, 5] 2 = 31 := by
  norm_num [listSeq, convSeqList, convCoeff, rootSeq, Finset.sum_range_succ]

/-- `1/(1 - 2z) = 1 + 2z + 4z² + 8z³ + ⋯`. -/
example : edreiSeq [] [(2 : ℝ)] 3 = 8 := by
  norm_num [edreiSeq, convSeqList, convCoeff, geomSeq, rootSeq, Finset.sum_range_succ]

/-- `(1 + z)/(1 - 2z) = 1 + 3z + 6z² + 12z³ + ⋯`. -/
example : edreiSeq [(1 : ℝ)] [(2 : ℝ)] 2 = 6 := by
  norm_num [edreiSeq, convSeqList, convCoeff, geomSeq, rootSeq, Finset.sum_range_succ]

example : edreiSeq [(1 : ℝ)] [(2 : ℝ)] 3 = 12 := by
  norm_num [edreiSeq, convSeqList, convCoeff, geomSeq, rootSeq, Finset.sum_range_succ]

/-- `e^{2z} = 1 + 2z + 2z² + (4/3)z³ + ⋯`. -/
example : expSeq (2 : ℝ) 3 = 4 / 3 := by norm_num [expSeq, Nat.factorial]

/-- `(1 + xz)^N` has the binomial coefficients: `(1+z)^4` has `C(4,2) = 6` at `z²`. -/
example : listSeq (List.replicate 4 (1 : ℝ)) 2 = 6 := by
  rw [listSeq_replicate, show Nat.choose 4 2 = 6 from by decide]
  norm_num

end Witnesses

end EdreiRecon
