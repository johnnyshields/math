import EdreiRecon.MomentToeplitz
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.PowerSeries.Basic
import Shields.LinearAlgebra.Matrix.Determinant.PrincipalMinors

/-!
# Möbius rigidity and the mixed second staircase determinant

[COPIED] from edrei-spectral-classification/lean/EdreiClass/MobiusInvolution.lean

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §2.3 `thm:mobius-rigidity`,
in the matrix conventions of §2.1 (`eq:candD`, `eq:pencil-matrix`), together with the
algebraic content of `cor:variance-defect` in §3.3.

The Möbius family of `thm:mobius-rigidity`(4) is `D(z) = (1+αz)/(1-βz)`, whose
coefficients are `d_0 = 1` and `d_m = β^{m-1}(α+β)` for `m ≥ 1` (`mobiusCoeff`,
certified as that expansion by the power-series identity `mobiusSeries_mul_eq`).  Two
consequences are pure algebra and are proved here for every commutative ring:

* `(4) ⟹ (1)`: `d_2^2 - d_1 d_3 = 0` (`mobius_hook_eq_zero`), and more generally every
  `2×2` Hankel `d_m^2 - d_{m-1}d_{m+1}` past `m = 1` vanishes (`mobiusCoeff_hook`);
* `(4) ⟹ (3)` and `(4) ⟹ (2)`: rows `0` and `1` of `T_{n,2}` are proportional and
  carry no entry of `S_n^2`, so `det(T_{n,2} + qS_n^2) = 0` for every `n ≥ 2` and every
  `q` (`det_mixedStaircase_mobius`), and likewise for the pencil `pT_{n,2}+(1-p)S_n^2`
  of `eq:pencil-matrix` (`det_pencil_two_mobius`).

The `q`-dependence of `thm:mobius-rigidity`(2) is packaged as the polynomial
`mixedStaircasePoly`, `det(T_{n,2} + qS_n^2)` over `R[q]`.  Its two extreme
coefficients are identified in closed form for **every** `n`:

* `coeff_zero_mixedStaircasePoly`: the constant term is `Δ_{n,2} = det T_{n,2}`;
* `natDegree_mixedStaircasePoly_le`: `deg_q ≤ n - 2`, the summation range of the
  paper's expansion `Σ_{r=0}^{n-2} a_{n,r} q^r`;
* `coeff_mixedStaircasePoly_top`: the coefficient at that top degree is exactly the
  Hankel `d_n^2 - d_{n-1}d_{n+1}`, so `thm:mobius-rigidity`(1) is the leading
  coefficient at `n = 2` and, at every `n`, the vanishing of the whole polynomial
  forces the Hankel at that `n` (`hankel_eq_zero_of_mixedStaircasePoly_eq_zero`).

That last reading closes `(3) ⟹ (1)` at every `n` over an infinite integral domain
(`hankel_eq_zero_of_det_mixedStaircase_eq_zero`), the hypothesis being (3)'s "for every
`q`".  Condition (2) asks only for *some* `q > 0`, which at `n = 2` is already enough
because the polynomial is constant there (`det_mixedStaircase_two`), and at `n > 2` is
not: one root of a nonzero polynomial carries no information, and it is the strict
positivity of the mixed determinant off the stratum, not algebra, that closes it.

The top coefficient comes from `det_shiftTwoCols`, which evaluates the determinant of
a matrix whose leading columns are the shifted unit vectors `e_2, …, e_{n+1}`: only the
two trailing columns survive, in a `2×2` Hankel.  That is the general-`n` statement
behind the concrete `n = 2, 3, 4` expansions of `det_mixedStaircase_two`,
`det_mixedStaircase_three` and `det_mixedStaircase_four`, which are kept because they
are the paper's displayed forms.

The reverse implications `(1) ⟹ (4)` and `(2) ⟹ (1)` are statements about the
Schoenberg--Edrei class — the first needs the classification, the second needs strict
positivity of the mixed determinant off the stratum — and neither is stated here.

Provenance.  The Möbius coefficient sequence, the proportionality argument, the
`q`-degree bound and the `n = 2, 3, 4` expansions come from the source file, restated
in the matrix convention this tree already carries.  The source works with
`symbolWindow` and its own `shiftPow`, which are `T_{n,k}^{\mathsf T}` and
`(S_n^k)^{\mathsf T}`; the blocks here are `momentToeplitz` and `shiftPow` of
`MomentToeplitz`, which are `T_{n,k}` and `S_n^k` as `eq:pencil-matrix` writes them.
Determinants are transpose-invariant, so the statements are the same, and what is
column proportionality there is row proportionality here.  New here: `det_shiftTwoCols`
and the general-`n` results built on it, `coeff_zero_mixedStaircasePoly`,
`hankel_eq_zero_of_det_mixedStaircase_eq_zero`, `mixedStaircasePoly_mobius`, the two
polynomial coefficient lemmas of `CoeffAux`, and the `n = 2, 3, 4` cross-checks.

Sorry-free.
-/

namespace EdreiRecon

export Shields (det_eq_zero_of_col_eq_smul det_eq_zero_of_row_eq_smul)

open Finset Matrix Polynomial

/-! ### Two polynomial coefficient lemmas -/

section CoeffAux

variable {R : Type*} [CommRing R]

/-- The coefficient of `p * q` at the sum of two degree bounds is the product of the
coefficients at those bounds: every other term of the convolution overshoots one of
the two bounds. -/
theorem coeff_mul_of_natDegree_le {p q : R[X]} {a b : ℕ} (hp : p.natDegree ≤ a)
    (hq : q.natDegree ≤ b) : (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  classical
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    have hsum : i + j = a + b := Finset.mem_antidiagonal.mp hij
    rcases lt_or_ge a i with hi | hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hi), zero_mul]
    · have hia : i ≠ a := fun h => hne (Prod.ext h (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt hq (by omega : b < j)), mul_zero]
  · intro h
    simp at h

/-- The `Finset` form of `coeff_mul_of_natDegree_le`, with a bound per factor.
Mathlib's `Polynomial.coeff_prod_of_natDegree_le` asks for one bound shared by every
factor, which the mixed staircase does not have: its two trailing columns are constant
in `q` and the rest are linear. -/
theorem coeff_prod_of_natDegree_le_sum {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (b : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ b i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, b i) = ∏ i ∈ s, (f i).coeff (b i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      have hmem : ∀ i ∈ s, (f i).natDegree ≤ b i := fun i hi =>
        h i (Finset.mem_cons_of_mem hi)
      have hprod : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, b i :=
        le_trans (Polynomial.natDegree_prod_le _ _) (Finset.sum_le_sum hmem)
      rw [Finset.prod_cons, Finset.sum_cons, Finset.prod_cons,
        coeff_mul_of_natDegree_le (h a (Finset.mem_cons_self a s)) hprod, ih hmem]

end CoeffAux

/-! ### The Möbius coefficient sequence

`thm:mobius-rigidity`(4).  `D(z) = (1+αz)/(1-βz)` has `d_0 = 1` and
`d_m = β^{m-1}(α+β)` for `m ≥ 1`; the sequence is extended by zero to the negative
indices, as `eq:SE-symbol` prescribes. -/

section MobiusCoeff

variable {R : Type*} [CommRing R]

/-- The coefficient sequence of `D(z) = (1+αz)/(1-βz)`: `d_0 = 1`,
`d_m = β^{m-1}(α+β)` for `m ≥ 1`, and `d_m = 0` for `m < 0`. -/
def mobiusCoeff (α β : R) : ℤ → R
  | Int.ofNat 0 => 1
  | Int.ofNat (n + 1) => β ^ n * (α + β)
  | Int.negSucc _ => 0

@[simp] theorem mobiusCoeff_zero (α β : R) : mobiusCoeff α β 0 = 1 := rfl

@[simp] theorem mobiusCoeff_negSucc (α β : R) (n : ℕ) :
    mobiusCoeff α β (Int.negSucc n) = 0 := rfl

/-- The extension-by-zero convention of `eq:SE-symbol`. -/
theorem mobiusCoeff_of_neg (α β : R) {m : ℤ} (hm : m < 0) : mobiusCoeff α β m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = Int.negSucc k := by
    refine ⟨(-m - 1).toNat, ?_⟩
    rw [Int.negSucc_eq]
    omega
  rfl

@[simp] theorem mobiusCoeff_natCast_succ (α β : R) (n : ℕ) :
    mobiusCoeff α β ((n : ℤ) + 1) = β ^ n * (α + β) := by
  have h : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h]
  rfl

theorem mobiusCoeff_one (α β : R) : mobiusCoeff α β 1 = α + β := by
  have h := mobiusCoeff_natCast_succ α β 0
  simpa using h

theorem mobiusCoeff_two (α β : R) : mobiusCoeff α β 2 = β * (α + β) := by
  have h := mobiusCoeff_natCast_succ α β 1
  norm_num at h
  simpa using h

theorem mobiusCoeff_three (α β : R) : mobiusCoeff α β 3 = β ^ 2 * (α + β) := by
  have h := mobiusCoeff_natCast_succ α β 2
  norm_num at h
  simpa using h

/-- The sequence is a coefficient sequence in the sense of `Core`: supported on `ℕ`,
normalized by `d_0 = 1`. -/
theorem isCoeffSeq_mobiusCoeff (α β : R) : IsCoeffSeq (mobiusCoeff α β) where
  neg _ hm := mobiusCoeff_of_neg α β hm
  zero := mobiusCoeff_zero α β

/-- `(1 - βz) · Σ_m d_m z^m = 1 + αz`: the sequence really is the coefficient sequence
of `D(z) = (1+αz)/(1-βz)`, which is `thm:mobius-rigidity`(4). -/
theorem mobiusSeries_mul_eq (α β : R) :
    (1 - PowerSeries.C β * PowerSeries.X)
        * PowerSeries.mk (fun n : ℕ => mobiusCoeff α β (n : ℤ))
      = 1 + PowerSeries.C α * PowerSeries.X := by
  have hmul : (1 - PowerSeries.C β * PowerSeries.X)
      * PowerSeries.mk (fun n : ℕ => mobiusCoeff α β (n : ℤ))
      = PowerSeries.mk (fun n : ℕ => mobiusCoeff α β (n : ℤ))
        - PowerSeries.C β * (PowerSeries.X
            * PowerSeries.mk (fun n : ℕ => mobiusCoeff α β (n : ℤ))) := by
    ring
  refine PowerSeries.ext fun n => ?_
  rw [hmul]
  match n with
  | 0 => simp
  | 1 =>
      simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, mobiusCoeff_one]
  | (n + 2) =>
      have e2 : (((n + 2 : ℕ) : ℤ)) = ((n : ℤ) + 1) + 1 := by push_cast; ring
      have e3 : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
      simp only [map_sub, PowerSeries.coeff_mk, e2, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, e3, mobiusCoeff_natCast_succ, map_add,
        PowerSeries.coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        ↓reduceIte, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_C, add_zero]
      rw [show ((n : ℤ) + 1 + 1) = (((n + 1 : ℕ) : ℤ) + 1) by push_cast; ring,
        mobiusCoeff_natCast_succ]
      ring

/-- `d_{m+1} = β d_m` for `m ≥ 1`: the geometric tail that makes rows `0` and `1` of
`T_{n,2}` proportional. -/
theorem mobiusCoeff_succ_eq_smul (α β : R) (n : ℕ) :
    mobiusCoeff α β ((n : ℤ) + 2) = β * mobiusCoeff α β ((n : ℤ) + 1) := by
  have e : ((n : ℤ) + 2) = (((n + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
  rw [e, mobiusCoeff_natCast_succ, mobiusCoeff_natCast_succ, pow_succ]
  ring

/-- Every `2×2` Hankel of the sequence past the origin degenerates:
`d_{m}^2 = d_{m-1} d_{m+1}` for `m ≥ 2`. -/
theorem mobiusCoeff_hook (α β : R) (n : ℕ) :
    mobiusCoeff α β ((n : ℤ) + 2) ^ 2
      = mobiusCoeff α β ((n : ℤ) + 1) * mobiusCoeff α β ((n : ℤ) + 3) := by
  have e2 : ((n : ℤ) + 2) = (((n + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
  have e3 : ((n : ℤ) + 3) = (((n + 2 : ℕ) : ℤ) + 1) := by push_cast; ring
  rw [e2, e3, mobiusCoeff_natCast_succ, mobiusCoeff_natCast_succ,
    mobiusCoeff_natCast_succ]
  ring

/-- **`thm:mobius-rigidity`(4) ⟹ (1)**: on the Möbius family `d_2^2 - d_1 d_3 = 0`. -/
theorem mobius_hook_eq_zero (α β : R) :
    mobiusCoeff α β 2 ^ 2 - mobiusCoeff α β 1 * mobiusCoeff α β 3 = 0 := by
  rw [mobiusCoeff_one, mobiusCoeff_two, mobiusCoeff_three]
  ring

end MobiusCoeff

/-! ### The mixed second staircase

`T_{n,2} + q S_n^2` of `thm:mobius-rigidity`(2)–(3), in the blocks of
`eq:pencil-matrix`. -/

section MixedStaircase

variable {R : Type*} [CommRing R]

/-- `T_{n,2} + q S_n^2`, the mixed second staircase of `thm:mobius-rigidity`. -/
def mixedStaircase (d : ℤ → R) (q : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  momentToeplitz d n 2 + q • shiftPow n 2

@[simp] theorem mixedStaircase_apply (d : ℤ → R) (q : R) (n : ℕ) (i j : Fin n) :
    mixedStaircase d q n i j
      = d (2 + (j : ℕ) - (i : ℕ)) + q * (if (i : ℕ) = (j : ℕ) + 2 then 1 else 0) :=
  rfl

theorem mixedStaircase_eq_smul_add (d : ℤ → R) (q : R) (n : ℕ) :
    mixedStaircase d q n = (1 : R) • momentToeplitz d n 2 + q • shiftPow n 2 := by
  rw [mixedStaircase, one_smul]

/-- At `q = 0` the mixed staircase is the Toeplitz block itself. -/
@[simp] theorem mixedStaircase_zero (d : ℤ → R) (n : ℕ) :
    mixedStaircase d 0 n = momentToeplitz d n 2 := by
  simp [mixedStaircase]

/-- `eq:pencil-matrix` rescaled: for `p q = 1 - p` the pencil `p T_{n,2} + (1-p)S_n^2`
is `p` times the mixed staircase, so the determinants of `thm:mobius-rigidity`(2) and
(3) differ by `p^n` and vanish together whenever `p` is not a zero divisor. -/
theorem pencil_two_eq_smul (p q : R) (d : ℤ → R) (n : ℕ) (h : p * q = 1 - p) :
    pencil d n 2 p = p • mixedStaircase d q n := by
  ext i j
  simp only [pencil, mixedStaircase, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← h]
  ring

theorem det_pencil_two_eq_smul (p q : R) (d : ℤ → R) (n : ℕ) (h : p * q = 1 - p) :
    (pencil d n 2 p).det = p ^ n * (mixedStaircase d q n).det := by
  rw [pencil_two_eq_smul p q d n h, Matrix.det_smul, Fintype.card_fin]

/-- The two leading rows of `S_n^2` vanish: no row index `i < 2` is of the form
`j + 2`.  This is what makes the Möbius proportionality of rows `0` and `1` survive
the addition of `q S_n^2`. -/
theorem shiftPow_two_row_eq_zero {n : ℕ} {i : Fin n} (hi : (i : ℕ) < 2) (j : Fin n) :
    (shiftPow n 2 : Matrix (Fin n) (Fin n) R) i j = 0 := by
  simp only [shiftPow_apply, ite_eq_right_iff]
  omega

end MixedStaircase

/-! ### Möbius rigidity: (4) ⟹ (3) and (4) ⟹ (2) -/

section Rigidity

variable {R : Type*} [CommRing R]

theorem mobius_row_eq_smul (α β a c : R) {n : ℕ} {i i' : Fin n} (hi : (i : ℕ) = 0)
    (hi' : (i' : ℕ) = 1) :
    (a • momentToeplitz (mobiusCoeff α β) n 2 + c • shiftPow n 2
        : Matrix (Fin n) (Fin n) R) i
      = β • (a • momentToeplitz (mobiusCoeff α β) n 2 + c • shiftPow n 2
        : Matrix (Fin n) (Fin n) R) i' := by
  funext j
  have hs0 : (shiftPow n 2 : Matrix (Fin n) (Fin n) R) i j = 0 :=
    shiftPow_two_row_eq_zero (by omega) j
  have hs1 : (shiftPow n 2 : Matrix (Fin n) (Fin n) R) i' j = 0 :=
    shiftPow_two_row_eq_zero (by omega) j
  have e0 : (((2 : ℕ) : ℤ) + (j : ℕ) - (i : ℕ)) = ((j : ℕ) : ℤ) + 2 := by
    rw [hi]; push_cast; ring
  have e1 : (((2 : ℕ) : ℤ) + (j : ℕ) - (i' : ℕ)) = ((j : ℕ) : ℤ) + 1 := by
    rw [hi']; push_cast; ring
  simp only [Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    momentToeplitz_apply, hs0, hs1, mul_zero, add_zero, e0, e1]
  rw [mobiusCoeff_succ_eq_smul]
  ring

/-- **`thm:mobius-rigidity`(4) ⟹ (3)**: on the Möbius family the mixed second
staircase determinant vanishes identically, for every `n ≥ 2` and every `q`. -/
theorem det_mixedStaircase_mobius (α β q : R) {n : ℕ} (hn : 2 ≤ n) :
    (mixedStaircase (mobiusCoeff α β) q n).det = 0 := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  rw [mixedStaircase_eq_smul_add]
  refine det_eq_zero_of_row_eq_smul _ (i := ⟨0, h0⟩) (i' := ⟨1, h1⟩) ?_ β ?_
  · exact fun h => by simpa using congrArg Fin.val h
  · exact mobius_row_eq_smul α β 1 q rfl rfl

/-- **`thm:mobius-rigidity`(4) ⟹ (2)**, for the pencil `pT_{n,2}+(1-p)S_n^2` of
`eq:pencil-matrix` whose determinant is the staircase array `𝒟_{n,2}(p)` of
`eq:candD`: it vanishes identically on the Möbius family, for every `n ≥ 2` and every
`p`. -/
theorem det_pencil_two_mobius (α β p : R) {n : ℕ} (hn : 2 ≤ n) :
    (pencil (mobiusCoeff α β) n 2 p).det = 0 := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  rw [pencil]
  refine det_eq_zero_of_row_eq_smul _ (i := ⟨0, h0⟩) (i' := ⟨1, h1⟩) ?_ β ?_
  · exact fun h => by simpa using congrArg Fin.val h
  · exact mobius_row_eq_smul α β p (1 - p) rfl rfl

/-- The `q = 0` specialization: on the Möbius family the Toeplitz block `T_{n,2}` is
singular for every `n ≥ 2`, so `Δ_{n,2} = 0` in the notation of `eq:pencil-matrix`. -/
theorem toeplitzMinor_two_mobius (α β : R) {n : ℕ} (hn : 2 ≤ n) :
    toeplitzMinor (mobiusCoeff α β) n 2 = 0 := by
  have h := det_mixedStaircase_mobius α β (0 : R) hn
  rwa [mixedStaircase_zero, det_momentToeplitz] at h

end Rigidity

/-! ### The determinant of a shifted-unit-column matrix

The general-`n` engine behind the leading coefficient of the mixed staircase. -/

section ShiftTwoCols

variable {R : Type*} [CommRing R]

/-- The matrix whose first `n` columns are the shifted unit vectors `e_2, …, e_{n+1}`
and whose last two columns are `u` and `v`. -/
def shiftTwoCols {n : ℕ} (u v : Fin (n + 2) → R) : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  Matrix.of fun i j =>
    if (j : ℕ) < n then (if (i : ℕ) = (j : ℕ) + 2 then 1 else 0)
    else if (j : ℕ) = n then u i else v i

/-- `Fin.succAbove` on values: it skips the index `p`. -/
private theorem val_succAbove {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    ((p.succAbove i : Fin (m + 1)) : ℕ)
      = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  by_cases h : (i : ℕ) < (p : ℕ)
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h), ite_eq_left h,
      Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using Nat.not_lt.mp h),
      ite_eq_right h, Fin.val_succ]

/-- The shifted unit columns force the whole determinant into the `2×2` block that the
last two columns cut out on the first two rows. -/
theorem det_shiftTwoCols {n : ℕ} (u v : Fin (n + 2) → R) :
    (shiftTwoCols u v).det = u 0 * v 1 - u 1 * v 0 := by
  induction n with
  | zero =>
      rw [show (shiftTwoCols u v) = !![u 0, v 0; u 1, v 1] by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [shiftTwoCols]]
      rw [Matrix.det_fin_two_of]
      ring
  | succ n ih =>
      classical
      have hz : ((0 : Fin (n + 1 + 2)) : ℕ) = 0 := rfl
      set r : Fin (n + 1 + 2) := ⟨2, by omega⟩ with hr
      have hrv : (r : ℕ) = 2 := rfl
      have hcol : ∀ i : Fin (n + 1 + 2),
          shiftTwoCols u v i 0 = if (i : ℕ) = 2 then 1 else 0 := by
        intro i
        simp only [shiftTwoCols, Matrix.of_apply, hz]
        rw [ite_eq_left (by omega : 0 < n + 1)]
      have hsub : (shiftTwoCols u v).submatrix r.succAbove (0 : Fin (n + 1 + 2)).succAbove
          = shiftTwoCols (fun i : Fin (n + 2) => u (r.succAbove i))
              (fun i : Fin (n + 2) => v (r.succAbove i)) := by
        ext i j
        have hj : (((0 : Fin (n + 1 + 2)).succAbove j : Fin (n + 1 + 2)) : ℕ) = (j : ℕ) + 1 := by
          rw [val_succAbove, hz, ite_eq_right (by omega)]
        have hi : ((r.succAbove i : Fin (n + 1 + 2)) : ℕ)
            = if (i : ℕ) < 2 then (i : ℕ) else (i : ℕ) + 1 := by
          rw [val_succAbove, hrv]
        simp only [Matrix.submatrix_apply, shiftTwoCols, Matrix.of_apply, hj, hi]
        by_cases h1 : (j : ℕ) < n
        · rw [ite_eq_left (by omega), ite_eq_left h1]
          by_cases hi2 : (i : ℕ) < 2
          · rw [ite_eq_left hi2, ite_eq_right (by omega), ite_eq_right (by omega)]
          · rw [ite_eq_right hi2]
            by_cases hij : (i : ℕ) = (j : ℕ) + 2
            · rw [ite_eq_left (by omega), ite_eq_left hij]
            · rw [ite_eq_right (by omega), ite_eq_right hij]
        · rw [ite_eq_right (by omega), ite_eq_right h1]
          by_cases h2 : (j : ℕ) = n
          · rw [ite_eq_left (by omega), ite_eq_left h2]
          · rw [ite_eq_right (by omega), ite_eq_right h2]
      have h0 : r.succAbove (0 : Fin (n + 2)) = (0 : Fin (n + 1 + 2)) := by
        have := val_succAbove r (0 : Fin (n + 2))
        rw [hrv, ite_eq_left (by simp)] at this
        exact Fin.ext (by simpa using this)
      have h1 : r.succAbove (1 : Fin (n + 2)) = (1 : Fin (n + 1 + 2)) := by
        have := val_succAbove r (1 : Fin (n + 2))
        rw [hrv, ite_eq_left (by simp)] at this
        exact Fin.ext (by simpa using this)
      rw [Matrix.det_succ_column (shiftTwoCols u v) 0,
        Finset.sum_eq_single r]
      · rw [hcol r, hrv, ite_eq_left rfl, mul_one, hz, add_zero,
          show ((-1 : R)) ^ (2 : ℕ) = 1 by norm_num, one_mul, hsub, ih, h0, h1]
      · intro i _ hi
        rw [hcol i, ite_eq_right (fun h => hi (Fin.ext (by rw [h, hrv]))), mul_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ r) h

end ShiftTwoCols

/-! ### The mixed staircase as a polynomial in `q` -/

section Degree

variable {R : Type*} [CommRing R]

/-- `det(T_{n,2} + q S_n^2)` as a polynomial in `q`, over the generic coefficient
sequence `d`.  The paper's expansion `Σ_{r=0}^{n-2} a_{n,r} q^r`. -/
noncomputable def mixedStaircasePoly (d : ℤ → R) (n : ℕ) : R[X] :=
  (mixedStaircase (fun m => Polynomial.C (d m)) Polynomial.X n).det

theorem mixedStaircasePoly_eval (d : ℤ → R) (n : ℕ) (q : R) :
    (mixedStaircasePoly d n).eval q = (mixedStaircase d q n).det := by
  classical
  have hmap := (Polynomial.evalRingHom q).map_det
      (mixedStaircase (fun m => Polynomial.C (d m)) Polynomial.X n)
  rw [mixedStaircasePoly, show Polynomial.eval q
      ((mixedStaircase (fun m => Polynomial.C (d m)) Polynomial.X n).det)
      = (Polynomial.evalRingHom q)
        ((mixedStaircase (fun m => Polynomial.C (d m)) Polynomial.X n).det) from rfl,
    hmap]
  congr 1
  ext i j
  simp [mixedStaircase, Matrix.map_apply, apply_ite (Polynomial.eval q)]

/-- The constant term of the expansion is `a_{n,0} = Δ_{n,2} = det T_{n,2}`. -/
theorem coeff_zero_mixedStaircasePoly (d : ℤ → R) (n : ℕ) :
    (mixedStaircasePoly d n).coeff 0 = toeplitzMinor d n 2 := by
  have h := mixedStaircasePoly_eval d n 0
  rw [mixedStaircase_zero, det_momentToeplitz] at h
  rwa [Polynomial.coeff_zero_eq_eval_zero]

/-- The entries of the mixed staircase over `R[q]` have `q`-degree at most `1`, and
degree `0` in the last two columns, where `S_n^2` vanishes. -/
theorem natDegree_mixedStaircase_entry_le (d : ℤ → R) {n : ℕ} (i j : Fin n) :
    ((mixedStaircase (fun m => Polynomial.C (d m)) Polynomial.X n) i j).natDegree
      ≤ if (j : ℕ) + 2 < n then 1 else 0 := by
  classical
  simp only [mixedStaircase, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    momentToeplitz_apply, shiftPow_apply]
  by_cases hj : (j : ℕ) + 2 < n
  · rw [ite_eq_left hj]
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    rw [max_le_iff]
    refine ⟨by simp, ?_⟩
    split
    · simpa using Polynomial.natDegree_X_le
    · simp
  · rw [ite_eq_right hj]
    rw [ite_eq_right (by omega : ¬ (i : ℕ) = (j : ℕ) + 2)]
    simp

/-- `deg_q det(T_{n,2} + q S_n^2) ≤ n - 2`: the summation range of the paper's
expansion.  The bound counts the columns carrying an `S_n^2` entry, of which there are
`n - 2`. -/
theorem natDegree_mixedStaircasePoly_le (d : ℤ → R) (n : ℕ) :
    (mixedStaircasePoly d n).natDegree ≤ n - 2 := by
  classical
  set M := mixedStaircase (fun m => Polynomial.C (d m)) Polynomial.X n with hM
  rw [mixedStaircasePoly, ← hM, Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have hbound : ∀ i : Fin n, (M (σ i) i).natDegree ≤ if (i : ℕ) + 2 < n then 1 else 0 :=
    fun i => natDegree_mixedStaircase_entry_le d (σ i) i
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) + 2 < n) with hSdef
  have hmemS : ∀ i : Fin n, i ∈ S ↔ (i : ℕ) + 2 < n := by
    intro i
    rw [hSdef, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ S →
      (M (σ i) i).natDegree = 0 := by
    intro i _ hi
    have hi' : ¬((i : ℕ) + 2 < n) := fun hc => hi ((hmemS i).mpr hc)
    have hb := hbound i
    rw [ite_eq_right hi'] at hb
    omega
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
  have hle : ∑ i ∈ S, (M (σ i) i).natDegree ≤ ∑ _i ∈ S, 1 := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : (i : ℕ) + 2 < n := (hmemS i).mp hi
    have hb := hbound i
    rw [ite_eq_left hi'] at hb
    exact hb
  refine le_trans hle ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : S.card ≤ (Finset.range (n - 2)).card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin n => (i : ℕ)) ?_ ?_
    · intro i hi
      have h2 : (i : ℕ) + 2 < n := (hmemS i).mp hi
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro x _ y _ hxy
      exact Fin.ext hxy
  simpa using hcard

end Degree

/-! ### The leading coefficient of the expansion, for every `n` -/

section TopCoeff

variable {R : Type*} [CommRing R]

/-- The number of columns of `T_{n+2,2}` carrying an `S^2` entry is `n`. -/
private theorem sum_shift_cols (n : ℕ) :
    ∑ j : Fin (n + 2), (if (j : ℕ) < n then 1 else 0) = n := by
  have h : ∀ m : ℕ, ∑ k ∈ Finset.range m, (if k < n then 1 else 0) = min m n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases hm : m < n
        · rw [ite_eq_left hm]; omega
        · rw [ite_eq_right hm]; omega
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < n then 1 else 0) (n + 2), h]
  omega

/-- **The leading coefficient of the mixed second staircase, for every `n`.**  In the
paper's expansion `det(T_{n,2} + qS_n^2) = Σ_{r=0}^{n-2} a_{n,r} q^r`, the top
coefficient is the Hankel `a_{n,n-2} = d_n^2 - d_{n-1}d_{n+1}`.

At `n = 2` the polynomial is that constant, which is `thm:mobius-rigidity`(1). -/
theorem coeff_mixedStaircasePoly_top (d : ℤ → R) (n : ℕ) :
    (mixedStaircasePoly d (n + 2)).coeff n
      = d ((n : ℤ) + 2) * d ((n : ℤ) + 2) - d ((n : ℤ) + 1) * d ((n : ℤ) + 3) := by
  classical
  set M := mixedStaircase (fun m => Polynomial.C (d m)) Polynomial.X (n + 2) with hM
  set u : Fin (n + 2) → R := fun i => d (2 + (n : ℤ) - (i : ℕ)) with hu
  set v : Fin (n + 2) → R := fun i => d (2 + ((n : ℤ) + 1) - (i : ℕ)) with hv
  have hstep : ∀ σ : Equiv.Perm (Fin (n + 2)),
      (∏ i, M (σ i) i).coeff n = ∏ i, shiftTwoCols u v (σ i) i := by
    intro σ
    have hdeg : ∀ i ∈ (Finset.univ : Finset (Fin (n + 2))),
        (M (σ i) i).natDegree ≤ (if (i : ℕ) < n then 1 else 0) := by
      intro i _
      have h := natDegree_mixedStaircase_entry_le (n := n + 2) d (σ i) i
      rw [← hM] at h
      by_cases hi : (i : ℕ) < n
      · rw [ite_eq_left hi]
        rwa [ite_eq_left (by omega : (i : ℕ) + 2 < n + 2)] at h
      · rw [ite_eq_right hi]
        rwa [ite_eq_right (by omega : ¬ ((i : ℕ) + 2 < n + 2))] at h
    have hsum := coeff_prod_of_natDegree_le_sum (Finset.univ : Finset (Fin (n + 2)))
      (fun i => M (σ i) i) (fun i => if (i : ℕ) < n then 1 else 0) hdeg
    rw [sum_shift_cols] at hsum
    rw [hsum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hMij : M (σ i) i
        = Polynomial.C (d (2 + (i : ℕ) - ((σ i : Fin (n + 2)) : ℕ)))
          + Polynomial.X * (if ((σ i : Fin (n + 2)) : ℕ) = (i : ℕ) + 2 then 1 else 0) := rfl
    simp only [shiftTwoCols, Matrix.of_apply]
    by_cases hi : (i : ℕ) < n
    · rw [ite_eq_left hi, ite_eq_left hi, hMij]
      by_cases hs : ((σ i : Fin (n + 2)) : ℕ) = (i : ℕ) + 2
      · rw [ite_eq_left hs, ite_eq_left hs]
        simp
      · rw [ite_eq_right hs, ite_eq_right hs]
        simp
    · rw [ite_eq_right hi, ite_eq_right hi, hMij,
        ite_eq_right (by omega : ¬ ((σ i : Fin (n + 2)) : ℕ) = (i : ℕ) + 2)]
      simp only [mul_zero, add_zero, Polynomial.coeff_C_zero]
      by_cases h2 : (i : ℕ) = n
      · rw [ite_eq_left h2, hu]
        congr 1
        rw [h2]
      · rw [ite_eq_right h2, hv]
        congr 1
        have : (i : ℕ) = n + 1 := by omega
        rw [this]
        push_cast
        ring
  have hdet : (mixedStaircasePoly d (n + 2)).coeff n = (shiftTwoCols u v).det := by
    rw [mixedStaircasePoly, ← hM, Matrix.det_apply, Matrix.det_apply,
      Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Polynomial.coeff_smul, hstep σ]
  rw [hdet, det_shiftTwoCols]
  have h0 : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin (n + 2)) : ℕ) = 1 := by simp
  simp only [hu, hv, h0, h1]
  push_cast
  ring_nf

/-- The leading coefficient of the expansion is the Hankel: if the mixed second
staircase determinant vanishes for every `q` in an infinite integral domain, the
Hankel `d_n^2 - d_{n-1}d_{n+1}` vanishes at that `n`.  Combined with `n = 2`, this is
the reverse reading of `thm:mobius-rigidity`(3) that needs no classification. -/
theorem hankel_eq_zero_of_mixedStaircasePoly_eq_zero (d : ℤ → R) (n : ℕ)
    (h : mixedStaircasePoly d (n + 2) = 0) :
    d ((n : ℤ) + 2) * d ((n : ℤ) + 2) - d ((n : ℤ) + 1) * d ((n : ℤ) + 3) = 0 := by
  rw [← coeff_mixedStaircasePoly_top d n, h, Polynomial.coeff_zero]

/-- **`thm:mobius-rigidity`(3) ⟹ (1), at every `n`.**  Over an infinite integral domain
the vanishing of `det(T_{n,2} + q S_n^2)` at every `q` forces the Hankel
`d_n^2 - d_{n-1}d_{n+1}` at that `n`.  At `n = 2` this is (3) ⟹ (1) itself; at larger
`n` it is the extra information the general leading coefficient carries.

The hypothesis is (3)'s "for every `q`", not (2)'s "for some `q > 0`": at `n = 2` the
polynomial is constant and one `q` already suffices (`det_mixedStaircase_two`), but at
`n > 2` a single root of a nonzero polynomial says nothing, and closing that gap is
what the positivity of the mixed determinant off the stratum is for. -/
theorem hankel_eq_zero_of_det_mixedStaircase_eq_zero {S : Type*} [CommRing S] [IsDomain S]
    [Infinite S] (d : ℤ → S) (n : ℕ)
    (h : ∀ q : S, (mixedStaircase d q (n + 2)).det = 0) :
    d ((n : ℤ) + 2) * d ((n : ℤ) + 2) - d ((n : ℤ) + 1) * d ((n : ℤ) + 3) = 0 := by
  refine hankel_eq_zero_of_mixedStaircasePoly_eq_zero d n (Polynomial.funext fun r => ?_)
  rw [mixedStaircasePoly_eval, h r, Polynomial.eval_zero]

/-- On the Möbius family the whole `q`-polynomial is zero, not merely each of its
values: `thm:mobius-rigidity`(4) ⟹ (3) over `R[q]`. -/
theorem mixedStaircasePoly_mobius (α β : R) {n : ℕ} (hn : 2 ≤ n) :
    mixedStaircasePoly (mobiusCoeff α β) n = 0 := by
  have hC : (fun m : ℤ => Polynomial.C (mobiusCoeff α β m))
      = mobiusCoeff (Polynomial.C α) (Polynomial.C β) := by
    funext m
    match m with
    | Int.ofNat 0 => simp [mobiusCoeff]
    | Int.ofNat (k + 1) => simp [mobiusCoeff]
    | Int.negSucc k => simp [mobiusCoeff]
  rw [mixedStaircasePoly, hC]
  exact det_mixedStaircase_mobius _ _ _ hn

end TopCoeff

/-! ### The expansion at `n = 2, 3, 4`

The paper's displayed instances.  Each is the general
`coeff_mixedStaircasePoly_top` read at one `n`, kept in the explicit matrix form the
paper writes. -/

section SmallCases

variable {R : Type*} [CommRing R]

omit [CommRing R] in
theorem momentToeplitz_two_eq (d : ℤ → R) :
    momentToeplitz d 2 2 = !![d 2, d 3; d 1, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [momentToeplitz]

omit [CommRing R] in
theorem momentToeplitz_three_eq (d : ℤ → R) :
    momentToeplitz d 3 2 = !![d 2, d 3, d 4; d 1, d 2, d 3; d 0, d 1, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [momentToeplitz]

omit [CommRing R] in
theorem momentToeplitz_four_eq (d : ℤ → R) :
    momentToeplitz d 4 2
      = !![d 2, d 3, d 4, d 5; d 1, d 2, d 3, d 4; d 0, d 1, d 2, d 3;
           d (-1), d 0, d 1, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [momentToeplitz]

theorem mixedStaircase_two_eq (d : ℤ → R) (q : R) :
    mixedStaircase d q 2 = !![d 2, d 3; d 1, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mixedStaircase, momentToeplitz, shiftPow]

theorem mixedStaircase_three_eq (d : ℤ → R) (q : R) :
    mixedStaircase d q 3 = !![d 2, d 3, d 4; d 1, d 2, d 3; d 0 + q, d 1, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mixedStaircase, momentToeplitz, shiftPow]

theorem mixedStaircase_four_eq (d : ℤ → R) (q : R) :
    mixedStaircase d q 4
      = !![d 2, d 3, d 4, d 5; d 1, d 2, d 3, d 4; d 0 + q, d 1, d 2, d 3;
           d (-1), d 0 + q, d 1, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mixedStaircase, momentToeplitz, shiftPow]

/-- `n = 2`: `S_2^2 = 0`, so `det(T_{2,2} + q S_2^2) = d_2^2 - d_1 d_3` is constant in
`q`, and it is the Hankel of `thm:mobius-rigidity`(1). -/
theorem det_mixedStaircase_two (d : ℤ → R) (q : R) :
    (mixedStaircase d q 2).det = d 2 * d 2 - d 1 * d 3 := by
  rw [mixedStaircase_two_eq, Matrix.det_fin_two_of]
  ring

/-- `n = 3`: `det(T_{3,2} + q S_3^2) = Δ_{3,2} + q (d_3^2 - d_2 d_4)`.  The `q`-degree
is `n - 2 = 1` and the leading coefficient is the Hankel at `n = 3`. -/
theorem det_mixedStaircase_three (d : ℤ → R) (q : R) :
    (mixedStaircase d q 3).det
      = (momentToeplitz d 3 2).det + q * (d 3 * d 3 - d 2 * d 4) := by
  rw [mixedStaircase_three_eq, momentToeplitz_three_eq]
  simp [Matrix.det_fin_three]
  ring

/-- `n = 4`: `det(T_{4,2} + q S_4^2) = a_{4,0} + q a_{4,1} + q^2 a_{4,2}` with
`a_{4,0} = Δ_{4,2}`, `a_{4,2} = d_4^2 - d_3 d_5`, and `a_{4,1}` the sum of the two
complementary `3×3` minors obtained by deleting one `S_4^2` column of `T_{4,2}` and
the row it meets. -/
theorem det_mixedStaircase_four (d : ℤ → R) (q : R) :
    (mixedStaircase d q 4).det
      = (momentToeplitz d 4 2).det
        + q * (Matrix.det !![d 3, d 4, d 5; d 2, d 3, d 4; d 0, d 1, d 2]
             + Matrix.det !![d 2, d 4, d 5; d 1, d 3, d 4; d 0, d 2, d 3])
        + q ^ 2 * (d 4 * d 4 - d 3 * d 5) := by
  rw [mixedStaircase_four_eq, momentToeplitz_four_eq]
  simp +decide [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-! #### Cross-checks against the general leading coefficient

The three expansions above are proved from `Matrix.det_fin_two_of`,
`Matrix.det_fin_three` and a row expansion, with no reference to `det_shiftTwoCols`.
Reading `coeff_mixedStaircasePoly_top` at `n = 2, 3, 4` and matching it against them is
therefore an independent check of the general formula, sign included: a sign error in
the cyclic permutation underlying `det_shiftTwoCols` breaks all three. -/

/-- `n = 2`: the top coefficient is also the constant term, and `Core`'s
`toeplitzMinor_two` computes that from the `2×2` determinant. -/
theorem coeff_mixedStaircasePoly_two_agree (d : ℤ → R) :
    (mixedStaircasePoly d 2).coeff 0 = toeplitzMinor d 2 2 := by
  have h := coeff_mixedStaircasePoly_top d 0
  norm_num at h
  rw [h, toeplitzMinor_two]
  ring_nf

/-- `n = 3`: the general leading coefficient is the `q`-coefficient of the explicit
expansion. -/
theorem det_mixedStaircase_three_leading (d : ℤ → R) (q : R) :
    (mixedStaircase d q 3).det
      = toeplitzMinor d 3 2 + q * (mixedStaircasePoly d 3).coeff 1 := by
  have h := coeff_mixedStaircasePoly_top d 1
  norm_num at h
  rw [h]
  have h3 := det_mixedStaircase_three d q
  rwa [det_momentToeplitz] at h3

/-- `n = 4`: the general leading coefficient is the `q^2`-coefficient of the explicit
expansion. -/
theorem det_mixedStaircase_four_leading (d : ℤ → R) (q : R) :
    (mixedStaircase d q 4).det
      = toeplitzMinor d 4 2
        + q * (Matrix.det !![d 3, d 4, d 5; d 2, d 3, d 4; d 0, d 1, d 2]
             + Matrix.det !![d 2, d 4, d 5; d 1, d 3, d 4; d 0, d 2, d 3])
        + q ^ 2 * (mixedStaircasePoly d 4).coeff 2 := by
  have h := coeff_mixedStaircasePoly_top d 2
  norm_num at h
  rw [h]
  have h4 := det_mixedStaircase_four d q
  rwa [det_momentToeplitz] at h4

end SmallCases

/-! ### The bridge to `cor:variance-defect` -/

section Variance

variable {K : Type*} [Field K]

/-- **`cor:variance-defect` on the Möbius family.**  `XiTransform.variance_defect_field`
computes the limiting variance as `2(d_2^2 - d_1d_3)/d_1^4`; on the Möbius symbol
`D(z) = (1+αz)/(1-βz)` that expression is zero, for every `α`, `β`.  This is the
`(4) ⟹ (1)` half of the equivalence `cor:variance-defect` asserts between vanishing
variance and the closed Möbius family. -/
theorem mobius_variance_eq_zero (α β : K) :
    2 * (mobiusCoeff α β 2 ^ 2 - mobiusCoeff α β 1 * mobiusCoeff α β 3)
        / mobiusCoeff α β 1 ^ 4 = 0 := by
  rw [mobius_hook_eq_zero, mul_zero, zero_div]

/-- The Möbius symbol is nondegenerate exactly when `α + β ≠ 0`, which is the
hypothesis `d_1 ≠ 0` of `variance_defect_field`. -/
theorem mobiusCoeff_one_ne_zero {α β : K} (h : α + β ≠ 0) : mobiusCoeff α β 1 ≠ 0 := by
  rwa [mobiusCoeff_one]

end Variance

end EdreiRecon
