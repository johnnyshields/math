-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/EndpointCofactor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/EndpointCofactor.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/EndpointCofactor.lean (dependency closure of the cell admission)
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Tactic.LinearCombination

/-!
# The endpoint cofactor identity

Formalizes `shields-2026-skew-period-comparison.tex`, «Primitive least-common-multiple
comparison» (`sec:lcm`, `lem:positive-endpoints`), the cofactor identity
`C_{ir} C_{1j} = χ C_{ij} - P ∂_{M_{ij}} χ` of its proof, for the generic matrix and for every
specialization of it, together with `∂_{M_{1r}} P = C_{1r}`.  The coefficient display summed
from it and the least-square-monomial argument are not covered.

Sorry-free.
-/

namespace SkewPeriodComparison

open Matrix MvPolynomial

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A derivation applied entrywise to a matrix product obeys the Leibniz rule. -/
theorem map_derivation_mul {S : Type*} [CommRing S] [Algebra R S] (D : Derivation R S S)
    (X Y : Matrix n n S) : (X * Y).map D = X.map D * Y + X * Y.map D := by
  ext a b
  simp only [map_apply, Matrix.add_apply, mul_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A derivation killing every entry of a matrix kills its determinant. -/
theorem derivation_det_eq_zero {S : Type*} [CommRing S] [Algebra R S] (D : Derivation R S S)
    (N : Matrix n n S) (h : ∀ a b, D (N a b) = 0) : D N.det = 0 := by
  rw [det_apply, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, Derivation.leibniz, Derivation.map_intCast, smul_zero,
    add_zero]
  have hp : D (∏ k, N (σ k) k) = 0 :=
    Finset.prod_induction _ (fun x => D x = 0)
      (fun x y hx hy => by rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero])
      D.map_one_eq_zero (fun k _ => h _ _)
  rw [hp, smul_zero]

/-- Sandwiching a matrix unit: `(A E_{ij} B)_{ab} = A_{ai} B_{jb}`. -/
theorem mul_single_mul_apply {S : Type*} [CommRing S] (A B : Matrix n n S) (i j a b : n) :
    (A * single i j (1 : S) * B) a b = A a i * B j b := by
  rw [Matrix.mul_assoc, mul_apply, Finset.sum_eq_single i (fun k _ hk => by
    rw [single_mul_apply_of_ne _ _ _ _ _ hk, mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), single_mul_apply_same, one_mul]

omit [Fintype n] in
/-- Differentiating the generic matrix entrywise in `M_{ij}` gives the matrix unit `E_{ij}`. -/
theorem map_pderiv_mvPolynomialX (i j : n) :
    (mvPolynomialX n n R).map (pderiv (i, j)) = single i j 1 := by
  ext a b
  by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [pderiv_X, Pi.single_apply, single_apply, ha, hb, eq_comm]

/-- The cofactors `C_{ik}` of row `i` of the generic matrix do not involve `M_{ij}`. -/
theorem pderiv_adjugate_mvPolynomialX_col (i j k : n) :
    pderiv (i, j) (adjugate (mvPolynomialX n n R) k i) = 0 := by
  rw [adjugate_apply]
  refine derivation_det_eq_zero _ _ fun a b => ?_
  rw [updateRow_apply]
  split_ifs with ha
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · simp [ha]

/-- Jacobi's formula at one entry: `∂P/∂M_{ij} = C_{ij}`, the `(i,j)` cofactor, which is
`adjugate M j i`. -/
theorem pderiv_det_mvPolynomialX (i j : n) :
    pderiv (i, j) (mvPolynomialX n n R).det = adjugate (mvPolynomialX n n R) j i := by
  rw [det_eq_sum_mul_adjugate_row _ i, map_sum]
  simp only [Derivation.leibniz, pderiv_adjugate_mvPolynomialX_col, zero_add,
    mvPolynomialX_apply, pderiv_X, smul_eq_mul, Pi.single_apply, Prod.mk.injEq, true_and,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The derivative of an adjugate entry of the generic matrix, multiplied by `P = det M`:
`P ∂_{M_{ij}} adj(M)_{ab} = adj(M)_{ji} adj(M)_{ab} - adj(M)_{ai} adj(M)_{jb}`.

Differentiate `M adj(M) = P I` entrywise and multiply on the left by `adj(M)`. -/
theorem det_mul_pderiv_adjugate_mvPolynomialX (i j a b : n) :
    (mvPolynomialX n n R).det * pderiv (i, j) (adjugate (mvPolynomialX n n R) a b)
      = adjugate (mvPolynomialX n n R) j i * adjugate (mvPolynomialX n n R) a b
        - adjugate (mvPolynomialX n n R) a i * adjugate (mvPolynomialX n n R) j b := by
  have h1 : (mvPolynomialX n n R * adjugate (mvPolynomialX n n R)).map ⇑(pderiv (i, j))
      = ((mvPolynomialX n n R).det • (1 : Matrix n n (MvPolynomial (n × n) R))).map
        ⇑(pderiv (i, j)) := by
    rw [mul_adjugate]
  rw [map_derivation_mul, map_pderiv_mvPolynomialX, smul_one_eq_diagonal,
    diagonal_map (map_zero _)] at h1
  have h2 := congrArg (adjugate (mvPolynomialX n n R) * ·) h1
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, adjugate_mul, smul_mul, Matrix.one_mul,
    ] at h2
  have h3 := congrFun (congrFun h2 a) b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pderiv_det_mvPolynomialX,
    mul_diagonal, map_apply] at h3
  rw [mul_single_mul_apply] at h3
  linear_combination h3

/-- The cofactor identity of `lem:positive-endpoints` for the generic matrix, with cofactors
`C_{xy} = adjugate M y x`, an arbitrary pivot position `(p, q)` and `P = det M`:
`C_{iq} C_{pj} = C_{pq} C_{ij} - P ∂_{M_{ij}} C_{pq}`.  It holds for all `i, j`. -/
theorem cofactor_identity_mvPolynomialX (p q i j : n) :
    adjugate (mvPolynomialX n n R) q i * adjugate (mvPolynomialX n n R) j p
      = adjugate (mvPolynomialX n n R) q p * adjugate (mvPolynomialX n n R) j i
        - (mvPolynomialX n n R).det * pderiv (i, j) (adjugate (mvPolynomialX n n R) q p) := by
  linear_combination det_mul_pderiv_adjugate_mvPolynomialX (R := R) i j q p

/-- `lem:positive-endpoints`, the cofactor identity at the top-right pivot: rows and columns
indexed by `Fin (m + 1)`, top row `0`, rightmost column `Fin.last m`, `χ = C_{0,last}`. -/
theorem endpoint_cofactor_identity {m : ℕ} (i j : Fin (m + 1)) :
    adjugate (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) i
        * adjugate (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R) j 0
      = adjugate (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) 0
          * adjugate (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R) j i
        - (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R).det
          * pderiv (i, j) (adjugate (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) 0) :=
  cofactor_identity_mvPolynomialX 0 (Fin.last m) i j

/-- `χ = ∂_{M_{0,last}} P` is the top-right cofactor `C_{0,last}`. -/
theorem endpoint_pderiv_det {m : ℕ} :
    pderiv (0, Fin.last m) (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R).det
      = adjugate (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) 0 :=
  pderiv_det_mvPolynomialX 0 (Fin.last m)

/-- The cofactor identity extends polynomially: under any ring homomorphism `f` out of the
generic coefficient ring, the cofactors and determinant of the specialized matrix satisfy it,
with the derivative term the image of the generic derivative. -/
theorem cofactor_identity_map {S : Type*} [CommRing S] (f : MvPolynomial (n × n) R →+* S)
    (p q i j : n) :
    adjugate ((mvPolynomialX n n R).map f) q i * adjugate ((mvPolynomialX n n R).map f) j p
      = adjugate ((mvPolynomialX n n R).map f) q p * adjugate ((mvPolynomialX n n R).map f) j i
        - ((mvPolynomialX n n R).map f).det
          * f (pderiv (i, j) (adjugate (mvPolynomialX n n R) q p)) := by
  have hadj : ∀ a b, f (adjugate (mvPolynomialX n n R) a b)
      = adjugate ((mvPolynomialX n n R).map f) a b := fun a b =>
    congrFun (congrFun (f.map_adjugate (mvPolynomialX n n R)) a) b
  have h := congrArg f (cofactor_identity_mvPolynomialX (R := R) p q i j)
  rw [map_sub, map_mul, map_mul, map_mul, f.map_det, hadj, hadj, hadj, hadj] at h
  exact h

/-- The cofactor identity for an arbitrary square matrix `A` over a commutative `R`-algebra,
the derivative term being the generic derivative evaluated at the entries of `A`. -/
theorem cofactor_identity_aeval {S : Type*} [CommRing S] [Algebra R S] (A : Matrix n n S)
    (p q i j : n) :
    adjugate A q i * adjugate A j p
      = adjugate A q p * adjugate A j i
        - A.det * aeval (fun x : n × n => A x.1 x.2)
          (pderiv (i, j) (adjugate (mvPolynomialX n n R) q p)) := by
  have hA : (mvPolynomialX n n R).map
      (aeval (R := R) (fun x : n × n => A x.1 x.2) : MvPolynomial (n × n) R →+* S) = A := by
    ext a b
    simp
  have h := cofactor_identity_map
    (aeval (R := R) (fun x : n × n => A x.1 x.2) : MvPolynomial (n × n) R →+* S) p q i j
  rw [hA] at h
  exact h

end SkewPeriodComparison
