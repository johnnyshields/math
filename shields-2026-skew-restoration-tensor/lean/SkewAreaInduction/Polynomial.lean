-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/Polynomial.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/Polynomial.lean (dependency closure of the cell admission)
import SkewGluing.DualEvaluation
import SkewAreaInduction.Shape

/-!
# Skew Schur polynomials and the skew Schur function

Formalizes `problem-statement.txt`, «Mathematical definitions»: the finite-variable skew
Schur polynomial as a tableau sum, the skew Schur function, and skew Schur equivalence; and
requirements 4, 5 and 6 of «Formalization requirements».

* `SkewShape.schurPoly S n : MvPolynomial (Fin n) ℤ` is `s_{λ/μ}(x_1, …, x_n)`, the sum over the
  semistandard tableaux of shape `λ / μ` with entries in `{0, …, n - 1}` (standing for
  `1, …, n`) of the product over the cells of the variable indexed by the entry
  (`schurPoly_eq_sum`).  The tableaux are `Shields.BoundedSkewSSYT λ μ n`, a finite type by the
  instance `Shields.BoundedSkewSSYT.instFintype` (requirement 4).
* `SkewShape.schurFn S : Lambda` is the skew Schur function `s_{λ/μ}` in
  `Λ = ℚ[h_1, h_2, …]`, the product over the edge-connected components of their Jacobi–Trudi
  determinants (`SkewGluing.cellSchur`).
* `map_schurPoly` (requirement 6): the image of `s_{λ/μ}(x_1, …, x_n)` over `ℚ` is the
  specialization `h_k ↦ h_k(x_1, …, x_n)` of `s_{λ/μ}`.
* `schurFn_eq_iff_schurPoly_eq` (requirements 5 and 6): two skew Schur functions are equal
  exactly when the two skew Schur polynomials agree in every number `n` of variables.  Both
  directions are algebraic: the forward one is the bridge and injectivity of `ℤ → ℚ`, the
  converse is separation of `Λ` by finite alphabets (`SkewGluing.eq_of_evalComplete_eq`).
* `schurPoly_isSymmetric`: `s_{λ/μ}(x_1, …, x_n)` is a symmetric polynomial, since over `ℚ` it is
  a polynomial in the complete homogeneous symmetric polynomials.

The problem statement asks for equality of symmetric functions over `ℤ`.  `Λ` here has
coefficients in `ℚ`; by `schurFn_eq_iff_schurPoly_eq` the equality `s_D = s_E` in `Λ` is
equivalent to equality of the integral polynomials in every number of variables, which is
equality in the ring of symmetric functions over `ℤ`.

Sorry-free.
-/

namespace SkewAreaInduction

open SkewGluing MvPolynomial

/-- The alphabet `x_1, …, x_n` of `MvPolynomial (Fin n) ℤ`, indexed from `0`, and zero beyond. -/
noncomputable def alphabet (n : ℕ) : ℕ → MvPolynomial (Fin n) ℤ :=
  fun i => if h : i < n then X ⟨i, h⟩ else 0

theorem alphabet_of_lt {n i : ℕ} (h : i < n) : alphabet n i = X ⟨i, h⟩ := by
  simp [alphabet, h]

/-- The integer alphabet maps to the rational one. -/
theorem map_alphabet (n i : ℕ) :
    MvPolynomial.map (Int.castRingHom ℚ) (alphabet n i) = varAlphabet n i := by
  by_cases h : i < n
  · simp [alphabet, varAlphabet, h]
  · simp [alphabet, varAlphabet, h]

/-- A ring homomorphism commutes with the tableau sum. -/
theorem map_skewSchur {R R' : Type*} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    (lam mu : YoungDiagram) (n : ℕ) (x : ℕ → R) :
    f (Shields.skewSchur lam mu n x) = Shields.skewSchur lam mu n (fun i => f (x i)) := by
  simp only [Shields.skewSchur, map_sum, map_prod]

/-- The coefficient map `ℤ → ℚ` is injective on polynomials. -/
theorem map_intCast_injective (n : ℕ) :
    Function.Injective (MvPolynomial.map (σ := Fin n) (Int.castRingHom ℚ)) :=
  MvPolynomial.map_injective _ Int.cast_injective

namespace SkewShape

variable (S : SkewShape)

/-- The skew Schur polynomial `s_{λ/μ}(x_1, …, x_n)` with integer coefficients: the tableau sum
`∑_T ∏_{c ∈ λ/μ} x_{T(c)}` over the semistandard tableaux of shape `λ / μ` with entries `< n`. -/
noncomputable def schurPoly (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  Shields.skewSchur S.lam S.mu n (alphabet n)

/-- **The tableau sum.**  `s_{λ/μ}(x_1, …, x_n)` is the sum, over the finitely many
semistandard tableaux `T` of shape `λ / μ` with entries in `{0, …, n - 1}`, of the monomial
taking one variable `x_{T(c)}` for every cell `c`. -/
theorem schurPoly_eq_sum (n : ℕ) :
    S.schurPoly n = ∑ T : Shields.BoundedSkewSSYT S.lam S.mu n,
      ∏ c ∈ (Shields.skewCells S.lam S.mu).attach,
        X (⟨T c.1.1 c.1.2, T.lt_of_mem_cells c.2⟩ : Fin n) := by
  unfold schurPoly Shields.skewSchur
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.prod_attach]
  exact Finset.prod_congr rfl fun c _ => alphabet_of_lt _

/-- The skew Schur function `s_{λ/μ} ∈ Λ`. -/
noncomputable def schurFn : Lambda := cellSchur S.cells

/-- **Finite-variable specialization.**  Over `ℚ`, `s_{λ/μ}(x_1, …, x_n)` is the image of the
skew Schur function `s_{λ/μ}` under `h_k ↦ h_k(x_1, …, x_n)`. -/
theorem map_schurPoly (n : ℕ) :
    MvPolynomial.map (Int.castRingHom ℚ) (S.schurPoly n) =
      evalComplete n (varAlphabet n) S.schurFn := by
  rw [schurPoly, map_skewSchur]
  simp only [map_alphabet]
  exact (aeval_cellSchur_skewDiagram_all S.le n (varAlphabet n)).symm

end SkewShape

open SkewShape in
/-- **Skew Schur equivalence, two ways.**  The skew Schur functions of two skew shapes are equal
if and only if their skew Schur polynomials are equal in every number `n` of variables. -/
theorem schurFn_eq_iff_schurPoly_eq (S T : SkewShape) :
    S.schurFn = T.schurFn ↔ ∀ n, S.schurPoly n = T.schurPoly n := by
  constructor
  · intro h n
    apply map_intCast_injective n
    rw [map_schurPoly, map_schurPoly, h]
  · intro h
    exact eq_of_evalComplete_eq fun n => by rw [← map_schurPoly, ← map_schurPoly, h n]

/-- **Symmetry.**  `s_{λ/μ}(x_1, …, x_n)` is a symmetric polynomial. -/
theorem schurPoly_isSymmetric (S : SkewShape) (n : ℕ) : (S.schurPoly n).IsSymmetric := by
  have hQ : (MvPolynomial.map (Int.castRingHom ℚ) (S.schurPoly n)).IsSymmetric := by
    rw [S.map_schurPoly, evalComplete]
    simp only [completeHom_varAlphabet]
    have hmem := AlgHom.mem_range_self
      (aeval fun k : ℕ+ => hsymm (Fin n) ℚ (k : ℕ)) S.schurFn
    rw [aeval_range] at hmem
    refine (Algebra.adjoin_le ?_ : Algebra.adjoin ℚ _ ≤ symmetricSubalgebra (Fin n) ℚ) hmem
    rintro _ ⟨k, rfl⟩
    exact hsymm_isSymmetric (Fin n) ℚ k
  intro e
  apply map_intCast_injective n
  rw [map_rename, hQ e]

end SkewAreaInduction
