/-
# What Mathlib does not supply, and what stands in its place

The inventory of primitives the pinned Mathlib revision lacks for the paper's §3
spectral input, where each substitute is built here, and the one item in the
paper that is assemblable but not stated in Lean.  Nothing in this file is
`sorry`'d: reality of the spectrum of a totally nonnegative matrix,
`\cite[Cor.~5.5]{Pinkus2010TotallyPositive}`, is proved in
`Smoothing.charpoly_roots_card_of_minorsNonneg`.

Instantiating a claim before assuming it is why the two nearest this material are
stated where they are proved rather than assumed: `FinitePF.not_staircase_pos_of_isFinitePF` refutes
positivity of the staircase minor over the finite Pólya-frequency class,
`StaircaseFactor.staircaseMinor_pos_of_no_root_ge` is the positivity statement
that does hold, and `Sinhc.tendsto_edgeRatio_exact` proves the sinc limit for the
exact exponential model.

## The reality of totally nonnegative spectra

Paper §3 `prop:degree-parity`.  The reduced staircase polynomial `P_{n,k}` is
real-rooted because the parameter zeros are `p = μ/(1+μ)` at the eigenvalues `μ`
of `A_{n,k} = -T_{n,k}^{-1}S_n^k`, and the sign-conjugated inverse of a totally
nonnegative matrix is again totally nonnegative, so `K_{n,k}S_n^k` is totally
nonnegative and its eigenvalues are real and nonnegative.

Both halves are proved, and so is the identification that consumes them:
`JacobiMinor` proves Jacobi's complementary-minor identity and the total
nonnegativity of `Σ A^{-1} Σ` (`\cite[Thm.~1.3.3]{Fallat2011TotallyNonnegative}`), `DualJT` proves
`eq:dual-JT` and hence `D_{n,k}(p) = det(pT_{n,k}+(1-p)S_n^k)`, and
`PencilSpectrum` carries the Möbius change of variable and concludes
`card (staircaseReduced d k n).roots = natDegree` on the scope stated there.

* **Nonnegative** — `TotallyNonneg.charpoly_roots_nonneg`.  The coefficients of
  `det(1 + sA)` are the sums of principal minors, so `det(1 + sA) ≥ 1` for
  `s ≥ 0`, so `det(tI + A) > 0` for `t > 0`, so `-t` is never a root.  Mathlib's
  `charpoly_coeff_eq_sum_minors` supplies the expansion.
* **Real** — `Smoothing.charpoly_roots_card_of_minorsNonneg`.

The two are assembled below as the corollary the paper cites.

### The route the reality proof takes

The classical route is Whitney's density theorem: approximate a totally
nonnegative matrix by totally *positive* ones, for which Perron–Frobenius on the
compound matrices gives a real spectrum.  Whitney's theorem is a genuine
obstruction — it has no upstream Mathlib work, and the standard proof runs
through Neville elimination and a bidiagonal factorization of every totally
nonnegative matrix.  **The proof here does not use it, and needs no density
theorem at all.**

Smoothing by the totally positive kernel `G_t = [t^{(i-j)^2}]` gives `G_t A G_t`,
and Cauchy–Binet makes its `r`-th compound `(∧^r G_t)(∧^r A)(∧^r G_t)`.  The
outer factors have every entry positive and the middle one every entry
nonnegative, so each compound of `G_t A G_t` is **entrywise positive as soon as
it is nonzero** — whatever the rank of `A`.  That dichotomy is all the ordering
argument consumes: for each order `r` at which the compound survives, strict
dominance of its Perron root forces the product of the `r` eigenvalues of largest
modulus to be real and positive, and where the compound vanishes that product is
zero.  Either way the product is real, and the individual eigenvalues are its
successive ratios.  So the singular case, which is the one the paper needs since
`K_{n,k}S_n^k` has rank `n-k`, is not a separate case.

### What Mathlib does not have, and where it is built here

* **Compound matrices.**  `TotallyNonneg.compound`, multiplicative by
  Cauchy–Binet (`Andreief.det_mul_eq_sum_increasing`).
* **Perron–Frobenius, in any form.**  Searched by statement shape as well as by
  name: no dominant eigenvalue, no positive eigenvector, no spectral result for
  nonnegative matrices, no stationary-distribution existence; and no Brouwer or
  Schauder fixed point theorem either (the `Kakutani` files are Riesz–Markov
  representation).  None was needed.  `PerronFrobenius.exists_perron_eigenvector`
  goes through Collatz–Wielandt, taking

      r = sup { s ≥ 0 : ∃ x in the simplex with s·x ≤ Ax },

  whose witness pairs form a closed subset of a product of compacts, so the
  supremum is attained with no fixed point theorem and no subsequence extraction.
  `norm_le_perronRoot` (the Perron root is the spectral radius),
  `perron_eigenvector_unique` (its eigenspace is a line) and
  `eq_perronRoot_of_norm_eq` (strict dominance) follow.  Algebraic simplicity of
  the Perron root is *not* proved; the reality argument runs on strict dominance
  instead, so it is not on the critical path.
* **Generalized Vandermonde positivity**, `det[x_i^{k_j}] > 0` for
  `0 < x_1 < ⋯ < x_m` and `k_1 < ⋯ < k_m` — `GenVandermonde.det_genVandermonde_pos`,
  without Schur polynomials or Jacobi–Trudi, which Mathlib does not have.
  Mathlib's Descartes' rule of signs (`roots_countP_pos_le_signVariations`) makes
  the determinant nonvanishing, and the cone of increasing positive nodes is
  convex, so the sign is constant and one evaluation pins it.  The bridge lemma
  `signVariations P < P.support.card`, which Mathlib does not state, is proved
  there too.  This is what makes the smoothing kernel totally positive, since
  `[t^{(i-j)^2}]` is a positive diagonal conjugate of `[(q^i)^j]` with
  `q = t^{-2}`.
* **Triangularization over `ℂ`** — absent from the pinned Mathlib revision, in flight as a PR chain,
  and vendored from it (`Vendor.MathlibPR.PR39834.SchurTriangulation`,
  `Vendor.MathlibPR.PR39837.MatrixSchurTriangulation`, by Matteo Cipollina).
  `TotallyNonneg.charpoly_compound_complex` composes it with the similarity invariance of
  `charpoly (∧^r A)` and the triangular case; `GantmacherKrein.charpoly_compound_complex_all` pulls
  one triangular form out in front of every order at once, which is what comparing orders needs.
* **Total positivity as a class.**  Absent; the single open PR,
  `feat(LinearAlgebra): totally nonnegative matrices` (#41813), defines the class
  and a basic API, not any of the above.  `Bidiagonal.MinorsNonneg` and
  `PerronFrobenius.MinorsPos` are the local definitions, and
  `GenVandermonde.minorsPos_genVandermonde` inhabits the strict one, so none of
  these results is a statement about an empty class.
* **Continuity of the characteristic polynomial's coefficients**, and
  **closedness of the split monic polynomials** — `SplitLimit`.  Mathlib has the
  Cauchy root bound (`Polynomial.cauchyBound`) but neither of these; both follow
  from `Polynomial.coeff_mul` being a finite sum.

**What is *not* missing.**  The finite Aissen–Schoenberg–Whitney direction — the
Toeplitz matrix of `∏_{ν<N}(1 + y_ν t)` with `y_ν ≥ 0` has every minor
nonnegative — is `ToeplitzMul.minorsNonneg_rootProd`.  Nor is its strict
counterpart: the §3 Sturm hypotheses hold for `e^t`, whose window determinants
are Vandermonde determinants over factorials and whose minors are limits of the
finite case (`ExpSymbol`).

`scripts/check_tn_spectrum.py` confirms the reality statement independently —
Sturm sequences over `ℚ`, not a float eigensolver — on totally nonnegative
matrices including singular and defective ones.
-/
import ExtSinc.PerronFrobenius
import ExtSinc.StaircaseFactor
import ExtSinc.Sinhc
import ExtSinc.Smoothing

open Filter Topology

namespace ExtSinc.MathlibGaps

/-- **Paper §3 `prop:degree-parity`, `\cite[Cor.~5.5]{Pinkus2010TotallyPositive}` in full.**  The
characteristic polynomial of a totally nonnegative real matrix splits over `ℝ`,
and its roots are nonnegative.  The reality is `Smoothing`, the nonnegativity is
`TotallyNonneg`. -/
theorem eigenvalues_real_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ k, MinorsNonneg k A) :
    Multiset.card A.charpoly.roots = n ∧ ∀ r ∈ A.charpoly.roots, 0 ≤ r :=
  ⟨charpoly_roots_card_of_minorsNonneg A hA, fun _ hr => charpoly_roots_nonneg hA hr⟩

/-! ### Not a gap — the sinc limit

Paper §5 `lem:weighted-divdiff`, `eq:weighted-sinc`, and through it §7
`thm:hierarchy`.  It looks like a steepest-descent estimate and is not one; the
same goes for the determinant expansion of `thm:exterior-cluster` (iii), and the
two are the easiest items on this page to misfile.

Take the determinant expansion first.  Its error term is `O(q_K^n)` with `q_K < 1` — geometric,
which is what a gap between two solution moduli produces; a saddle contributes
algebraic `1 + O(1/n)` corrections instead, and neither "steepest descent" nor
"saddle" occurs anywhere in that proof.  What it consumes is the Andréief
identity, deformation of the `k` contours past a cluster of simple poles, an ML
bound comparing `R^{-n-k}` on the outer contour with `s_k^{-n-k}` at a selected
pole, Rouché for the continuity of the ordered moduli, and Cauchy's estimate for
the derivative.  Three of those are proved: `ContourAndreief` for the
identity, `ResidueDeform` for the one-variable deformation, `ContourTail` for the
ML bound and the geometric rate, on top of `ArgumentPrinciple.rouche`, which is
unconditional: `‖g‖ < ‖f‖` on the circle gives `f` and `f + g` the same number of
zeros inside, and `rouche_of_analytic` supplies both factorizations from those
same hypotheses.
`RankOneExterior` assembles them into `eq:exterior-determinant-asymptotic` at
`k = 1`, with an explicit constant.  The deformation takes the hypotheses a
caller has — regular on the punctured annulus, one simple pole per selected root
— rather than a supplied decomposition: the regular part is built by subtracting
the principal parts and filling in the removable singularities, which is
Mathlib's `Complex.differentiableOn_update_limUnder_of_isLittleO`.  The residue
decomposition over subsets of the cluster is assembled at general `k` in
`ClusterResidue`: `circleIntegralPow_cluster_split` splits the `k`-fold integral,
and `relative_error_amplitude_le_geom_fixed_z` bounds the `ℓ ≥ 1` terms by
`C(s/R)^{n+k}` against `𝒜_k𝔯_k^{-n}` at a fixed `z`.  What is not reached there is
uniformity in `z` over a compact with a single `q_K`; nor is the collision case, where
`../scripts/verify_residue_contour_expansion.py` shows no termwise bound exists
and the paper routes through the maximum principle instead.  Also unformalized
is the identification of the coefficient integral with the Taylor coefficient of
the pencil: `ContourAndreief` and `RankOneExterior` both take the coefficient
integral as the interface, which is where the paper's proof starts.

The **sinc limit is not** a steepest-descent estimate either.  Reading the
paper's own proof of
`lem:weighted-divdiff`: the symmetrized divided difference of an exponential is a
`sinh`, `sinh` on the imaginary axis is `sin`, and the chart `p = p(w)` carries
`p_c - λ/n²` to an exponential rate converging to `iπ√(λ/𝒞)`.  No stationary
phase and no Laplace method appear anywhere in it.

`Sinhc` proves that, sorry-free: `Sinhc.weightedQuot_div_crit` is the ratio
identity `Q(w)/Q(0) = (p_c/p)·sinhc(cw)` for the exact exponential model, and
`Sinhc.tendsto_edgeRatio_exact` is `eq:weighted-sinc` for that model, with no
error term because the model has none.

What remained was the perturbation the paper gets from Cauchy's estimate: that
the true `Φ_n(w) = ψ'(w)ψ(w)^{-N_n}H(ψ(w),p(w))` equals its exponential model
times `1 + ε_n(w)` with `sup_{|w| ≤ C/n}|ε_n| = O(n^{-1})` and, by Cauchy on the
disk of radius `2C/n`, `sup|ε_n'| = O(1)`.  **`EdgePerturbation` closes it.**
`EdgePerturbation.tendsto_perturbedEdgeRatio` proves the sinc limit for any
profile presented as `A_n e^{-c_nw}(1+ε_n)` with `ε_n` analytic on `|w| ≤ R/n`
and bounded by `K/n` there; Cauchy's estimate enters once, through Mathlib's
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, and turns that sup bound
into `|ε_n'(0)| ≤ K/R` uniformly in `n`.  No stationary-phase or Laplace-method
input is used anywhere.

Producing `ε_n` for the paper's own `ψ` and `H` is `TrueProfile`.  Its hypothesis
package is the paper's, stated rather than guessed: `ψ` analytic at `0` with
`ψ(0) = τ > 0` and `ψ'(0) = 1`, and the weight analytic at `0` and nonzero there,
which `TrueProfile.analyticAt_weightComp` produces from an `H` analytic at
`(τ,p_c)` composed with `ψ` and the chart `p(w) = 1/(p_c^{-1} − κw²)`.
`TrueProfile.exists_profileEps_bound` supplies both inputs and
`TrueProfile.tendsto_trueProfileEdgeRatio` is `eq:weighted-sinc` for the true
profile; `TrueProfile.tendsto_morseProfileEdgeRatio` feeds `ψ` in from
`Morse.exists_morse_inverse`, so the route runs from a quadratic critical point of
`f` at a positive real `τ` to the sinc law with no hypothesis on the profile left
standing.

What that does *not* reach is a `SincInputs` witness: its `edgeRatio` field is a
statement about `D_{n,k}`, and the link from `D_{n,k}` to the divided difference is
the `k`-fold residue decomposition of §6 `thm:exterior-cluster` (iii), which stays
open. -/

end ExtSinc.MathlibGaps
