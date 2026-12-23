# Computational supplement — Ribbon Schur equivalence by operator descent

Cross-check scripts for *Ribbon Schur equivalence by operator descent* (`shields-2026-skew-ribbon-operator.tex`).  The paper recovers a common inner factor by comparing boundary operators.  The checks expand the paired operator derivatives and compare quotient support with direct reconstruction of ribbon words.

The proofs in the paper are noncomputational and do not depend on the code here.

## Installation

Reference environment: Python 3.12, SymPy 1.14.0, mpmath 1.3.0.

```bash
python3 -m pip install -r requirements.txt
./run_all.sh
```

## Scripts by section

| Where | Script | Paper section | Content |
|---|---|---|---|
| §1 Thm 1.1, §3 Ex 3.2, §4 Prop 4.1, §5 Cor 5.1 | `check_inner_weights.py` | `sec:introduction`, `sec:repetition`, `sec:quotient`, `sec:factor` | Check the first-asymmetry bound, common factors in both readings, quotient support, cutoff and sampled factors against coarsening counts and literal products. |
| §2 Lem 2.1 | `check_polarization.py` | `sec:operators` | Expand the paired derivatives and recover the six terms of `eq:mixed` without commuting the operators. |

A failed assertion stops the run.  A successful run ends with `ALL PASS`.

## Coverage by section

- **Introduction and factorization.** Enumerate distinct pairs with equal inventories through weight nine.  For nonpalindromic inner and outer words of weights three through nine and three through five, respectively, reverse the outer and reconstruct all common inners in both readings.  A weight-fifteen pair attains both bounds and tests the substitutions on the first two generators.  Two weight-eighteen pairs distinguish whether the opposite reading shares a nonunit inner.
- **Cubic identity.** Check the algebra from the derivative formula to the mixed equation, not the derivation of the formula itself.
- **Sampling and the quotient graph.** Compare polynomial division with the nonnegative step-coordinate recurrence [1].  In `ex:spacing`, check the weight-nine quotient coefficient by coefficient, verify that the chosen reading attains the upper bound in `thm:inner`, and compare the cutoff at five with the literal inner weights of the weight-45 pair.  The scripts do not verify the graph induction or the general repetition argument.

## Dependencies

Refer to `requirements.txt`.

## License

Code is made available under the MIT license (see `LICENSE.txt`), or as
otherwise noted in the comments of the file.

## References

[1] J. Shields, *A proof of ribbon Schur equivalence by mixed derivatives*, preprint, December 2026, DOI: [10.5281/zenodo.25154711](https://doi.org/10.5281/zenodo.25154711).

Refer to the paper for references.
