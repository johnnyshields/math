#!/usr/bin/env bash
# Run every verification script for
#   "Exterior inverse laws and sinc-edge hierarchies for Polya-frequency Toeplitz pencils".
# Each script prints PASS lines and ends with ALL PASS; any broken identity raises
# AssertionError and stops with a nonzero exit code.
#
# Section numbers below are the paper's current ones.  Theorem-like environments are
# numbered on one consecutive counter paper-wide (1..41); equations are section-scoped.
set -euo pipefail
cd "$(dirname "$0")"

# Sections, in dependency order.
python3 verify_intro_claims.py       # sections 1, 12 (introduction + concluding remarks)
python3 verify_toeplitz_sturm.py     # section 3
python3 verify_geometry.py           # section 4
python3 verify_edge_model.py         # section 5
python3 verify_exterior_cluster.py   # section 6
python3 verify_sinc_hierarchy.py     # section 7
python3 verify_global_laws.py        # sections 8, 9
python3 verify_scalar_rank_one.py    # section 10
python3 verify_bessel_neutral.py     # section 11 + the section 2 constants

# Independent-route and single-item checks.
python3 check_recurrence_stdlib.py             # dependency-free audit (sections 3, 10)
python3 check_jt_negative_index.py             # dual Jacobi-Trudi for n < k (Lemma 3); sec:0f1 order shift
python3 check_notation4_lagrange_kernel.py     # the Lagrange kernel V(t)=t/h(t) (section 10)
python3 check_bessel_table.py                  # section 11 a=1 table, second route (see its header)
python3 check_packet_sum.py                    # prop:packet-sum on the neutral model (section 6)
python3 verify_multivariate_packet_sum.py      # prop:packet-sum for a jointly holomorphic numerator (section 6)
python3 check_exact_centroid.py                # cor:exact-centroid, third route (sections 10, 12)
python3 check_moment_laplace.py                # the endpoint Laplace step of eq:staircase-moment-asymptotic (section 9)
python3 check_moment_step_uniformity.py        # the e^{-s} replacement preceding that step (section 9)
python3 check_phase_argument_uniformity.py     # local uniformity of the argument series of cor:staircase-phase (section 9)
python3 check_circular_rigidity_zero_radius.py # lem:circular-rigidity at a zero radius R = x_nu (section 4)
python3 check_boundary_packet_singularity.py   # the boundary pair of lem:edge-packet as a collision (section 7)
python3 check_edge_packet_count.py             # the incomplete-packet count J of lem:edge-packet (section 7)
python3 check_beta_rank_one.py                 # eq:staircase-beta at k=1, both models, closed forms (section 7)
python3 check_scalar_fails.py                  # rem:scalar-fails: the scalar radius of convergence at r=2 (section 5)
python3 check_tn_spectrum.py                   # eigenvalues of a totally nonnegative matrix are real and >= 0 (section 3)
python3 check_smoothing_dichotomy.py           # the smoothing kernel is totally positive, and the compound dichotomy (section 3)
python3 check_jacobi_pencil_bridge.py          # Jacobi's complementary minor identity, eq:dual-JT, the Moebius spectrum (section 3)
python3 check_edge_perturbation.py             # the Cauchy-estimate perturbation of eq:weighted-sinc (sections 5, 7)
python3 check_edge_morse_decomposition.py      # Phi_n = A_n e^{-c_n w}(1+eps_n) with eps_n = O(1/n), eps_n' = O(1) (section 5)
python3 check_finite_symbol_staircase_sign.py  # finite PF symbols give sign-changing and vanishing staircase minors (sections 1, 3, 7)
python3 check_one_root_staircase_reduced.py    # the one-root symbol: P_{n,1} is a monomial, so the edge separation is a computation (sections 3, 7)
python3 check_scalar_power_sums.py             # eq:exact-power-sums in log-derivative form; the ell <= n range is exactly sharp (section 10)
python3 check_exp_symbol_windows.py           # the exponential symbol inhabits the section 3 Sturm hypotheses: the Vandermonde window determinant and the nonnegative minors
python3 check_sturm_edge_equivalence.py        # the edge separation and the endpoint positivity are equivalent on a strict Sturm array (sections 3, 7)
python3 verify_sec6_infinity_normalization.py  # deg_p D_{n,k} = n, the normalization at infinity in thm:exterior-cluster (section 6)
python3 check_model_constants_independent.py   # neutral closed forms and the a=1 table from the general formulas (sections 11, 12)
python3 check_neutral_contour_moments.py       # contour residue count against the neutral tail, bridging sections 8 and 11
python3 verify_residue_contour_expansion.py    # the residue/contour expansion of eq:andreief-staircase, and why no termwise bound exists at a collision (section 6)
python3 check_andreief_contour.py               # eq:andreief-staircase in contour form, against k-fold quadrature (section 6)
python3 check_exterior_gap_rate.py              # the decay rate of eq:exterior-determinant-asymptotic is the modulus gap (section 6)
python3 check_cluster_ratio.py                  # the geometric ratio q < 1: spread against gap, and the confining annulus (section 6)
python3 check_symbol_pencil.py                  # the wiring h = 1-f, d from f(-t), w = 1-1/p, and the rank-one count (sections 1, 4, 6)
python3 check_green_annulus.py                  # the polar Laplacian and Green's identity on an annulus (section 11)
python3 check_riesz_delta.py                    # the polar change of variables and the delta at the pole (section 11)
python3 check_scalar_limit.py                   # the rank-one limit measure and the log-moment series of Xi (section 10)
python3 check_edge_packet_ratio.py              # lem:edge-packet to eq:staircase-sinc (section 7)
python3 check_edge_profile.py                   # the limiting profile in the parameter lam (section 7)
python3 check_packet_selection.py               # the packet's residue selection, no distinctness (section 6)
python3 check_vitali.py                         # Vitali: pointwise plus a bound gives uniform (section 7)
python3 check_cluster_discriminant.py           # the residue/Vandermonde factor at any cluster size, and its sign (section 6)
python3 check_packet_deform.py                  # deforming a contour past a packet, through the collision (section 6)
python3 check_lobe_parity.py                    # the enclosed count is even: lobe pairs and conjugate pairs (section 9)
python3 check_scalar_transform.py               # the scalar transform: moment-transform identity and normalization (section 10)

# Figure data, each with its own independent checks.
python3 figure_sinc_hierarchy.py     # Figure 1 (neutral cosine, exterior rank 1)
python3 figure_modulus_ranks.py      # Figure 2 (Bessel a=1, exterior rank 3)

python3 check_circular_modulus_form.py           # lem:circular-rigidity in the modulus form, and that it is stronger (section 4)
python3 check_orderedmod_band_continuity.py      # every ordered modulus continuous off 0, at the ranks and parameters (i) omits (sections 6, 9)
python3 check_momentroot_rate.py
echo "ALL PASS"
