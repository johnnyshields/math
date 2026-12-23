# Lean formalization

Lean 4 / Mathlib formalization of *Exterior spectral classification for Schoenberg–Edrei
Toeplitz pencils*.  Namespace `EdreiClass`, toolchain `leanprover/lean4:v4.34.1`,
Mathlib pinned at `v4.34.1` (`d13f23b7`).

```bash
lake exe cache get
lake build
```

The build must end exit 0.  Do **not** build on `/mnt/c` — use an ext4 working copy.

There are **no `sorry`s and no project axioms** anywhere in this development.  Where a paper
result needs an ingredient that is not formalized, the ingredient appears as a **hypothesis in
the theorem's type**, so the conditionality is visible in the statement and cannot be mistaken
for a proof.  The places this happens are listed under *Known limitations* below.

## What is proven (unconditionally)

| Result | Paper | Lean |
| --- | --- | --- |
| The symbol has \(d_0=1\) and \(d_1=\gamma+\sum_i\alpha_i+\sum_j\beta_j\) | §2, \eqref{eq:SE-symbol}, \eqref{eq:hchi} | `SESymbol.constantCoeff_series`, `SESymbol.coeff_one_series` |
| \(f=A/C\) division-free as \(fC=A\); the reflection \([t^n]f=(-1)^nd_n\) is an involution | §2, \eqref{eq:fAC} | `SESymbol.evalNegHom_series_mul_denomC`, `evalNegHom_evalNegHom` |
| \(F_p(1-p(1-f))=1 \iff F_pH_p=C\) with \(H_p=(1-p)C+pA\) | §2, \eqref{eq:Hp} | `fp_mul_hpSeries_iff`, `SESymbol.pencilInv_mul_hpSeries` |
| \(D^\vee(z)D(-z)=1\); the involution exchanges \((\alpha_i)\) with \((\beta_j)\), preserves \(\gamma\) and \(d_1\) | §4, \eqref{eq:dual-def} | `SESymbol.dual_series_mul_evalNegHom_series`, `dual_dual`, `coeff_one_dual_series` |
| The two faces of \(\mathcal D_{n,k}\) agree: the \(n\times n\) form \eqref{eq:candD} equals the \(k\times k\) dual Jacobi–Trudi form \eqref{eq:dualJT-main} | §2 | `candMinor_eq_staircaseMinor` |
| A \(k\times k\) determinant with all entries divisible by \(p\) is divisible by \(p^k\), over **any** commutative ring — no positivity, no nonvanishing | §2, \eqref{eq:Pnk} | `det_dvd_pow_of_forall_dvd` |
| The pencil coefficients are \(p\)-divisible in positive degree, so \(P_{n,k}=\mathcal D_{n,k}/p^k\) is defined on every stratum with **no hypothesis** beyond the pencil's defining relation | §2, \eqref{eq:Pnk} | `pdivisible_of_pencil`, `pencilDual_det_dvd_of_pencil`, `pow_dvd_candMinor_of_pencil` |
| \(\deg P_{n,k}\le n-k\) — visible only on the \eqref{eq:candD} face | §2, \eqref{eq:Pnk} | `natDegree_staircaseReduced_le` |
| Remark \ref{rem:zero-inflation}: \(G_p=1-w(p)+w(p)G\) with \(w(p)\in[0,1]\), the origin mass \(1/D(r)>0\), the scaling \(\mathcal D'_{n,k}=r^{kn}N^{-n}\mathcal D_{n,k}\), and the resulting equality of zero sets on \([0,1]\) | §2, `rem:zero-inflation` | `FiniteLaw.gpVal_eq_mixture`, `det_toeplitz_scale`, `FiniteLaw.zeroSet_eq` |
| **Schur polynomials**, absent from Mathlib: bounded-entry semistandard tableaux are a `Fintype`, and `schur` is their generating function | §3, App. B | `BoundedSSYT`, `schur`, `schur_congr` |
| The hook criterion at \(a=0\), as an **iff**: with positive variables \(s_\mu(x_0,\dots,x_{n-1})>0\) exactly when every column of \(\mu\) has height \(\le n\), equivalently \(\mu\) has at most \(n\) rows — the \(\lambda_{b+1}\le a\) of `lem:app-skew-hook` at \(a=0\) | App. B, \eqref{eq:app-skew-hook-criterion} | `schur_pos_iff`, `schur_pos_iff_rowLens_length`, `schur_eq_zero_of_lt_colLen` |
| \(s_{(k^n)}(x_0,\dots,x_{n-1})=(x_0\cdots x_{n-1})^k\), the \(a=0\) branch on the rectangular window | §3, \eqref{eq:hook-criterion} | `schur_rect`, `boundedSSYT_rect_eq` |
| The vanishing half of the hook criterion: \(\gamma=0\), \(a,b<\infty\), \(k>a\), \(n>b\) \(\Rightarrow\Delta_{n,k}=0\), proved from the recurrence \(DC=A\) alone | §3, \eqref{eq:hook-criterion} | `det_hookMatrix_eq_zero_of_recurrence`, `det_hookMatrix_eq_zero_of_rational` |
| The \(\gamma>0\) branch of positivity, through the consecutive-node Vandermonde value | §3, \eqref{eq:hook-criterion} | `det_hookMatrix_expCoeff_pos` |
| \(\Delta_{n,k}\ge0\) for a positive-root symbol, and the rank-one strictness criterion | §3, \eqref{eq:hook-criterion} | `det_hookMatrix_rootProd_nonneg`, `det_hookMatrix_rootProd_one_pos_iff` |
| Corollary \ref{cor:joint-minors} and the (1)\(\Leftrightarrow\)(2) half of Corollary \ref{cor:hierarchy-retention}, as equivalences over \(\mathbb N_\infty\) | §3 | `hook_joint_iff`, `hook_all_iff_not_rational`, `hook_joint_all_iff_not_rational` |
| Möbius rigidity, (4)\(\Rightarrow\)(1) and (4)\(\Rightarrow\)(3): \(d_n=\beta^{n-1}(\alpha+\beta)\), the vanishing of every mixed second staircase, and the generalized Laplace expansion in \(q\) | §3, `thm:mobius-rigidity` | `mobiusSeries_mul_eq`, `det_mixedStaircase_mobius`, `det_add_expand` |
| \(B_n^f(p)\) and \(B_n^{f^\vee}(1-p)\) are related by \eqref{eq:B-duality}, cleared of denominators | §4, `lem:scalar-duality` | `coeff_pencil_duality` |
| \eqref{eq:D-duality} and \eqref{eq:P-duality}, with the sign \((-1)^{k(n+1)}\) and the cancellation \((-1)^{k(k+1)}=1\); valid across degree drops and vanishing strata | §4, `thm:exterior-duality` | `det_staircase_duality`, `det_staircase_P_duality`, `pPoly_duality` |
| Every zero is reflected by \(p\mapsto1-p\) **with multiplicity**, and the monic normalizations correspond | §4, `cor:zero-reflection` | `rootMultiplicity_reflect`, `roots_reflect`, `monicNorm_reflect` |
| A self-dual \(P_{n,k}\not\equiv0\) of odd degree has \(p=1/2\) as a zero | §4, `cor:self-dual` | `pPoly_selfDual_isRoot_half_of_odd_natDegree` |
| \(T(w)=-w/(1-w)\) is an involution; \(t\mapsto-t\) bijects the two solution sets and \(\mathfrak X_k^{f^\vee}(w)=(-1)^k\mathfrak X_k^f(T(w))\) | §4, \eqref{eq:T-involution}, \eqref{eq:X-duality} | `mobiusT_involutive`, `bijOn_neg_solutions`, `X_duality` |
| \eqref{eq:pencil-matrix}: the staircase window is \(pT_{n,k}+(1-p)S_n^k\) | §5 | `pencilWindow_apply`, `staircaseMinor_eq_det_linear_pencil` |
| The Toda relation \eqref{eq:Toda-new}, on both faces of \(\mathcal D_{n,k}\) | §5 | `toda`, `toda_cand` |
| Desnanot--Jacobi condensation at \(3\times3\), written out on the entries, and its top-left \(2\times2\) block as an actual submatrix determinant, so the identity is condensation and not a polynomial coincidence — over **any** commutative ring, with no condition on \(\det M\); the general case is `Shields.LinearAlgebra.Matrix.DesnanotJacobi`, re-exported here | §5, \eqref{eq:Toda-new}, base case | `det_condensation_three`, `corner_minor_three` (in `Base/Condensation`) |
| The rank-two and rank-three staircase minors of \eqref{eq:intro-staircase} in closed form on the coefficients \(B_m\): \(\mathcal D_{n,2}=B_n^2-B_{n+1}B_{n-1}\), and the \(3\times3\) expansion — the hypotheses \(n\ge1\) and \(n\ge2\) being what keeps every index of the closed form nonnegative, so neither needs the \(B_m=0\) branch of \(m<0\) | §1, \eqref{eq:intro-staircase} | `staircaseMinor_two`, `staircaseMinor_three` (in `Base/Condensation`) |
| \eqref{eq:Toda-new} at \(k=1\) and \(k=2\), **proved from those closed forms rather than assumed**, with the paper's \(\mathcal D_{n,0}=1\) and \(\mathcal D_{n,1}=B_n\): the first is the base rung of the recursion, the second is condensation on the \(3\times3\) staircase matrix, whose four corner minors are \(\mathcal D_{n,2}\) twice, \(\mathcal D_{n\pm1,2}\), and whose central entry is \(\mathcal D_{n,1}\) | §5, \eqref{eq:Toda-new} | `toda_rank_one`, `toda_rank_two` (in `Base/Condensation`) |
| \eqref{eq:pencil-factor}, and that the order of \(\mathcal D_{n,k}\) at \(p=0\) is **exactly** \(k\) | §5, `prop:degree-parity-new` | `staircaseMinor_eq_pencil_factor`, `staircasePoly_order_exactly` |
| Odd \(k\): \(\deg P_{n,k}=n-k\) with all zeros in \((0,1)\).  Even \(k\): \(\mathcal D_{n,k}>0\) on \((0,1)\) | §5, `prop:degree-parity-new` | `degree_parity_new_odd`, `degree_parity_new_even` |
| The abstract strict-interlacing theorem: sign alternation plus the degree bound gives \(m\) **simple** zeros and strict interlacing | §5, `thm:sturm` | `SturmArray.exists_isSturmRoots`, `SturmArray.exists_strict_interlacing`, `SturmArray.IsSturmFamily.card_roots` |
| The staircase array is a strict Sturm array, and every nonrational symbol carries the full odd hierarchy | §5, `thm:sturm`, `cor:nonrational-sturm` | `SturmArray.sturm_roots`, `SturmArray.sturm_interlacing`, `SturmArray.sturm_nonrational` |
| \(Q_n=B_n/(pd_1^n)\) is monic of degree \(n-1\) with \(n-1\) simple zeros in \((0,1)\), strictly interlacing | §5, `thm:first-staircase` | `SturmArray.first_staircase` |
| \(\det(\mathrm{Id}+\xi M)=\sum_J\xi^{\vert J\vert }\det M[J,J]\), hence nonnegative coefficients from total nonnegativity | §6, \eqref{eq:principal-minor-transform} | `det_one_add_smul_eq_sum_principal`, `transfer_fugacity_coeff_nonneg` |
| \eqref{eq:operator-det} with its sign \((-1)^k\), via the block reduction for a matrix whose last \(k\) columns vanish | §6, `thm:transfer` | `det_pencil_eq_transferBlock`, `staircaseMinor_eq_transferBlock` |
| \eqref{eq:transfer-entry} with **no** extra sign, the two \(E_n\) conjugations canceling | §6, `thm:transfer` | `transferBlock_apply_mul_det`, `transferBlock_apply_mul_det_succAbove` |
| \(\det\widehat K_{n,k}\cdot\Delta_{n,k}=\Delta_{k,n}\) — the **signed** identity, stronger than the absolute value \eqref{eq:transfer-determinant} states | §6, `thm:transfer` | `det_transferBlock_symbolWindow` |
| \(\xi\) is an increasing bijection \((0,1)\to(-\infty,0)\); the logistic spectrum \eqref{eq:logistic-spectrum}; the even-\(k\) zeros lie outside \([0,1]\) | §6 | `bijOn_fugacity`, `logistic_leftInv`, `logistic_reflect_notMem_Icc` |
| Corollary \ref{cor:operator-dual} as an unconditional statement about two multisets | §6 | `multiset_eq_map_inv_of_logistic`, `one_mem_of_odd_card_of_map_inv_eq` |
| Remark \ref{rem:transfer-not-Hermitian} backed by a witness: a totally nonnegative matrix with all principal minors \(1\) that is not symmetric, not normal, and not diagonally symmetrizable | §6 | `notHermitianWitness_not_diagSymmetrizable` |
| The two alternants of \eqref{eq:andreief}, with the reversal sign \((-1)^{k(k-1)/2}\) | §7, `lem:andreief` | `det_alternant_asc`, `det_alternant_desc` |
| The Andréief representation \eqref{eq:andreief} itself | §7, `lem:andreief` | `det_staircase_eq_andreief` |
| The root-subset expansion \eqref{eq:root-subset} with the amplitude \eqref{eq:Asubset} in residue-free form | §7, `prop:root-subset` | `det_staircase_eq_root_subset`, `amplitude_eq_residue_free` |
| The poles of the quotient symbol are removable: \(C(-y_j)=0\Rightarrow H_p(-y_j)=pA(-y_j)\ne0\) | §7 | `hpPoly_eval_of_isRoot_C`, `hpPoly_eval_ne_zero_of_isRoot_C` |
| The degree-at-infinity condition \(n\ge k+\deg C-\deg H_p\) is exactly what kills the residue at infinity | §7, `prop:root-subset` | `outer_degree_lt_neg_one_iff` |
| \(\mathcal U_{f,k}(z)=\log\vert z\vert +o(1)\) from \(\mathfrak X_k(w)/w\to a_k\ne0\) | §8, \eqref{eq:Uk}, \eqref{eq:ak} | `tendsto_potential_sub_log_norm_cobounded` |
| The finite potential identity \(\tfrac1m\log\vert Q(z)\vert =\int\log\vert z-p\vert \,d\mu\) for a monic \(Q\) | §8, \eqref{eq:potential-identity} | `logPotential_empirical` |
| \(\mathcal U_{f,k}(z)=\mathcal U_{f^\vee,k}(1-z)\), and \(\mu_{f,k}=(p\mapsto1-p)_\#\mu_{f^\vee,k}\) | §4, \eqref{eq:measure-duality} | `logPotential_map_reflect`, `potential_duality`, `measure_duality_of_tendsto` |
| **Moment convergence \(\Longleftrightarrow\) weak convergence** for probability measures charging nothing outside a fixed compact interval, along an arbitrary filter — Weierstrass plus a clamp, no compactness needed | §8, \eqref{eq:weak-exterior} | `tendsto_of_tendsto_integral_pow`, `tendsto_integral_of_tendsto`, `tendsto_iff_tendsto_integral_pow` |
| Moment determinacy on a compact interval (the uniqueness half of the Hausdorff moment problem), and Prokhorov compactness for measures concentrated on a fixed compact set | §8 | `eq_of_forall_integral_pow_eq`, `isCompact_setOf_measure_compl_eq_zero`, `exists_subseq_tendsto` |
| The \(k\)-th moment of an empirical root measure is the normalized \(k\)-th power sum, i.e. `MvPolynomial.psum` at the roots — the hook for Newton's identities | §8 | `integral_pow_empirical`, `integral_pow_empirical_eq_psum` |
| Support confinement to \([0,1]\), for the empirical measures and for any weak limit | §8, \eqref{eq:support-switching} | `support_empirical_subset_Icc`, `support_subset_of_tendsto` |
| A self-dual limit is invariant under \(p\mapsto1-p\) | §4, `cor:self-dual` | `map_reflect_eq_self`, `measure_preimage_reflect` |
| The complex cardinal sine is **even**, which is what makes \(\operatorname{sinc}(\pi\sqrt{\lambda/\mathcal C})\) branch-independent | §9, \eqref{eq:sinc-upper} | `csinc_neg`, `sinc_pi_mul_congr_sq`, `csinc_pi_mul_congr_sq` |
| The positive zeros of the limiting edge profile are **exactly** the lattice \(\{j^2\mathcal C:j\ge1\}\) | §9, \eqref{eq:root-upper} | `edge_zero_iff`, `csinc_eq_zero_iff` |
| **A Hurwitz-type uniqueness theorem over \(\R\)**: uniform convergence alone does *not* localize a unique zero — \(x+i^{-1}\sin(i^2x)\to x\) uniformly on \([-1,1]\) with unboundedly many zeros — but convergence of the derivatives does | §9, \eqref{eq:root-upper} | `eventually_unique_root_window`, `eventually_no_intruder` |
| The derivative of the edge profile in closed form, nonzero at every lattice point \(j^2\mathcal C\) | §9, \eqref{eq:root-upper} | `edgeProfileDeriv`, `hasDerivAt_edgeProfile`, `sincLineDeriv_natCast_ne_zero` |
| **Index matching for \eqref{eq:root-upper}**: with \eqref{eq:sinc-upper} and derivative convergence, the approximants eventually have exactly one zero per window, none between, and a strictly increasing enumeration matching the lattice index for index | §9, `thm:two-sinc` | `eventually_root_enumeration`, `eventually_root_near_lattice_indexed` |
| The argument principle over \(\C\), built from `circleIntegral.integral_sub_inv_of_mem_ball` and Cauchy's theorem, Mathlib carrying neither | §9 | `Shields.argumentPrinciple`, `Shields.circleIntegral_sum_sub_inv`, `Shields.circleIntegral_logDeriv_eq_zero`, exported by `EdreiClass/ZeroCounting.lean` |
| A **conditional** Rouch\'e over \(\C\): the zero counts agree once the count is known continuous in the parameter, which is weaker than `Shields.rouche` and is what the edge argument consumes | §9 | `rouche`, `continuous_circleIntegral_param` |
| \(\xi(q)-\xi(p)=(q-p)/(pq)\) exactly, and the Jacobian \(p'(\xi)=p(\xi)^2\) | §9, `cor:fugacity-transport` | `fugacity_sub_fugacity`, `hasDerivAt_fugacityInv` |
| The Casoratian of an order-\(R\) linear recurrence scales by \((-1)^Rh_R\) per step, over any commutative ring — this replaces the paper's rectangular Berele–Regev factorization | §10, `prop:app-terminal-factorization` | `casoratian_succ`, `casoratian_add_nat`, `terminal_casoratian_succ`, `terminal_casoratian_pow` |
| \(\mathcal D_{n,k}\) **is** such a Casoratian window, and the pencil obeys an order-\(R\) recurrence with \(h_0=1\), \(h_R=\ell(p)\) | §10 | `staircaseMinor_eq_casoratian`, `psCoeff_mul_recurrence`, `pencilPolyDenom_mul_pencilInv` |
| \(\ell(p)\) in the three cases, and \([t^a]A=(-1)^aA_*\), \([t^b]C=B_*\) | §10, `thm:terminal-rank` | `ell_case_numer`, `ell_case_denom`, `ell_case_balanced`, `numerPoly_coeff_top`, `denomPoly_coeff_top` |
| The odd-\(R\) collapse \eqref{eq:balanced-collapse} with \(p_*\in(0,1)\); the even-\(R\) affine factor is positive on \([0,1]\), so the terminal rank carries no spectral content there | §10, `thm:terminal-rank` | `balanced_odd_collapse`, `pStar_mem_Ioo`, `balanced_even_pos` |
| The cut-off \eqref{eq:rational-cutoff}, vanishing direction: \(k>R\) and \(n>b\) give \(\mathcal D_{n,k}=0\), over any commutative ring | §10, `thm:rational-orders` | `candMinor_eq_zero_of_rational`, `staircaseMinor_rational_eq_zero` |
| The recurrence lift with its **threshold \(\max(a,b)\)**: the deformed \(c_m(p)\) inherit the symbol's order-\(b\) recurrence only above index \(b\), the residue at \(m\le b\) being \((1-p)(-1)^mC_m\) — this is exactly the gap between `thm:hook`'s cut-off and \eqref{eq:rational-cutoff}'s | §10, `prop:app-cutoff` | `candCoeff_recurrence` |
| \(\mathcal D_{n,k}(1)=\Delta_{n,k}\), and \(\mathcal D_{n,k}\) as a hook window in the deformed coefficients | §10 | `candMinor_one_eq_det_hookMatrix`, `candMatrix_eq_hookMatrix` |
| On the staircase domain \(n\ge k\) the second cut-off condition \(n>b\) is automatic | §10, \eqref{eq:rational-cutoff} | `denom_lt_of_terminal_lt` |
| Terminality of \(R=\max(a,b)\) for a pure polynomial symbol (\(b=0\)): \(R\) is the greatest nonvanishing rank | §10, `thm:terminal-rank` | `isGreatest_nonvanishing_rank_poly`, `candMinor_forall_eq_zero_iff_poly` |
| **The anchor \eqref{eq:terminal-resultant} itself**: \(\mathcal D_{b,R}(p)=K_{A,C}\,p^b\) for any \(R\ge\max(a,b)\), over any commutative ring — so `thm:terminal-rank` needs no hypothesis on the initial value | §10, `eq:terminal-resultant` | `staircaseMinor_terminal_anchor`, `casoratian_terminal_anchor` |
| The constant in resultant-free form \(K_{A,C}=\prod_j(\beta_j^{R-a}\prod_i(\beta_j+\alpha_i))\), equal to the paper's \(\prod_j\beta_j^RA(-\beta_j^{-1})\), and \(K_{A,C}>0\) — the sign `cor:atomic-compactification` needs | §10, \eqref{eq:terminal-resultant} | `terminalConst_eq`, `terminalConst_eq_prod_eval`, `terminalConst_pos` |
| The three steps: \(p^b\) factors out of the \((b,R)\) window; the window slides from \(a\) to \(R\) at cost \(B_*^{R-a}\); and the window at \(a\) evaluates to \(\prod_{i,j}(\alpha_i+\beta_j)\) | §10, `prop:app-terminal-factorization` | `candMinor_eq_pow_mul_det`, `casoratian_rank_shift`, `casoratian_ratio_eq_resultant` |
| \eqref{eq:terminal-general} and the three cases of `thm:terminal-rank`, **unconditionally** | §10, `thm:terminal-rank` | `terminal_factorization_of_roots`, `terminal_case_numer_of_roots`, `terminal_case_denom_of_roots`, `terminal_case_balanced_of_roots` |
| The endpoint atom densities \(\theta_0,\theta_1\) as limits of the ceiling sums | §10, `cor:atomic-compactification` | `tendsto_delta_zero_density`, `tendsto_delta_one_density` |
| \(\ell(x)=\log\tanh(x/2)\) has \(\ell'=1/\sinh\) and is strictly concave | §11, `thm:q-rank-order` | `QModel.hasDerivAt_ell`, `QModel.ell_strictConcaveOn` |
| \(M_{q,k+2}<M_{q,k}\), hence the strict outward nesting \(I_k\subsetneq I_{k+2}\) of \eqref{eq:q-band-order} | §11, `thm:q-rank-order` | `QModel.bigL_add_two_lt`, `QModel.q_band_ssubset` |
| \(D_q^\vee=D_q\) on the truncations, which is why the bands are symmetric about \(1/2\) | §11 | `QModel.qDTrunc_selfDual` |
| The packing minimum \eqref{eq:app-packing-bound} as an `IsLeast` — the bound **and** its sharpness at the periodic set \eqref{eq:app-periodic-set} | App. B, `lem:app-packing` | `Packing.packing_isLeast`, `Packing.packing_bound`, `Packing.packing_bound_attained` |
| Both ceiling identities behind \eqref{eq:app-order-raw}\(\to\)\eqref{eq:app-order-delta} | App. B | `Packing.sum_ceilDiv_eq_packing`, `Packing.rawOrder_eq_delta0` |
| The row-subset expansion of \(\det(pA+(1-p)B)\), and the sign collapse \((-1)^{\sum I_C+\sum J_C}=(-1)^{k\vert C\vert }\) | App. B, \eqref{eq:app-Laplace} | `Packing.det_pencil_eq_sum_piecewise`, `Packing.neg_one_pow_sum_sdiff_shift` |
| **Laplace expansion along a set of rows**, absent from Mathlib (which expands one row at a time): \(\det M=\sum_{\vert t\vert =\vert s\vert }(-1)^{\sum s+\sum t}\det M[s,t]\det M[s^c,t^c]\) | App. B, \eqref{eq:app-Laplace} | `det_eq_sum_minor_mul_compl`, `det_add_eq_sum_minor` |
| Hence \eqref{eq:app-Laplace} itself with no structure assumed of either factor, the sign collapse to \((-1)^{k\vert C\vert }\) once the second factor is the shift, and \eqref{eq:app-valuation-minor} with only nonnegativity of the minors left to the caller | App. B, `lem:app-Laplace` | `det_pencil_eq_sum_minor`, `sign_mul_minor_shiftPow`, `shiftPencil_eq_sum`, `order_eq_min_of_shiftPencil` |
| Only one of \(\delta_0,\delta_1\) can be nonzero | App. B, `prop:app-order-one` | `Packing.delta0_delta1_exclusive` |
| **`lem:app-log-kernel`**, both assertions: `p ↦ log\|· − p\|` is continuous `[0,1] → L¹(Q)` with compact image, and the kernel is locally integrable in the plane — proved without polar coordinates, from a slice bound whose dominating function is uniform in `p` | App. A, `lem:app-log-kernel` | `integrableOn_log_norm_sub`, `continuous_logKernelL1`, `isCompact_image_logKernelL1` |
| \eqref{eq:app-potential-L1} pointwise, in \(L^1(Q)\) for \(Q\) meeting \([0,1]\) where both potentials are unbounded, and for empirical measures of the rank-\(k\) zeros | App. A | `tendsto_integral_abs_logPotential_sub`, `tendsto_integral_abs_logPotential_empirical_sub`, `integrableOn_logPotential` |
| **`lem:app-andreief`** in full — the identity at both arguments, the uniform radius \(r_0\) with the two lower bounds of \eqref{eq:app-denominator-lower}, and convergence of the integrals and determinants as \(N\to\infty\) | App. A, `lem:app-andreief` | `det_staircase_eq_andreief_of_taylor`, `exists_radius_norm_pencilFun_ge_approx`, `tendsto_det_staircase_of_tendstoUniformlyOn` |
| The one-variable deformation past a cluster of simple poles, from punctured regularity alone with no residue theorem assumed; \eqref{eq:app-residue-cancellation}; and `prop:app-local-extraction` at rank one with an explicit constant | App. A, `prop:app-local-extraction` | `circleIntegral_deform_of_simplePoles`, `residue_cancellation`, `local_extraction_rank_one` |
| **`lem:app-quadratic-cancellation`**, with the two branches exactly \(\psi(u)\) and \(\psi(-u)\) in the Morse coordinate, so \eqref{eq:app-quadratic-limit} is computed rather than estimated | App. A | `quadratic_cancellation_limit` |
| **`lem:app-confluent-amplitude`** \eqref{eq:app-amplitude-bounds}, **`lem:app-infinity`** \eqref{eq:app-R-infinity} and \eqref{eq:app-leading-coefficient}, and **`lem:app-higher-confluence-amplitude`** with no shift on the right, which is the \(n\)-independence | App. A | `amplitude_bounds_of_isCompact`, `rootProduct_linear`, `leadingCoeff_asymptotic`, `det_hankel_poly_grid` |
| **`lem:app-product-convergence`** in full, including \eqref{eq:app-Cm-convergence} at every order \(m\) and the kernel clause, on genuine infinite products; plus the lower-bound clause of `lem:app-subset-gap` | App. A | `tendstoUniformlyOn_iteratedDeriv_edreiHApprox`, `tendstoUniformlyOn_edreiFApprox`, `eventually_half_le_norm_edreiHApprox` |
| The finite cross-rank counterexample, derived from Euler's identities and the pencil recurrence — no coefficient is ever tabulated | App. C, `prop:app-cross-rank` | `CrossRank.cross_rank_counterexample` |
| The **order-two Laurent decomposition**: for \(F\) holomorphic near \(\zeta\), \(F(z)/(z-\zeta)^2\) splits as \(F(\zeta)/(z-\zeta)^2+F'(\zeta)/(z-\zeta)+G(z)\) with \(G\) holomorphic, so the residue is \(F'(\zeta)\) and only it survives a deformation.  Iterating `dslope` twice gives both coefficients and the regular remainder in one step, with no Taylor series | §6, `prop:app-local-extraction` | `Shields.eq_principalPart_two`, `Shields.circleIntegral_deform_double_poles` |
| **The deformation past a double pole, from a quotient presentation.**  Near \(\zeta\) the integrand is \(F(z)/(z-\zeta)^2\) with \(F\) holomorphic, elsewhere in the annulus holomorphic; the deformation then picks up \(2\pi i F'(\zeta)\).  Shorter than its simple-pole counterpart, and for a reason: the regular part is not searched for as a removable-singularity limit but *given*, as the twice-iterated `dslope`, so the only patching left is at \(\zeta\) itself.  A simple pole is the case \(F(\zeta)=0\), so one hypothesis covers both orders with no case split | § 6, `prop:app-local-extraction` | `Shields.circleIntegral_deform_double_pole_of_quotient` |
| **`prop:app-local-extraction` at rank one when the pair has merged**, which the proposition's simple-root hypothesis excludes.  With \(H_z(t)=(t-\zeta)^2H(t)\) and \(H\) nonvanishing near \(\zeta\), the extracted term is \(-F'(\zeta)\) for \(F(t)=t^{-n-1}C(t)/H(t)\) --- the order-two counterpart of the simple case's \(-\zeta^{-n-1}C(\zeta)/\partial_tH_z(\zeta)\), whose denominator is exactly zero here.  The error bound is unchanged, the outer circle not knowing that anything has happened | § 6, \eqref{eq:app-local-error} | `Deformation.local_extraction_rank_one_double`, `Deformation.norm_outer_error_le` |
| **A locally geometric remainder is uniformly negligible on a compact set.**  A bound \(\lVert r_m\rVert\le Cq^m\lVert d_m\rVert\) holding *near* each point, with \(q<1\), holds on the whole set with one pair of constants, and then \(r_m/d_m\to0\) uniformly.  The collapse is a finite subcover plus a maximum, stated for a **directed** family rather than a monotone order --- a `SemilatticeSup` on the constants would lose exactly the \(q<1\) clause, the admissible pairs not being upward closed.  Neither a nonvanishing \(d\) nor a nonnegative \(C\) is needed | App. A, \eqref{eq:app-local-error} | `Shields.exists_forall_of_isCompact_of_directedOn`, `Shields.tendstoUniformlyOn_div_of_local_geometric` |
| **The packet split with a uniformly negligible remainder**, which is the hypothesis `tendstoUniformlyOn_div_add_of_negligible` consumes: the identity holds at every index and parameter, and the remainder is negligible against the scale, uniformly on a compact parameter set | § 9, \eqref{eq:two-cluster} | `PacketUniform.exists_rem_tendstoUniformlyOn_of_local` |
| **The modulus gap at rank \(k\) as a threshold**: `HasModulusGap` holds exactly when some radius carries \(k\) roots strictly inside and **none on it**, so it is a property read off a family by sorting its moduli.  Under it the packet of size *exactly* \(k\) exists and is unique --- uniqueness needing no gap, existence being what the gap buys --- and the separating radius and \eqref{eq:app-local-error}'s `hgap` follow at every configuration drawn from the packet.  The gap **fails on a tie**, which is `Shields.not_forall_lt_of_eq` in the concrete | § 6, `lem:no-escape`; App. A, `lem:app-subset-gap` | `HasModulusGap`, `hasModulusGap_iff`, `existsUnique_packet_of_hasModulusGap`, `exists_radius_and_hgap_of_hasModulusGap` |
| **The extension of \(\mathfrak X_k\) across the band, from the root branches.**  \(\mathfrak X_k(1/z)\) is a product over a *set*, so what makes it analytic is that the set is **locally constant** --- and it is, the separation being finitely many strict inequalities between continuous functions, with uniqueness forcing the *same* set rather than merely one of the same size.  The rest is a finite product.  What is **not** asked, and is false, is that the modulus-selected product be analytic across the band | § 7, `cor:phase-density` | `eventually_packet_eq`, `tendsto_vertical_of_packet_branches` |
| **\eqref{eq:app-packet-extraction} at the actual residue terms**: `MixedRatio.norm_rootTerm_eq` at \(n=m-k\) turns the exponent \(-n-k\) into \(-m\), so the base is the selection's root product.  The amplitude is *not* parameter-free --- it carries the squared Vandermonde and the residue denominators --- so the constant can only be a **bound** on it, which is why the equality form of the collapse is the wrong shape here | App. A, `prop:app-local-extraction` | `rootAmp`, `norm_rootTerm_eq_amp`, `exists_rem_tendstoUniformlyOn_rootTerm` |
| **The Schoenberg--Edrei sum's elementary half**: \(1+\sum a_i\le\prod(1+a_i)\) for nonnegative terms, so bounded partial products give bounded partial sums and the series converges.  The summability is therefore not a hypothesis about the *family* but a consequence of a bound on the *symbol*; what remained of the direction was the growth estimate, not anything about sums --- and both halves of *that* are now proved, in `SchoenbergGrowth`.  The bound is load-bearing --- the constant family's products grow like \(2^n\) and its sum diverges | § 4, `thm:Pick-Edrei` | `one_add_sum_le_prod_one_add`, `summable_of_bounded_prod_one_add`, `summable_inv_of_bounded_prod` |
| **The interface charge in the linear model**, which pins the constant a general co-area proof must produce: \(\max(a,b)=b+\tfrac12(d+\lvert d\rvert)\) isolates the non-harmonic part as \(\lvert d\rvert/2\), and at \(d(w)=s\operatorname{Re}w\) its mean-value defect is \((s/\pi)\lvert R\rvert\) --- **linear** in \(R\), which is the signature of a one-dimensional density where an area would give \(R^2\).  \(\int_0^{2\pi}\lvert\cos\rvert=4\) is proved here, Mathlib carrying no \(\int\lvert\cos\rvert\) | § 8, `prop:collision-filter` | `integral_abs_cos_two_pi`, `circleAverage_abs_re`, `circleAverage_half_abs_linear` |
| **The packet side of that hypothesis**: a subdominant term of modulus \(C_s P_s(y)^{-m}\) whose product exceeds the dominant scale by the gap factor \(1/q\), against a scale \(S(y)^{-m}\), is a geometric bound at rate \(q\).  Raising the gap to \(-m\) is what turns it into the rate.  Nothing is uniform in the parameter beyond the ratio --- \(S\) and \(P\) both move with it, and only the gap is held --- and the constant is a maximum over the finitely many subdominant selections | App. A, \eqref{eq:app-packet-extraction} | `PacketUniform.local_geometric_of_gap`, `PacketUniform.exists_rem_tendstoUniformlyOn_of_gap` |
| \(\texttt{cor:phase-density}\) **with its dependency in the type**: an extension of \(G\) across the real axis, continuous at each real point and agreeing with \(G\) above it, yields the Riesz density \(-\operatorname{Im}(G_{\mathrm{ext}})/\pi\) outright.  Only continuity is used, not analyticity, and the hypotheses are witnessed satisfiable | §11, `cor:phase-density` | `PoissonDensity.tendsto_vertical_of_continuousAt`, `plemeljBoundary_of_continuousExtension`, `plemeljBoundary_extension_nonvacuous` |
| **The logarithmic derivative passes to a locally uniform limit**, wherever the limit does not vanish.  Mathlib carries the *pointwise* statement (`Complex.logDeriv_tendsto`, and `logDeriv_tprod_eq_tsum` for a product); what is absent is the uniform upgrade, and it is a different argument --- a uniform quotient needs the denominator bounded below on each compact set, which a nonvanishing continuous function supplies.  Non-vanishing is assumed of the **limit** only; the approximants inherit it, which is Hurwitz in the one form this needs | § 4, `thm:Pick-Edrei` | `LogDerivLimit.tendstoLocallyUniformlyOn_logDeriv`, `LogDerivLimit.logDeriv_tsum_of_tendstoLocallyUniformlyOn` |
| **\eqref{eq:Pick-factorization} at an infinite family, and its \(R=-zf'/f\)**: with zeros and poles listed *with multiplicity*, `edreiProductInf` is \(e^{-\gamma z}\prod(1-z/x_i)/\prod(1+z/y_j)\) built from two canonical products, \(f(0)=1\), and \(-z\,f'/f=\)`edreiRInf` exactly.  `Shields.logDeriv_canonicalProduct` supplies \(F'/F=-\sum(a_n-z)^{-1}\) and one multiplication turns it into the \eqref{eq:PickR} summands.  Non-vacuous at \(x_i=y_i=2^i\), \(z=i\), where summability and pole-avoidance both hold | § 4, `thm:Pick-Edrei` | `PickEdrei.edreiProductInf`, `PickEdrei.neg_mul_logDeriv_edreiProductInf` |
| **`lem:pick-rigidity`'s Pick half at an infinite family**: \(\Im R>0\) on the *open* upper half-plane once the family is nondegenerate.  The strictness comes from a single positive term, which needs the weight series summable --- and it is, read off the same hypothesis through `Complex.imCLM`, so the statement carries no summability the nonnegative form did not | § 4, \eqref{eq:Rprime} | `PickEdrei.summable_weight_of_summable_pickTerm`, `PickEdrei.edreiRInf_im_pos` |
| **\eqref{eq:Rprime} at an infinite family**: at a real point inside the ball \(R'\) is a strictly positive *real* number, the weight \(\gamma+\sum m_ix_i/(x_i-t)^2+\sum n_jy_j/(t+y_j)^2\).  This is `lem:pick-rigidity`'s on-axis half, which `edreiRInf_im` cannot supply --- on the axis \(\operatorname{Im}R=0\) and that identity says nothing.  The pole family's two signs cancel, its atom being the reflected \(-y_j\) and its series being subtracted | § 4, \eqref{eq:Rprime} | `PickEdrei.hasDerivAt_edreiRInf`, `PickEdrei.exists_deriv_edreiRInf_real_pos` |
| **\(R'(0)=\gamma+\sum m_i/x_i+\sum n_j/y_j\) at an infinite family**, the counterpart of `hasDerivAt_edreiR_zero`, which with \(R'(0)=-f'(0)\) is the paper's reciprocal-sum identity.  Term by term, through `hasDerivAt_tsum_of_isPreconnected` on a ball inside half the atom modulus, where a term's derivative is at most \(4m_i/x_i\) and the Schoenberg--Edrei sum dominates it.  The radius is a hypothesis rather than constructed: it exists whenever the multiplicities are positive, and constructing it would add that argument without changing the identity | § 4, \eqref{eq:Rprime} | `PickEdrei.hasDerivAt_pickTerm`, `PickEdrei.hasDerivAt_edreiRInf_zero` |
| **`lem:circular-rigidity` at an infinite family**: two points of the same modulus at which `edreiProductInf` has the same modulus are equal or conjugate.  The route is `RootCount`'s --- \eqref{eq:angular-monotone} as an algebraic identity, the squared modulus of each factor depending on \(z\) only through \(\lVert z\rVert\) and \(\operatorname{Re}z\) --- carried across the infinite product by `Shields.norm_canonicalProduct_eq_exp_tsum` with `tsum_lt_tsum` for strictness.  The finite case's nondegeneracy hypothesis **drops**: an \(\mathbb N\)-indexed family is never empty.  The second disjunct is not padding, `eq_or_conj_of_norm_eq_sharp` exhibiting \(i\) and its conjugate | § 7, `lem:circular-rigidity` | `PickEdrei.norm_edreiProductInf_lt`, `PickEdrei.eq_or_conj_of_norm_eq` |
| **`thm:Pick-Edrei`'s forward direction at an infinite family**, with the Schoenberg--Edrei sums as hypotheses: a normalized nonvanishing holomorphic \(f\) on a preconnected open set avoiding the atoms, whose \(R=-zf'/f\) carries the Edrei pole data, is real on the axis and is Pick, equals `edreiProductInf` for some \(\gamma\ge0\).  \(R(0)=0\) is not assumed --- it is \(-0\cdot f'(0)/f(0)\) --- and the representation's constant \(b\) vanishes because every regularized summand does at the origin, which is what the regularization buys and what `PickRepresentation` has to compute as \(\sum_jn_j-\sum_im_i\) instead | § 4, `thm:Pick-Edrei` | `PickEdrei.eq_edreiRInf_of_pick`, `PickEdrei.exists_eqOn_edreiProductInf_of_pick` |
| **Recovering \(f\) from \(R=-zf'/f\)**, which is `thm:Pick-Edrei`'s last step: two nonvanishing holomorphic functions on a preconnected open set with the same \(-zf'/f\) off the origin and the same value at it are equal.  The factor \(-z\) cancels away from the origin and says nothing at it, and it need not: both logarithmic derivatives are analytic, so agreeing on a punctured neighborhood forces agreement at the puncture.  Applied, a normalized \(f\) whose \(R\) is `edreiRInf` **is** `edreiProductInf` | § 4, `thm:Pick-Edrei` | `PickEdrei.eqOn_of_neg_mul_logDeriv_eq`, `PickEdrei.eqOn_edreiProductInf_of_neg_mul_logDeriv` |
| **The canonical representation applies to the infinite family with no change of coordinates**: a summand of \eqref{eq:PickR} *is* the regularized partial fraction \((mx)(1/(x-z)-1/x)\), so `Shields.eq_affine_add_regularizedParts_of_pick` runs at \(c=\)`atomWeightInf`, \(\lambda=\)`atomPointInf`, and its integrability condition \(\sum c_k/\lambda_k^2\) **is** the Schoenberg--Edrei sum.  A Pick function with the Edrei pole data therefore has entire part \(\gamma u+b\), \(\gamma\ge0\) --- the analytic step of `thm:Pick-Edrei`'s forward direction, at an infinite family | § 4, `thm:Pick-Edrei` | `PickEdrei.pickTerm_eq_regularized`, `PickEdrei.hasSum_regularized_edreiRInf`, `PickEdrei.exists_affine_entirePart_of_pick_inf` |
| **The converse half of `thm:Pick-Edrei` at an infinite family**, in one statement: \(f(0)=1\) with no summability at all, \(f(\bar z)=\overline{f(z)}\) because conjugation is a continuous ring homomorphism and each factor is fixed at a real point, and \(\Im(-zf'/f)\ge0\) on the closed upper half-plane.  The three clauses are `PickEdrei`'s `edreiProduct_zero`, `edreiProduct_conj` and `mapsUpper_edreiProduct` at an infinite family, the third read through \(R\) rather than `MapsUpper` | § 4, `thm:Pick-Edrei` | `PickEdrei.edreiProductInf_converse` |
| **\(R\) is a Pick function for an infinite Schoenberg--Edrei factorization**, which is the whole chain in one statement: positive zeros and poles, the Schoenberg--Edrei sum, and \(\Im(-zf'/f)\ge0\) on the closed upper half-plane | § 4, `thm:Pick-Edrei` | `PickEdrei.im_neg_mul_logDeriv_edreiProductInf_nonneg` |
| **The Edrei factors' logarithmic derivatives are the \eqref{eq:PickR} summands**: \(-z\,(g'/g)(z)\) is \(m z/(x-z)\) for a zero factor \((1-w/x)^m\) and \(n z/(z+y)\) for a pole factor \((1+w/y)^{-n}\).  With Mathlib's `logDeriv_tprod_eq_tsum` these are what make \(R=-zf'/f\) of an infinite product equal `edreiRInf` | § 4, \eqref{eq:Pick-factorization} | `PickEdrei.neg_mul_logDeriv_zeroFactor`, `PickEdrei.neg_mul_logDeriv_poleFactor` |
| **\eqref{eq:PickR} at an infinite family**: the Schoenberg--Edrei sum \(\sum m_i/\lvert x_i\rvert<\infty\) alone makes the series converge off the poles, \(R(0)=0\), and \(\operatorname{Im}R=\operatorname{Im}z\cdot R'\) with \(R'\) the weight of \eqref{eq:Rprime} --- so \(R\) is a Pick function on the closed upper half-plane.  **The paper's summand IS the regularized partial fraction**: \(mz/(x-z)=(mx)(1/(x-z)-1/x)\) identically, weight \(c=mx\), so nothing has to be subtracted afterwards and what diverges is the *un*regularized \(c/(\lambda-u)\), whose terms tend to \(m\).  The pole family is the zero family reflected, so one summand lemma serves both | § 4, `thm:Pick-Edrei` | `PickEdrei.summable_pickTerm`, `PickEdrei.edreiRInf_im`, `PickEdrei.edreiRInf_im_nonneg` |
| **The logarithm of \eqref{eq:Gk} is not part of the data.**  Differentiating \(\exp\circ L=Y\) gives \(L'=Y'/Y\) at once, so every analytic branch of \(\log Y\) has the same derivative and the logarithmic derivative is single-valued wherever \(Y\) is analytic and nonvanishing --- no branch, no cut, no choice.  What `cor:phase-density`'s extension asks for is therefore analyticity and non-vanishing of \(\mathfrak X_k\) itself on a two-sided neighborhood, which is strictly less than continuing a branch and is a statement about \(\mathfrak X_k\) alone | § 7, \eqref{eq:Gk} | `Increment.hasDerivAt_eq_logDeriv`, `Increment.hasDerivAt_comp_inv` |
| **`cor:phase-density` with the extension built rather than assumed**: from \(Y\) analytic and nonvanishing near a real point, the vertical boundary limit exists there and the Riesz density is \(-\operatorname{Im}(-Y'/Y)/\pi\).  The extension is \(-Y'/Y\), continuous because a complex-differentiable function on an open set has an analytic derivative | § 7, `cor:phase-density` | `Increment.tendsto_vertical_of_analytic_nonvanishing`, `Increment.plemeljBoundary_of_analytic_nonvanishing` |
| Negligible remainders do not disturb a **uniform** quotient limit — the uniform counterpart of `tendsto_div_add_of_negligible`, and the combinator a `\lambda`-uniform \eqref{eq:two-cluster} runs through.  Non-vanishing of the perturbed denominator is derived rather than assumed | §9, \eqref{eq:two-cluster} | `EdgeUniform.tendstoUniformlyOn_div_add_of_negligible` |
| **The modulus-minimal packet is a definite object**: two finite sets of equal cardinality each of whose members is strictly below every non-member are equal, so the selected initial segment is *the* packet of its size.  And strict separation cannot split a tie, which is why existence at cardinality exactly \(k\) needs a modulus gap while uniqueness needs nothing | §6, `lem:no-escape` | `Shields.eq_of_forall_lt_of_card_eq`, `Shields.eq_of_forall_norm_lt_of_card_eq`, `Shields.not_forall_lt_of_eq` |
| A single positive lower bound for \(\lVert g\,z\,t\rVert\) over a whole compact parameter set at a fixed contour radius, **with no cover** — so what \(\texttt{lem:app-subset-gap}\)'s finite cover carries is the radius, not the constants | App. A, \eqref{eq:app-denominator-lower} | `RootConvergence.exists_uniform_norm_ge` |
| Both mixed-term constants in the shape \eqref{eq:app-local-error}'s `hfac` consumes — *(an \(n\)-free constant) \(\times\) (its own base)\(^m\)* — each uniform over a compact parameter set and every \(j\le J\), for a residue variable and for an outer one | App. A, \eqref{eq:app-local-error} | `MixedRatio.exists_split_bound_rootResidue_uniform`, `MixedRatio.exists_split_bound_factor_outer_uniform` |
| **Uniform simplicity from pointwise simplicity**: along a continuous root selection on a compact parameter set at each point of which the root is simple, \(\lvert H_p'(\zeta p)\rvert\) has a positive minimum, so the inner factor's residue is bounded by one constant over the set and every \(j\le J\).  The extreme value theorem, not an assumption about the packet | App. A, \eqref{eq:app-local-error} | `continuous_derivative_hpPoly`, `exists_lower_bound_derivative_hpPoly`, `MixedRatio.exists_bound_rootResidue_uniform` |
| The outer one-variable factor of a mixed term bounded by **one constant over a compact set of parameters** and every exponent \(j\le J\), which is the outer half of what a remainder uniform in the microscopic parameter needs | App. A, \eqref{eq:app-local-error} | `MixedRatio.exists_bound_circleIntegral_factor_outer_uniform` |
| The symbol \(F_p=C/H_p\) bounded on a whole **exterior** \(R_1\le\lvert z\rvert\), which is what an outer radius running to infinity needs, from non-vanishing plus \(\deg C\le\deg H_p\) — the degree comparison decided by one coefficient of \(H_p\), and proved sharp.  \eqref{eq:root-subset} at general rank then carries neither \(M\) nor \(R_1\) | App. A, §7, \eqref{eq:root-subset} | `exists_bound_pencilSymbol_on_exterior`, `degree_le_degree_hpPoly`, `Shields.exists_bound_eval_div_of_degree_le`, `Shields.not_bddAbove_norm_eval_div_of_degree_lt`, `DeformAndreief.exists_radius_det_staircase_eq_root_subset_of_degree` |
| The level equation as an **equivalence** in both charts: \eqref{eq:app-level} cross-multiplied (hypothesis-free) and in the paper's \(h=1-f\) form, and \eqref{eq:app-level-infinity} in \(w=1/z\).  The `h` of `eq:hchi` is now the paper's \(1-A/C\) rather than an abstract stand-in, with \(d_1=C'(0)-A'(0)\) | App. A, \eqref{eq:app-level}, \eqref{eq:app-level-infinity} | `mem_levelRoots_iff_level_mul`, `mem_levelRoots_iff_defect`, `mem_levelRoots_inv_iff_defect`, `exists_principal_branch_defect`, `deriv_defect_symbol_zero` |
| \eqref{eq:level}'s normalization \(H_p=p(A+qC)\) at \(q=(1-p)/p\), so the paper's displayed level equation has literally the same zeros; with \(q>0\) on \((0,1)\) | §7, \eqref{eq:level} | `pencil_eq_mul_level`, `mem_levelRoots_iff_level_q`, `symbol_eq_neg_levelParam_iff`, `levelParam_pos` |
| \eqref{eq:app-initial-ones}, previously assumed as `hkI` at eleven sites, now **proved** from \(k\le n\) alone and discharged in the two minor identities | App. B, \eqref{eq:app-initial-ones} | `lt_mem_rowSet`, `toeplitzMinor_compl_pos_iff`, `toeplitzMinor_compl_eq_superSkewSchur` |
| \eqref{eq:ak}'s analytic core: the branch family is **constructed** through given simple zeros, every branch value is a pencil zero at \(z=1/w\), the principal branch is strictly modulus-minimal near \(w=0\), and \(a_k=(\prod_\nu\tau_\nu)/d_1\ne0\).  The level at infinity \(c=1>0\) and `lem:switching-parity`'s exclusion of an odd-rank switch near \(w=0\) are proved | §8, \eqref{eq:ak} | `exists_branchFamily_ak`, `tendsto_exteriorProd_div`, `exists_branch_at`, `eventually_norm_principal_lt`, `notMem_switchingSet_inv` |
| **`SkewJacobiTrudi`**, `det[h_{\lambda_u-\mu_v-u+v}]=s_{\lambda/\mu}(\rho_D)` with no index sets in it, for **both** alphabets and every `m` — the whole Lindström–Gessel–Viennot route built from `Matrix.det` upward, Mathlib carrying no Schur polynomials, no Jacobi–Trudi and no LGV | App. B, \eqref{eq:app-skew-Schur} | `LGVTableauM.skewJacobiTrudi_even`, `LGVOddTableauM.skewJacobiTrudi`, `LGVOddTableauM.nonIntersectingIsSuperSkewSchur` |
| The two tableau bijections, conjugate to each other: non-crossing even pairs are the tableaux of \(\lambda/\mu\), non-meeting odd families those of the **transpose** \(\lambda'/\nu'\).  The transpose is pinned by evaluation — the odd \(2\times2\) determinant on a column is \(e_1^2-e_2e_0=h_2\) | App. B | `LGVTableau.nonCrossingIsSkewSchur`, `LGVOddTableau.nonMeetingIsSkewSchurTranspose`, `elemDet_two_column` |
| The sign-reversing involution at general `m` and arbitrary endpoints, for the even, odd and **mixed** crossing predicates, with no hypotheses; the odd model needs no splice of its own, `spliceAt i` and `eSpliceAt i` agreeing at an odd meeting point | App. B | `LGVInvolution.sum_famWeight_eq_sum_nonIntersecting`, `LGVMixed.sum_mFamWeight_eq_sum_nonIntersecting`, `LGVMixed.spliceAt_eq_eSpliceAt_of_meet` |
| Hence `prop:app-endpoint-orders` unconditionally, and \eqref{eq:app-skew-Schur} on the appendix's own index sets | App. B, `prop:app-endpoint-orders` | `LGVOddTableauM.endpoint_order_uncond`, `toeplitzMinor_eq_superSkewSchur_uncond`, `toeplitzMinor_pos_iff_uncond` |
| The Cauchy transform \(\int(z-p)^{-1}d\mu\) with its integrability off the support, the telescoping \(\Xfrak_{k+2}=\Xfrak_k\chi_{k+1}\chi_{k+2}\), and the log-derivative form of \eqref{eq:G-increment} from \eqref{eq:Gk} carried in the type | §11, `prop:rank-increment` | `cauchyTransform`, `integrable_cauchyKernel`, `exteriorProd_add_two`, `logDeriv_exteriorProd_comp_inv_sub`, `cauchyTransform_add_two_sub` |
| The signed increment has mass zero and vanishes off the union of the two bands; **the negative half outright** — two probability measures whose interval supports are strictly nested at both ends admit *neither* stochastic order, so the increment changes sign.  Symmetry is not needed, and the \(q\)-model is an instance rather than a hypothesis | §11, `prop:rank-increment` | `signedIncrement_univ`, `signedIncrement_eq_zero_of_bands`, `cdf_lt_and_lt_cdf_of_support_ssubset`, `not_stochasticallyLE_and_not_stochasticallyLE`, `q_no_stochastic_order` |
| **`rem:Karlin-hook`'s correction**, which the introduction asserts: Karlin's printed \(k<a+b\) form is refuted *as a universally quantified claim*, at \(a=0\), \(b=2\), \(n=3\), \(k=1\), where \(\Delta_{n,1}=e_n(\beta_1,\beta_2)\) vanishes.  `det_hookMatrix_twoPole_two_one` keeps it non-vacuous | §3, `rem:Karlin-hook` | `det_hookMatrix_twoPole_eq_zero`, `det_hookMatrix_twoPole_two_one`, `not_forall_det_hookMatrix_pos_of_lt_add` |
| **`rem:rational-fugacity-atoms`**: `fugacity 0 = fugacity 1 = 0`, so the fibre over \(\xi=0\) is *both* endpoints and an unrestricted pushforward merges the atoms into one of mass \(\theta_0+\theta_1\); the escape \(\xi(p)\to-\infty\); and the restricted pushforward's mass \(1-\theta_0\) with the \(\theta_1\) atom at \(\xi=0\) | §10, `rem:rational-fugacity-atoms` | `fugacity_zero_eq_fugacity_one`, `fugacity_preimage_zero`, `tendsto_fugacity_nhdsGT_zero`, `map_atomicMix_singleton_zero`, `map_restrict_atomicMix_univ` |
| **Hurwitz's theorem in localizing form**, which Mathlib does not carry: a closed constraint on the zeros survives a locally uniform limit, so a symbol presented as a limit of polynomials with nonpositive real roots has every zero on the closed negative ray | §7, `thm:Pick-Edrei` | `Shields.eventually_exists_zero_of_tendstoUniformlyOn`, `Shields.mem_of_tendstoLocallyUniformly_of_zeros_subset`, `mem_negRay_of_zero` |
| **Exponential type, and the zero count Jensen's inequality gives it**: for \(\lvert f\rvert\le Ae^{c\lvert z\rvert}\) entire with \(f(0)\ne0\), at most \((\log A+2cr-\log\lvert f(0)\rvert)/\log2\) zeros in \(\lvert z\rvert\le r\), hence \(n(r)=O(r)\), and \(o(r)\) for a canonical product | §7 | `Shields.HasExpType`, `Shields.HasExpType.sum_divisor_le`, `Shields.HasExpType.isBigO_sum_divisor`, `Shields.isLittleO_sum_divisor_canonicalProduct` |
| **The Edrei entire factor \(e^{\gamma z}\prod(1+z/x_i)\) is entire of exponential type \(\lvert\gamma\rvert+\varepsilon\) for every \(\varepsilon>0\)** --- the product contributing nothing --- from the summability alone.  These are \eqref{eq:SE-symbol}'s coordinates --- the numerator of \(D\), whose zeros are \(-x_i\) --- not \eqref{eq:PickR}'s, where \(f(t)=D(-t)\) has its zeros at \(+x_i\) | § 2, \eqref{eq:SE-symbol} | `edreiEntirePart`, `hasExpType_edreiEntirePart`, `sum_divisor_edreiEntirePart_le` |
| **The charge density at a general Morse interface.**  The one-sided normal derivatives of \(\lvert d\rvert\) at a regular point of \(\{d=0\}\) are \(\pm\lvert F'(c)\rvert\), so the jump for \(\tfrac12\lvert d\rvert\) is \(\lvert\nabla d(c)\rvert\); and the mean-value defect is \((\lvert\nabla d(c)\rvert/\pi)R+o(R)\), so the linear model's \(1/\pi\) is the constant at every interface point | §8, `prop:collision-filter` | `normalJump_half_abs_sheetGap`, `circleAverage_abs_re_linear`, `tendsto_circleAverage_abs_re_div` |
| **The presentation the ray argument consumes exists for every Edrei entire factor**, infinitely many zeros included: `e^{γz}∏(1+z/xᵢ)` is a locally uniform limit of polynomials with nonpositive real roots, so its zeros lie on the ray with no presentation hypothesis left in the type | § 2, \eqref{eq:SE-symbol} | `IsNegRayLimit`, `isNegRayLimit_edreiEntirePart`, `mem_negRay_of_edreiEntirePart_eq_zero` |
| **Regularity from total positivity alone.**  The `1×1` minors give \(d\ge0\), one `2×2` minor gives log-concavity and another kills internal zeros, hence \(d_{n+1}\le d_1d_n\) and \(d_n\le d_1^n\): the symbol is analytic on \(\lvert z\rvert<1/d_1\) with the radius **explicit**, and entire once the ratios beat every bound.  This is the first clause of Aissen--Schoenberg--Whitney's Theorem 1 | § 7, `thm:Pick-Edrei` | `IsPF`, `IsPF.log_concave`, `IsPF.eq_zero_of_pos_of_eq_zero`, `IsPF.le_pow`, `IsPF.summable_norm`, `IsPF.summable_norm_of_ratio` |
| **Aissen--Schoenberg--Whitney's Lemma 1**: the coefficient sequence of \(1/D(-z)\) is again a Pólya-frequency sequence.  Their Lemma 2 --- \(\Sigma A^{-1}\Sigma\) totally nonnegative --- is `Shields.minorsNonneg_sigmaConj_inv`, and a triangular Toeplitz matrix has determinant 1 and a Toeplitz inverse whose checkerboard conjugate is Toeplitz again | § 7, `thm:Pick-Edrei` | `IsPF.reciprocal`, `IsPF.invCoeff_sign`, `inv_toeplitzLower`, `sigmaConj_toeplitzLower` |
| **A totally positive polynomial symbol has a real negative root**, at \(-1/L\) with \(L=\inf_k h_{k+1}/h_k\) the reciprocal-coefficient ratio infimum.  This is the step the classical proof takes through Pringsheim's theorem; here it is an explicit squeeze \(0<P(-x)\le1-Lx\) on \([0,1/L)\), with no complex analysis and no Pringsheim | § 7, `thm:Pick-Edrei` | `IsFinitePFPoly`, `exists_neg_root`, `eval_neg_inv_ratioInf`, `eval_pos_and_le` |
| The four facts the squeeze runs on, each from the minors: the reciprocal coefficients are **strictly** positive, their ratios are antitone with infimum \(L\), \(h_k\ge L^k\), and the series converges on \(\lvert x\rvert L<1\) --- together with the Cauchy product \(P(-x)\cdot\sum h_kx^k=1\) and the positivity \(L>0\), which a nonconstant polynomial forces | § 7 | `recipCoeff_pos`, `antitone_ratio`, `pow_ratioInf_le`, `summable_recip`, `eval_mul_tsum_recip`, `ratioInf_pos` |
| **Reversal preserves total positivity**: the reversed, top-normalized coefficient sequence is again a Pólya-frequency sequence.  Its Toeplitz window is, up to the scalar and a transpose, a *shifted* window of the original, so its minors are minors of the original --- the complementation identity \(s_{(k^{N-1})}(\alpha)=(\prod\alpha)^kh_k(1/\alpha)\) with no determinant identity to prove | § 7, `thm:Pick-Edrei` | `revSeq`, `IsPF.reverse`, `revPoly`, `isFinitePFPoly_revPoly` |
| **A second real negative root**, at the other end of the modulus scale: `P` vanishes at \(-L'\) with \(L'\) the reversed symbol's ratio infimum, as well as at \(-1/L\) | § 7 | `eval_neg_ratioInf_rev` |
| **The finite Aissen--Schoenberg--Whitney necessity at degree two, discharged**, and the statement itself named so its consumers are written against one proposition rather than a scattered hypothesis.  A real root exists, and that alone forces the discriminant: \(b^2-4c=(2cx_0-b)^2\) | § 7, `thm:Pick-Edrei` | `FiniteASW`, `finiteASW_of_natDegree_le_two`, `isNegRayLimit_of_finiteASW`, `isNegRayLimit_of_natDegree_le_two` |
| **Schoenberg's variation-diminishing property**: a totally nonnegative matrix does not increase the number of sign changes of a vector with no zero entry.  No density theorem and no rank theory --- the degenerate case is consumed by reading `\det(C^{T}C)` through Cauchy--Binet as a sum of squares of maximal minors | § 7, `thm:Pick-Edrei` | `Shields.RectMinorsNonneg`, `Shields.minors_eq_zero_of_alternating`, `Shields.altIndices_lt_of_rectMinorsNonneg`, `Shields.altIndices_mulVec_le`, `Shields.signChanges_mulVec_le` |
| **The finite Aissen--Schoenberg--Whitney necessity, in full**: every finite Pólya-frequency symbol has all its complex zeros on the closed negative ray.  The band matrix annihilates a phase-shifted geometric sine sequence built from a putative zero, a triangular block supplies a preimage of an alternating target, and variation diminution forces \(N-m\le N\psi/\pi+1\) for every \(N\) | § 7, `thm:Pick-Edrei` | `finiteASW`, `sector_bound`, `sum_ne_zero_of_arg_lt_pi`, `bandMat_mulVec_eq_zero`, `det_bandBlock`, `exists_bandMat_preimage`, `exists_phase`, `jumpCount_sineSeq_le` |
| Hence the ray conclusion with no hypothesis left over: a locally uniform limit of finite Pólya-frequency symbols is a member of the negative-ray class | § 7, `thm:Pick-Edrei` | `rootsInNegRay_of_isFinitePFPoly`, `isNegRayLimit_of_isFinitePFPoly`, `mem_negRay_of_isFinitePFPoly` |
| **The classification has teeth in the negative direction**: `1 + z^3` is normalized and nonconstant with the nonreal zero \(e^{i\pi/3}\), so its coefficient sequence is refuted as a Pólya-frequency sequence.  Total positivity is a real restriction on a normalized symbol, and the theorem is not satisfied by default | § 7, `thm:Pick-Edrei` | `not_isFinitePFPoly_one_add_X_pow_three` |
| **Edrei's Theorem A, elementary stage**: if `g` is entire with `g 0 = 0`, both `exp(g z)` and `exp(-g(-z))` have nonnegative coefficients, and the *odd part* of `g` is linear, then `g z = γz` with `γ ≥ 0`.  Nonnegative coefficients put each maximum modulus on the positive axis and make each value there at least `1`; their product on the axis is `exp(2σ(r))`, so `Re g(z) ≤ 2γ‖z‖`, and a linear majorant on the real part forces linearity.  The sign falls out of the same majorant at `z = -1` | § 7, `thm:Pick-Edrei` | `IsCoeffOf`, `IsCoeffOf.one_le_re`, `IsCoeffOf.norm_le_re`, `eq_linear_of_odd_eq`, `theoremA_of_oddPartLinear` |
| **The reciprocal sequence expands `1/f(-z)` on the whole plane**, so total positivity of `d` alone supplies the second coefficient sequence and Theorem A carries no hypothesis about it.  The formal side gives the expansion near the origin --- the geometric bound `e_n ≤ e_1^n` and one Cauchy product against `convCoeff_neg_invCoeff` --- and zero-freeness of `f` carries it outward: a power series representing an entire function near the origin represents it everywhere | § 7, `thm:Pick-Edrei` | `recipSeq`, `isCoeffOf_recipSeq`, `Shields.hasSum_of_entire_of_hasSum_ball`, `exists_eq_linear_of_oddPartLinear`, `TheoremA` |
| **The Schoenberg--Edrei sum is a *value*, not a hypothesis**: `γ + Σαᵢ + Σβⱼ = d₁`, the symbol's own linear coefficient.  It is read off the Edrei product's logarithmic derivative at the origin, and the reflected reciprocal carries the same sum because `1/D(-z)` is the Edrei symbol with `α` and `β` exchanged.  Stated against the representation, it delivers exactly `PickInfinite`'s summability hypothesis --- and, unlike any summability assumption, it delivers the **value** | § 4, `thm:Pick-Edrei` | `edreiForm`, `logDeriv_edreiForm_zero`, `sum_eq_coeff_one_of_edreiForm`, `summable_and_sum_eq_coeff_one_of_edreiForm`, `summable_inv_norm_of_edreiForm`, `tsum_le_coeff_one_of_edreiForm` |
| **The zero side of the Schoenberg--Edrei summability, discharged from a hypothesis this repo produces**: `Σ mᵢ‖xᵢ‖⁻¹ ≤ d₁` for a locally uniform limit of polynomials with roots on the closed negative ray, **counted with multiplicity** --- which is the form `PickInfinite` consumes, not a distinct-zero surrogate.  Vieta on each approximant through the ratio `p'(0)/p(0)`, so the approximants need no normalization; disjoint discs give disjoint root sub-multisets; `R → 0`.  No representation, no `IsPF` | § 4, `thm:Pick-Edrei` | `sum_inv_norm_le_coeff_ratio_of_rootsInNegRay`, `sum_nsmul_inv_norm_le_deriv_of_isNegRayLimit`, `summable_nsmul_inv_norm_of_isNegRayLimit`, `summable_div_abs_of_isNegRayLimit`, `summable_nsmul_inv_norm_le_coeff_one_of_isNegRayLimit` |
| **The order of a zero is produced, not assumed**: `HasZeroOfOrder f x m` is the global factorization `f = (z-x)^m·G` with `G` entire and `G x ≠ 0`, and every point of the plane has one for an entire `f` that is nonzero somewhere --- `0` off the zero set.  The counting form of Hurwitz already in the tree is what identifies the disc count of the approximants with the order of the limit's zero | § 4, `thm:Pick-Edrei` | `HasZeroOfOrder`, `exists_hasZeroOfOrder`, `exists_factoredOn_polynomial`, `card_filter_roots_eq_of_factoredOn`, `sum_filter_ball_le` |
| **`deriv f 0` is real for a negative-ray limit**, so the bound carries no `.re` caveat: each approximant's `pₙ'(0)/pₙ(0)` is the cast of the real `Σ‖r‖⁻¹`, and those ratios converge to `deriv f 0`.  With that, the zero-side summability is delivered in `PickInfinite`'s own coordinate --- **`split_edreiRInf`'s `hxs`, verbatim** | § 4, `thm:Pick-Edrei` | `im_deriv_zero_of_isNegRayLimit`, `deriv_zero_eq_ofReal_of_isNegRayLimit`, `summable_nsmul_inv_norm_le_of_deriv_eq_ofReal`, `summable_div_abs_pickCoord_of_isNegRayLimit`, `summable_div_pickCoord_of_isNegRayLimit` (in `SchoenbergSumPole`) |
| **The pole side of `PickInfinite`'s summability, from the Padé table**: with the pole data taken as `yⱼ = 1/βⱼ`, `Σ nⱼ/|yⱼ|` is *equal* to `Σβᵢ`, not merely bounded by it, so the same `a₁/a₀` bounds both halves.  It is a reindexing --- a `βⱼ = 0` sits outside the range and is dropped rather than inverted, a repeated value is one fiber of size `nⱼ` --- and the finiteness of each fiber is the only analytic input.  With `hx` closed from `f 0 ≠ 0`, `split_edreiRInf` is discharged on `hx`, `hxs` and `hys`: zeros from `IsNegRayLimit`, poles from property (P) | § 4, `thm:Pick-Edrei` | `finite_setOf_le_of_summable`, `summable_nsmul_inv_of_fiberIndexing`, `summable_div_abs_pole_of_hasPropertyP`, `summable_div_abs_pole_of_padeBetaLimit_pos`, `pos_pickCoord_of_isNegRayLimit` (all in `SchoenbergSumPole`) |
| **The Newton ratio without the antidiagonal ordering.**  `(n+1)a_{n+1} ≤ s·a_n` is multiplicative under convolution with the constants adding, so `NewtonRatio` is closed under convolution and holds unconditionally for a finite Pólya-frequency symbol through the finite Edrei form --- the `n = 1` case of which is the Laguerre inequality at the origin.  It also passes to a coefficientwise limit, so the infinite case is exactly as strong as whatever supplies finite Pólya-frequency approximants.  Alongside, what the antidiagonal ordering *is*: its `n = 1` instance is `2a₀a₂ ≤ a₁²`, it reduces to the adjacent step `β_{m+1,n} ≤ β_{m,n+1}`, that step cleared of denominators is a hexagon inequality on the six minors around `A_{m+1}^{(n+1)}`, and the whole table transposes under the reflected reciprocal | § 7, `sec:exterior-asymptotics` | `padeBeta_zero_one_sub_one_zero`, `padeBeta_one_zero_le_zero_one_iff`, `antidiagonal_antitone_of_step`, `newtonRatio_of_step`, `padeBeta_step_iff_hexagon`, `padeBeta_invCoeff`, `RatioBound.convCoeff`, `newtonRatio_convCoeff`, `newtonRatio_coeff_of_isFinitePFPoly`, `newtonRatio_exp_mul_of_isFinitePFPoly`, `newtonRatio_of_tendsto_isFinitePFPoly` (all in `AntidiagonalOrder`) |
| **The composite, end to end, and the mismatch it exposes**: from `IsPF a`, `0 < a₀` and no tail recurrence --- with **no property-(P) hypothesis in the statement** --- the pole family is constructed and `split_edreiRInf` is *applied*, not merely fed, returning its conclusion.  The shapes agree with no coercion or indexing mismatch.  What does not agree is the currency: the zero side is bounded by the entire factor's `d₁` and the pole side by `a₁/a₀`, **two constants, and nothing adds them**, because `IsCoeffOf` forces its function entire while a nonzero Padé multiplier is the symbol having a pole.  Tying them is the representation, and the composite must not be read as approaching the Schoenberg--Edrei identity | § 4, `thm:Pick-Edrei` | `exists_pole_family_of_isPF`, `exists_pole_family_or_degenerate_of_isPF`, `pos_and_summable_div_abs_pickCoord_of_isNegRayLimit`, `tsum_div_abs_pickCoord_le_coeff_one`, `hasSum_split_edreiRInf_of_isPF_of_isNegRayLimit` |
| **Edrei's Padé table, the pole half, complete and sorry-free**: from `IsPF` together with property (P), the multipliers `βⱼ` exist as limits of ratios of Toeplitz determinants, are nonnegative, satisfy `S^{(∞,n)}(z) = ∏_{j<n}(1 + βⱼz)`, and are summable with `Σβⱼ ≤ a₁/a₀`.  These are assertions (ii)–(v) of `Edrei1953ProofConjecture` §2 | § 7, `thm:Pick-Edrei` | `toeplitzA`, `HasPropertyP`, `HasPropertyP.padeSCoeff_recurrence`, `tendsto_padeBeta`, `padeSLimit_recurrence`, `padeSLimitPoly_eq_prod`, `sum_padeBetaLimit_le`, `summable_padeBetaLimit` |
| **Dividing the poles out leaves a nonnegative coefficient sequence** --- assertions (vi) and (vii).  The coefficient of `z^k` in `f(z)Q̂^{(m,n)}(z)` is a Toeplitz minor bordered by row `k`, and for `k ≤ m` the rows are increasing, so total positivity alone gives the sign; letting `m → ∞`, then `n → ∞` by monotone convergence under `∏(1+βⱼ) ≤ exp(a₁/a₀)`, gives `0 ≤ [z^k] f(z)∏ⱼ(1 - βⱼz)` for every `k`.  The hypothesis `k ≤ m` is load-bearing: the bordered value vanishes for `m < k ≤ m+n` and has sign `(-1)ⁿ` at `k = m+n+1` | § 7, `thm:Pick-Edrei` | `padeConv_eq_det`, `IsPF.padeConv_nonneg`, `IsPF.padeConvS_nonneg`, `padeSLimitInf`, `IsPF.padeConvInf_nonneg` |
| **Property (P) is the strict half of the paper's own hook criterion**, quantified over the whole quadrant: `A_m^{(n)}` is the rectangular window `Δ_{n,m}` transposed.  So the rational stratum provably fails (P), and `IsPF` alone does not give it --- a single pole already has `A_1^{(2)} = 0` | § 7, `thm:hook` | `toeplitzA_eq_det_hookMatrix`, `not_hasPropertyP_of_rational`, `hasPropertyP_iff_not_rational` |
| **The dichotomy, proved unconditionally as vanishing propagation**: for `IsPF a` with `0 < a 0`, either property (P) holds or the tail of `a` satisfies a linear recurrence.  Condense the bordered block: at a zero `A_{m+1}^{(p+1)} = 0` the Desnanot--Jacobi identity collapses to `padeBorder · A_{m+1}^{(p)} = -padeSW_{m+2} · A_m^{(p+1)}`, whose left side is `≥ 0` and right side `≤ 0`, so both vanish; expanding along the closing row gives a recurrence of order `p` with leading cofactor `A_{m+1}^{(p)} > 0`.  **Nonnegativity is consumed exactly twice** --- strip it and the identity is one equation in two unknowns and concludes nothing.  `0 < a 0` is load-bearing, not a normalization: `ze^z` is a Pólya-frequency sequence that fails (P) at `A_0^{(1)}` and has no tail recurrence | § 7, `thm:hook` | `padeBorder_dodgson`, `IsPF.padeSW_nonneg`, `IsPF.padeBorder_nonneg`, `IsPF.padeSW_eq_zero`, `IsPF.exists_tail_recurrence`, `IsPF.exists_minimal_vanishing`, `IsPF.hasPropertyP_or_exists_recurrence`, `IsPF.hasPropertyP_of_no_recurrence` |
| **Edrei's Observation I**: `A_m^{(n)} = a₀^{m+n} · Ã_n^{(m)}` for the reciprocal symbol `1/f(-z)`, with **indices transposed** --- his `a₀^{-n}A_m^{(n)} = b₀^{-m}B_n^{(m)}` rearranged.  Proved at strictly weaker hypotheses than he states it under: `a₀ ≠ 0`, no total positivity.  The `(-1)^{mn}` is never computed --- the checkerboard sign and Jacobi's sign are literally the same exponent on opposite sides, and cancel.  Hence property (P) transfers to the reciprocal, and its multipliers carry the same bound `a₁/a₀` | § 7, `thm:Pick-Edrei` | `toeplitzA_invCoeff`, `HasPropertyP.recip`, `HasPropertyP.tsum_padeBetaLimit_recip_le`, `toeplitzA_eq_minor_of_le`, `det_toeplitzLower_pow` |
| **The first bridge from a Padé multiplier to an analytic fact about the symbol**: `β₀` is the *infimum* of the coefficient ratios, and the radius of convergence is its `ℝ≥0∞`-reciprocal --- so `β₀ = 0 ↔ the symbol is entire` and `0 < β₀ → radius = 1/β₀`, both halves of the pole/no-pole dichotomy off one statement.  Property (P) alone carries it: `toeplitzA_log_concave_strict` at `n = 1` gives **strictly** antitone ratios and positivity of the terms as a consequence, not a hypothesis, which is stronger than routing through `IsPF.log_concave`.  The divergence half is proved twice, once by the `ℝ≥0∞` ratio test and once elementarily from `a₀β₀^m ≤ a_m` | § 7, `thm:Pick-Edrei` | `padeBeta_zero`, `HasPropertyP.strictAnti_ratio`, `HasPropertyP.padeBetaLimit_zero_eq_ciInf`, `HasPropertyP.mul_pow_le_coeff`, `HasPropertyP.ofScalars_radius`, `HasPropertyP.radius_eq_top_iff`, `HasPropertyP.not_summable_of_one_lt` |
| **Pringsheim's theorem, assembled from Mathlib**, which carries none: a power series with nonnegative coefficients that is differentiable on a closed disc reaching past its radius converges beyond it.  A `ℕ × ℕ` double-sum rearrangement in real and complex form; every ingredient was present at the pin | § 7, `thm:Pick-Edrei` | `shiftCoeff`, `hasSum_shiftCoeff_mul_pow`, `summable_of_summable_shiftCoeff`, `exists_summable_of_differentiableOn` |
| **The tree now locates a zero of the symbol**, rather than only bounding zeros away from the origin: for an entire property-(P) symbol with `0 < β'₀`, `f(-(β'₀)⁻¹) = 0`, and it is a zero of **least modulus**.  The reflected reciprocal's leading multiplier is the reciprocal of the nearest zero | § 7, `thm:Pick-Edrei` | `HasPropertyP.hasSum_reflInvCoeff`, `HasPropertyP.eq_zero_neg_inv_reflMultiplier`, `HasPropertyP.exists_neg_real_zero`, `HasPropertyP.norm_le_of_zero_of_eq_zero_neg_inv` |
| **The truncated-exponent approximants, and the equivalence they expose**: every `e^{γ̂ₙz}·∏_{j<n}(1 + β'ⱼz)` has its zeros on the ray, and `tendsto_padeApprox` converges to `e^{γz}·∏(1 + αⱼz)` pointwise **unconditionally** given property (P).  So locally uniform convergence gives `IsNegRayLimit` --- and, by `tendsto_nhds_unique` in four lines, gives the representation identity too.  The diagonal route's hypothesis is therefore **at least as strong as** the representation hypothesis, so it reduces nothing.  Only that direction is proved --- the converse needs a bounded-product locally uniform estimate, so the two are not established as formally equivalent | § 7, `thm:Pick-Edrei` | `padeGammaHat`, `padeGammaHat_nonneg`, `tendsto_padeGammaHat`, `padeApprox`, `isNegRayLimit_padeApprox`, `tendsto_padeApprox`, `isNegRayLimit_of_padeApproxTendsto`, `padeMultiplierRepr_of_padeApproxTendsto` |
| **The analytic half of Edrei's Theorem A, discharged --- and the second main theorem is not needed for it.**  For a function that omits a value the order bound follows from the *first* main theorem plus a counting estimate, so the log-derivative lemma and the second main theorem never enter.  `Shields.oddPart_eq_of_summable` delivers `OddPartLinear`'s conclusion verbatim, real `γ` included, leaving two obligations that are **not** analytic: `exp(g x)` real for real `x`, which is `HasSum` bookkeeping over a real coefficient sequence, and one summability statement over the `(-1)`-points, which is the Pólya-frequency input | § 7, `thm:Pick-Edrei` | `Shields.order_le_expConvergence`, `Shields.im_eq_zero_of_exp_im_eq_zero`, `Shields.deriv_im_eq_zero`, `Shields.oddPart_eq_of_expConvergence_le_two`, `Shields.oddPart_eq_of_summable` |
| **Edrei's Theorem A now reduces to a growth bound on the positive real axis**, with no localization of the zeros anywhere in the chain.  `EvenPartGrowth` asks only that `log‖e^{g(r)} + e^{g(-r)}‖ = O(r^σ)` for some `σ < 3`; the even part has nonnegative coefficients, so its maximum modulus on a circle is its value on the axis, and Jensen does the rest.  The ceiling is sharp at `3` and the applied case sits at `1` | § 7, `thm:Pick-Edrei` | `EvenPartGrowth`, `oddPartLinear_of_evenPartGrowth`, `theoremA_of_evenPartGrowth` |
| **The finite case, unconditional end to end**: a finite Pólya-frequency symbol factors over `ℝ` as `∏(1 + αᵢz)` with every `αᵢ > 0`, and `Σαᵢ = P.coeff 1` exactly.  The bridge is `splits_of_im_eq_zero` --- a real polynomial all of whose *complex* zeros are real splits over `ℝ` --- which is what carries `finiteASW`'s statement about the complex map into a real factorization.  Two corollaries: a zero-free disc of radius `1/d₁`, and `1 + d₁ ≤ D(1)` | § 7, `thm:Pick-Edrei` | `splits_of_im_eq_zero`, `eq_prod_one_add_roots`, `exists_prod_one_add_of_isFinitePFPoly`, `sum_eq_coeff_one_of_isFinitePFPoly`, `inv_abs_isRoot_le_coeff_one`, `one_add_coeff_one_le_eval_one` |
| **`d₁` is extractable from the function**, which is the only way the infinite case can reach it: a coefficient sequence summing on the whole plane is a power series of radius at least `1`, so `deriv f 0 = d₁` and `logDeriv f 0 = d₁` when `d₀ = 1`.  And `recipSeq d 1 = d 1` from the convolution identity alone --- no positivity anywhere in it | § 4, `thm:Pick-Edrei` | `IsCoeffOf.hasFPowerSeriesAt`, `IsCoeffOf.deriv_zero`, `IsCoeffOf.logDeriv_zero`, `invCoeff_one`, `recipSeq_one` |
| **A linear majorant on the real part of an entire function makes it linear**, which Mathlib does not carry: Borel--Carathéodory is local, and globalizing it takes one choice of radius, `R = 2‖z‖ + 1`, which keeps the denominator `R - ‖z‖` at least `1` at every point at once.  Then the difference quotient at the origin is bounded and Liouville makes it constant | § 7, `thm:Pick-Edrei` | `Shields.norm_le_of_re_le_linear`, `Shields.eq_deriv_mul_of_re_le` |
| **The even-index subsequence of a Pólya-frequency sequence is one**, because its Toeplitz matrix *is* the submatrix of the original on even rows and even columns.  This is the first move of both Edrei's and Karlin's proofs, and where the `(-1)`-points of `exp(g(z) - g(-z))` are read from | § 7, `thm:Pick-Edrei` | `IsPF.evenSub` |
| **`exp(γz)` really does generate a Pólya-frequency sequence** for `γ ≥ 0`, so Theorem A's conclusion class is inhabited at every `γ`.  Total positivity is a closed condition on the coefficients --- a minor is a polynomial in finitely many entries --- and the binomial approximants `(1 + γz/M)^M` have all their roots at `-M/γ` | § 7, `thm:Pick-Edrei` | `isPF_of_tendsto`, `rootProdCoeff_replicate`, `tendsto_choose_div_pow`, `isPF_expCoeff` |
| **Teeth for Theorem A**: the degree-`1`, `2`, `3` coefficients of `exp(z + z³)` are `1`, `1/2`, `7/6`, and `(1/2)² - 1·(7/6) = -11/12`, so one `2×2` minor refutes a cubic exponent.  `scripts/check_theorem_a.py` records that the detection depth grows without bound as the cubic coefficient falls, so no finite minor certificate replaces the deep stage | § 7, `thm:Pick-Edrei` | `not_isPF_of_cubic_head` |
| **The Laguerre inequality at the origin, for a finite Pólya-frequency symbol, unconditionally**: `2a₀a₂ ≤ a₁²`, with the slack identified *exactly* as the power sum `Σαⱼ²` of its Edrei parameters.  The identity behind it holds over any commutative ring with no positivity and no reality --- on `∏(1 + rᵢX)`, `P₁² - 2P₀P₂ = Σrᵢ²`, by one induction in which adjoining `1 + rX` shifts the linear coefficient by `r` and the quadratic by `r` times the linear, and the two shifts cancel.  It applies because the parameters of a finite symbol are already available: `exists_prod_one_add_of_isFinitePFPoly` rests on the sector argument and on **no** representation theorem.  This does not reach an infinite symbol by truncation --- a truncation of a Pólya-frequency sequence need not be one | § 7, `thm:Pick-Edrei` | `laguerre_eq_sum_sq_prod_one_add`, `laguerre_nonneg_of_isFinitePFPoly`, `laguerre_slack_of_isFinitePFPoly` (in `FiniteLaguerre`) |
| **`2a₀a₂ ≤ a₁²` is false as a consequence of total positivity and normalization alone, and the obstruction is not about minor size.**  The reciprocal involution **negates** the Laguerre expression while **preserving** `IsPF` and `d₀ = 1`, so a universal inequality over that class would force `a₁² = 2a₀a₂` for every member of it --- refuted at the geometric sequence `dₙ = 1`, where `2a₀a₂ = 2` and `a₁² = 1`.  No property invariant under the involution can decide a quantity it negates, at any minor depth.  **Scoped by parity**: the involution acts as `N_k ↦ (-1)^{k-1}N_k`, so this closes the *even* Newton rungs and leaves the *odd* ones open --- `N₃ = Σα³ + Σβ³ ≥ 0` holds across the whole Edrei class, poles included | § 7, `thm:Pick-Edrei` | `laguerre_recipSeq`, `laguerre_eq_of_forall_isPF`, `not_forall_laguerre_of_isPF`, `newton3_recipSeq`, `newton_parity_geometric` (in `LaguerreOrigin`) |
| **Entirety is a *proved necessary* condition on the Padé limit, not a hypothesis added by judgment**: the limit is entire from property (P) alone, hence anything the approximants converge to pointwise is entire, hence a symbol with a pole is not such a limit.  This is the machine-checked form of the refutation of `IsPF ⟹ IsNegRayLimit`, which fails because a pure-pole symbol is totally positive to every order | § 7, `thm:Pick-Edrei` | `padeApproxLimit`, `tendsto_padeApproxLimit`, `differentiable_padeApproxLimit`, `eq_padeApproxLimit_of_tendsto_padeApprox`, `differentiable_of_tendsto_padeApprox`, `not_tendsto_padeApprox_of_not_differentiable` (in `EdreiFormEntire`) |
| **The Newton ratio implies Theorem A**, closing the chain `NewtonRatio → EvenPartGrowth → OddPartLinear → TheoremA`.  `(n+1)d₀d_{n+1} ≤ d₁dₙ` with `d₀ = 1` forces `dₙ ≤ d₁ⁿ/n!` by induction, hence growth `≤ exp(d₁r)` on the positive axis --- order one, where `EvenPartGrowth` needs only order below three.  Both directions of the log estimate are needed and both are cheap: the even part is at most twice the series, because nonnegative coefficients put the maximum modulus on the axis, and at least `2d₀ = 2`, because every term it keeps is nonnegative, so the logarithm is trapped between `log 2` and `log 2 + d₁r` and never approaches `-∞` --- which is what an `IsBigO` claim about a logarithm has to rule out.  The factorial bound is proved here rather than reused: `factorial_mul_le_of_newtonRatio` needs strict positivity of every coefficient, and `exp(0·z)`, whose sequence is `(1,0,0,…)`, does not have it | § 7, `thm:Pick-Edrei` | `le_pow_div_factorial_of_newtonRatio`, `tsum_le_exp_of_newtonRatio`, `two_le_evenPart_re`, `norm_evenPart_le_two_mul`, `isBigO_log_evenPart_of_newtonRatio`, `evenPartGrowth_of_newtonRatio`, `theoremA_of_newtonRatio` (in `GrowthFromNewton`) |
| **Newton's identities for a multiset, and Vieta in normalized form** --- three gaps in Mathlib at the pin, none in flight.  `Shields.psum` is the multiset power sum, which upstream lacks entirely though it carries `Multiset.esymm`.  `Shields.coeff_prod_one_add_C_mul_X` gives `(∏(1 + aX)).coeff k = s.esymm k` for **every** `k` with no hypothesis relating `k` to the number of factors; Mathlib states only the reversed `(∏(X + C a)).coeff k = esymm (card s - k)`, which does refer to that number and so does not survive the passage to an infinite product --- exactly what a normalized symbol needs.  `Shields.psum_eq_mul_esymm_sub_sum` transports Newton's identities from the `MvPolynomial` form by evaluating at an enumeration of the underlying list | § 7, `thm:Pick-Edrei` | `Shields.psum`, `Shields.coeff_prod_one_add_C_mul_X`, `Shields.psum_eq_mul_esymm_sub_sum`, `Shields.psum_eq_mul_coeff_sub_sum` (in `_lean_shared/Shields/RingTheory/Symmetric/NewtonMultiset.lean`) |

## Module map

```
EdreiClass.lean               root re-export
EdreiClass/Base/              the algebraic backbone (19 modules).  Eight carry the
                              mathematics, copied from the sibling paper
                              exterior-sinc-hierarchies, each behind a [COPIED] banner
                              naming its source module; the other eleven are re-export
                              shims onto _lean_shared/Shields, where the content now lives
EdreiClass/Symbol.lean        the Schoenberg-Edrei symbol, eq:Hp, and the dual involution
EdreiClass/Staircase.lean     staircase determinants; exactness of the division by p^k
EdreiClass/Pencil.lean        the pencil coefficients are p-divisible in positive degree
EdreiClass/StaircaseLink.lean eq:candD and eq:dualJT-main as one object; the degree bound
EdreiClass/ZeroInflation.lean the zero-inflation mixture and the staircase scaling law
EdreiClass/Schur.lean         Schur polynomials from tableaux; the hook criterion at a = 0
EdreiClass/SuperSchur.lean    skew and two-alphabet Schur; the supersymmetric skew-hook criterion
EdreiClass/JacobiTrudi.lean   Toeplitz minors as skew Jacobi-Trudi determinants
EdreiClass/LGV.lean           Lindstrom-Gessel-Viennot paths and the splice involution
EdreiClass/Hook.lean          the hook criterion, joint minors, hierarchy retention
EdreiClass/MobiusInvolution.lean  the T-involution, X-duality, and Mobius rigidity
EdreiClass/Duality.lean       reversal invariance behind exact exterior duality
EdreiClass/SchoenbergGrowth.lean  the negative ray under a locally uniform limit; the Edrei
                              entire factor's exponential type and its zero count
EdreiClass/ChargeDensity.lean the interface charge density: the normal-derivative jump and the
                              mean-value defect rate at a general Morse interface
EdreiClass/PFSymbol.lean      total positivity itself: regularity, and the reciprocal lemma
EdreiClass/PFRoot.lean        the dominant root: a totally positive polynomial symbol has a real
                              negative root, by a squeeze rather than by Pringsheim; the
                              reversed symbol, and the classification at degree two
EdreiClass/TheoremA.lean      Edrei's Theorem A: the elementary stage, proved; the odd-part
                              reduction, named; exp(gamma z) as a Polya-frequency sequence
EdreiClass/PadeTable.lean     Edrei's Pade table: the pole multipliers, their summability,
                              and the nonnegativity of the symbol with the poles divided out
EdreiClass/SchoenbergSumBound.lean  the Schoenberg-Edrei sum as the symbol's linear
                              coefficient; the finite factorization, unconditional
EdreiClass/ReciprocalHead.lean  the Laguerre head in the reciprocal coordinate: the head
                              dictionary, the holomorphic logarithm of 1/f(-z), the head as
                              G''(0), and the witness showing zero-freeness is not enough
EdreiClass/EdreiRepresentation.lean  Pringsheim, and the nearest zero of an entire
                              totally positive symbol, located on the negative ray
EdreiClass/SchoenbergSumPole.lean  the Pick coordinate and the pole side, from the Pade
                              table
EdreiClass/AntidiagonalOrder.lean  the Newton ratio from the multiplicativity of the
                              coefficient ratio bound, and what the antidiagonal ordering is
EdreiClass/FiniteLaguerre.lean  the Laguerre inequality at the origin for a finite
                              Polya-frequency symbol, with the slack identified as the power
                              sum of its Edrei parameters
EdreiClass/LaguerreOrigin.lean  the Newton ladder under a negative-ray limit: rungs 1 to 3,
                              and the reciprocal involution, whose parity closes the even
                              rungs to total positivity alone and leaves the odd ones open
EdreiClass/GrowthFromNewton.lean  the Newton ratio forces factorial decay, hence order-one
                              growth, hence the even-part growth bound and Theorem A
EdreiClass/EdreiFormEntire.lean  the Pade approximants' limit is entire, so entirety is a
                              proved necessary condition on any symbol they converge to
EdreiClass/SineSigns.lean     the geometric sine sequence: the sign of an entry is the parity of
                              the integer part of its argument over pi, and a phase at which no
                              entry vanishes
EdreiClass/SchoenbergSector.lean  the band matrix of a finite Polya-frequency symbol, and the
                              finite Aissen-Schoenberg-Whitney necessity it proves
EdreiClass/EdreiDuality.lean  eq:B-duality, eq:D-duality, eq:P-duality, zero reflection
EdreiClass/Parity.lean        eq:pencil-matrix, eq:Toda-new, degree parity
EdreiClass/SturmArray.lean    the strict Sturm array and the first staircase
EdreiClass/Transfer.lean      the oscillatory exterior transfer block and the fugacity variable
EdreiClass/AndreiefRep.lean   the Andreief representation, the root-subset expansion, and the symbol on an exterior
EdreiClass/Approximants.lean  App. A: uniform convergence of the truncated symbols
EdreiClass/RootConvergence.lean  App. A: packet counting, power sums, coefficient convergence
EdreiClass/LocalFactor.lean   App. A: local Weierstrass factorization and the residue step
EdreiClass/Deformation.lean   App. A: lem:app-andreief, contour deformation, rank-one extraction
EdreiClass/Confluence.lean    App. A: the confluence block and the point at infinity
EdreiClass/LogKernel.lean     App. A: the log kernel and potential convergence
EdreiClass/Switching.lean     the switching locus and its confinement by rank parity
EdreiClass/Rigidity.lean      the exterior phase law and the rank filter; re-exports the
                              shared Pick rigidity, `Shields.PickRigidity`
EdreiClass/PickEdrei.lean     thm:Pick-Edrei: the converse, the residue signs, the factorization
EdreiClass/PickRepresentation.lean  thm:Pick-Edrei forward: the canonical representation, proved
EdreiClass/SchoenbergSum.lean the summability from bounded partial products
EdreiClass/PickInfinite.lean  eq:PickR at an infinite family: convergence, R(0) = 0, the Pick
                              property, and the factorization it is the R of
EdreiClass/LogDerivLimit.lean the logarithmic derivative of a locally uniform limit, and of an
                              infinite product as a sum
EdreiClass/RootCount.lean     exact degrees and root counts; re-exports the shared
                              circular rigidity
EdreiClass/Band.lean          the structural half of the bi-infinite band theorems
EdreiClass/TwoCluster.lean    the two-cluster expansion, edge normal form, sinc limit
EdreiClass/PowerSums.lean     Newton's identities and the atomic rational limit
EdreiClass/Potential.lean     the exterior potential and the duality of the limiting measures
EdreiClass/WeakLimit.lean     moments and weak convergence; eq:weak-exterior from power sums
EdreiClass/SincEdge.lean      the sinc edge, the clock quantile, the fugacity transport
EdreiClass/ZeroCounting.lean  Hurwitz-type uniqueness, and index matching for eq:root-upper
EdreiClass/Packing.lean       the packing minimum and the fixed-sign Laplace expansion
EdreiClass/LaplaceSet.lean    Laplace expansion along a set of rows; eq:app-Laplace
EdreiClass/RationalOrders.lean  even-rank positivity and the residual degree on rational strata
EdreiClass/RationalSturm.lean   reduced Sturm arrays on a rational stratum
EdreiClass/Terminal.lean      the terminal-rank Casoratian factorization and the atoms
EdreiClass/TerminalCutoff.lean  the rational cut-off and terminality of R = max(a,b)
EdreiClass/TerminalAnchor.lean  eq:terminal-resultant proved, and K > 0
EdreiClass/QModel.lean        the geometric q-Edrei model and its band nesting
EdreiClass/Closures.lean      the q-band maximum, and the k-fold contour expansion
EdreiClass/MainTheorems.lean  the three headline theorems of section 2
EdreiClass/CrossRank.lean     the finite cross-rank counterexample
EdreiClass/RoucheCount.lean   Rouche with no count hypothesis, and the refutation
EdreiClass/RationalSigns.lean the residual signs on a<b, and the degree clause
EdreiClass/RadialRank.lean    the radial rank arithmetic of lem:radial-rank
EdreiClass/EvenRank.lean      prop:app-even-positive, and IsRationalStaircase with no fields
EdreiClass/ResidueEval.lean   the per-assignment residue evaluation at general k
EdreiClass/ArgPrinciple.lean  the argument principle, factored and general
EdreiClass/DeformAndreief.lean DeformStep discharged, and the outer tail
EdreiClass/NoEscape.lean      order-one Hadamard, and lem:no-escape at gamma > 0
EdreiClass/CriticalLevel.lean the critical level; lem:radial-rank unconditional
EdreiClass/PotentialTheory.lean prop:app-L1, the Poisson kernel and Stieltjes inversion
EdreiClass/NoEscapeCoeff.lean the gamma = 0 coefficient bridge
EdreiClass/CanonicalProduct.lean canonical products over a summable-reciprocal family:
                              entire, zero set exactly the family, zero set discrete
EdreiClass/EdgeLattice.lean   the edge lattice with its uniformity discharged, not assumed
EdreiClass/InfiniteCoeff.lean Taylor coefficients of A+ over an infinite family, and
                              lem:no-escape at gamma = 0 on the infinite-parameter symbol
EdreiClass/PickRigidity.lean  the atomic Pick representation reduced onto the Hadamard
                              quotient, and the reduction shown tight
EdreiClass/PacketNegligible.lean the two-cluster remainders discharged from the packet bound
EdreiClass/UniformDeriv.lean  uniform derivative convergence, derived rather than assumed
EdreiClass/PacketExtraction.lean the head half of prop:app-local-extraction: two dominant
                              packets plus a remainder at the packet rate
EdreiClass/PacketUniform.lean the same split with the remainder negligible uniformly on a
                              compact set of the microscopic parameter
EdreiClass/PacketInstance.lean the same split at the actual residue terms of eq:root-subset
EdreiClass/PacketBridge.lean  the root-subset representation read off the branch: hdom, hprof,
                              and eq:sinc-upper for D_{n,k} end to end
EdreiClass/PhaseDensity.lean  the phase law's density: positivity and mu' = -theta'/pi
EdreiClass/InfiniteSymbol.lean the infinite-parameter symbol e^{gamma z} A+/C+: both factors
                              entire of minimal type, zero sets exactly -1/alpha_i and 1/beta_j
                              and disjoint by sign, k smallest moduli exist, D(0) = 1
EdreiClass/EdgeResidues.lean  the cubic edge coefficient and eq:beta-shift
EdreiClass/EdgeUniformizer.lean eq:edge-uniformizer in the uniformizer, to second order
EdreiClass/EdgeAmplitude.lean the amplitude's argument, and delta'(0)
EdreiClass/EdgeUniform.lean uniform-convergence combinators for the edge ratio
EdreiClass/EdgeBranch.lean  an analytic branch of log, and the reflection algebra
EdreiClass/LowerEdge.lean     eq:root-lower by exterior duality
EdreiClass/ClusterDerivative.lean eq:app-cluster-derivative, and the root branches
EdreiClass/AmplitudeBranch.lean the amplitude analytic along the branches
EdreiClass/MinorHolomorphy.lean the staircase minor entire in the parameter
EdreiClass/MixedTerm.lean the mixed torus integral factored into one-variable integrals
EdreiClass/MixedBound.lean the per-configuration bound, and repeated roots canceling
EdreiClass/MixedRatio.lean eq:app-local-error at general rank, on the gap ratio
EdreiClass/GapDischarge.lean the separating radius and the gap ratio, discharged
EdreiClass/ModulusGap.lean    the modulus gap as a threshold on the pencil, the packet at
                              exactly k, and hgap from it
EdreiClass/BandExtension.lean the packet locally constant, hence X_k analytic across the band
EdreiClass/GapBridge.lean  the two gap routes agree at one omitted root
EdreiClass/PacketGap.lean   eq:packet-gaps, and the gap ratio on a neighborhood
EdreiClass/InterfaceCharge.lean the interface charge as a mean-value defect
EdreiClass/ModelCharge.lean   that defect in the linear model: (s/pi)|R|, linear in R
EdreiClass/BandSupport.lean eq:band-support's reverse containment, from the dichotomy
EdreiClass/StieltjesLimit.lean the power sums from the cluster estimate
EdreiClass/PoissonDensity.lean the density side conditions, witnessed
EdreiClass/ClusterRelative.lean the relative error at packet level, uniform in n
EdreiClass/LGVTableau.lean    non-crossing pairs are the tableaux of the skew shape
EdreiClass/LGVTableauM.lean   that bijection at every m, and SkewJacobiTrudi for even
EdreiClass/LGVInvolution.lean the m-path sign-reversing involution
EdreiClass/LGVOdd.lean        the odd point-disjoint geometry and the height-b splice
EdreiClass/LGVOddTableau.lean the odd tableau bijection, on the conjugate shape
EdreiClass/LGVMixed.lean     the mixed-predicate cancellation, and two rows with odd
EdreiClass/LGVOddTableauM.lean the odd tableau side at every m; SkewJacobiTrudi closes
EdreiClass/RationalFactor.lean eq:rational-factor, and the duality transport
EdreiClass/HEInvolution.lean  the complete/elementary involution; eq:rational-factor on a<b
EdreiClass/SkewJT.lean        the branching identity with the even half discharged
EdreiClass/LevelSet.lean      the level equation in both charts, and the branch family
EdreiClass/Increment.lean     the Cauchy transform and the cross-rank increment
EdreiClass/Fugacity.lean      the fugacity pushforward of the atomic measure
EdreiClass/AxiomCheck.lean    axiom-footprint regression guards
```

Organized by mathematical object, not by paper section, so a section module imports the
objects it needs rather than redefining them.

## Known limitations, axioms

There are **no `sorry`s and no project axioms** anywhere in this development.  Every paper
ingredient that is not formalized appears as a **hypothesis in the theorem's type** of the
results that consume it.  This section is the full list, read off those types.

A hypothesis carried in one module is often discharged in another: `Confluence` carries
`f''(τ) ≠ 0`, which `Rigidity` proves; `RootConvergence` carries the local Weierstrass
factorization, which `LocalFactor` proves; `Rigidity` carries `hcirc`, which `RootCount`
proves; `QModel` carries `IsGreatest`, which `Closures` proves.  Each consuming module's
docstring says "not proved *here*", which remains accurate.  What follows is what is not proved
**anywhere**.

### Genuinely open

1. **Local uniformity in `λ` of the microscopic edge limit.**  `TwoCluster` proves
   \eqref{eq:sinc-upper} at each fixed microscopic parameter, along an arbitrary edge scaling.
   `SincEdge`'s `hunif` asks for `TendstoUniformlyOn` on compact `λ`-intervals.  **Two clauses
   recorded here are now closed and the third claim was
   wrong.**  \eqref{eq:edge-uniformizer}'s cubic coefficient is
   `EdgeResidues.iteratedDeriv_three_symbolF` with `edgeCubic_eq`, reached through the Morse
   chain rule with no asymptotics; \eqref{eq:beta-shift} is `betaShift_eq_neg_deltaDeriv`.  And
   `SincEdge` is **not** upper-edge-only in any essential way — `edgeProfile`, `edge_zero_iff`
   and the lattice lemmas are stated for an abstract `𝒞 > 0` and apply verbatim at `𝒞_{k,-}`;
   `LowerEdge` transports \eqref{eq:root-lower} through `cor:zero-reflection`, whose source
   `EdreiDuality.roots_reflect` is unconditional, and proves `β_{k,-}^f = β_{k,+}^{f^∨}`.

   Both residues formerly recorded here are now proved, and `hunif` is what is left.
   `EdgeUniformizer.edgeUniformizer_cubic_coeff` puts \eqref{eq:edge-uniformizer} in the
   uniformizer rather than the Morse coordinate — `-τψ''(0)/(2ψ'(0)²)` is the `θ²` Taylor
   coefficient of `t_+/τ` — resting on `edgeTheta_deriv_two_eq_zero`, which is the second-order
   statement `TwoCluster` did not carry.  `EdgeAmplitude.neg_deltaDeriv_eq_betaShift` identifies
   `δ` and gives `δ'(0) = τg'(τ)/g(τ) - τf'''/(3f'')`.  Two premises moved in the course of that:
   `δ` is **not** the principal argument — `A(0)` is real and *negative* at the lower edge, where
   `f''(τ) < 0`, so `Complex.arg ∘ A` sits on its own cut at `θ = 0` — and it is taken as `Im ∘ L`
   for an analytic branch, which is what the paper's `log A = log(iθ) + ⋯` means; and the paper's
   reality argument is **not consumed** by \eqref{eq:beta-shift}, since `A'(0)/A(0) = i(-β)` with
   `Im(iw) = Re w` holds unconditionally.  Reality of `β` buys `Re β = β`, not the derivative
   identity, and the hypothesis is not carried.

   `hunif` itself is obstructed structurally rather than mathematically, and the obstruction is
   smaller than it was recorded as being.  **Two** inputs of `TwoCluster.tendsto_edgeRatio` need
   `L ≠ 0` — `θ_n ≠ 0`, which the representation `ratio = T_n/D_n` requires, and the lower bound on
   `|D_n|` — and both come from one hypothesis `m ≤ ‖L‖`.  The third is
   removable outright: `tendsto_nat_mul_sub_of_hasDerivAt` needs `M ≠ 0` only because it routes
   through `hasDerivAt_iff_tendsto_slope`, whose limit is taken within `𝓝[≠] 0`, and through
   `dslope` there is no puncture — `sub_smul_dslope` gives `Lg θ - Lg 0 = θ · dslope Lg 0 θ` for
   *every* `θ`, so `EdgeUniform.tendstoUniformlyOn_natMul_sub` carries no lower bound on `L`.
   Compactness still does not supply `L ≠ 0` across the origin, so it is not true that every input
   is a statement compactness makes uniform.  What is true is that uniformity there holds anyway:
   `verify_edge_hunif_scope.py` measures the sup error on `[𝒞/4, 4𝒞]` and on `[0, 4𝒞]` and they
   agree to four digits at `O(1/n)`, the error near `λ = 0` an order of magnitude below the sup.
   The route, not the statement, fails to reach the origin — and the origin is never needed:
   `hunif` is instantiated only at `a = ((j:ℝ)-δ)²𝒞` with `j ≥ 1` and `δ ≤ 1/2`, hence `a ≥ 𝒞/4`.
   `SincEdge` now states `∀ a b, 0 < a → ⋯`, the form `ZeroCounting` already carried, discharged at
   the call site.

   Three of the four ingredients of the rewrite are proved, in `EdgeUniform`:
   `tendstoUniformlyOn_of_natMul` (`sup|θ_n| → 0`), `tendstoUniformlyOn_comp` with
   `tendstoUniformlyOn_natMul_sub` (the amplitude and the `slope Lg 0` half), and the `hGlb`
   hypothesis of `tendstoUniformlyOn_div`, which is exactly where `0 < a` is consumed.  The fourth
   is a hypothesis rather than something to prove.  Mathlib's `TendstoUniformlyOn.mul` is the
   `@[to_additive]` partner of `.add` for uniform *groups* and does not apply to `ℂ` under
   multiplication, so the bounded forms are stated here; the script exhibits `f_n = 1/n`, `g_n = x`
   to show the boundedness hypotheses are load-bearing.

   The assembly `EdgeUniform.tendstoUniformlyOn_edgeRatio` is proved, and with it
   `tendstoUniformlyOn_edgeProfile`, whose conclusion **is** `hunif` verbatim — and it is now also
   *applied*.  `EdgeUniform` and `SincEdge` sit on disjoint import branches, over `TwoCluster` and
   over `Transfer`, so nothing joined them and the proved statement was not reaching the statement
   that assumes it.  `EdgeLattice` is that join:
   `eventually_exists_root_near_lattice_of_edgeProfile` states the lattice result with `hunif`
   discharged rather than assumed.  **`hreal` is now discharged too**:
   `edgeRatio_ofReal` proves it from `EdgeReflective A` and `EdgeReflective Lg`, the Schwarz
   reflection `prop:two-cluster` states as `𝔯_-(θ) = conj 𝔯_+(θ)`, so
   `eventually_exists_root_near_lattice_of_reflective` carries the conjugation symmetry as a
   structural property of the edge data rather than as an assumed identity about the ratio.
   What is left in the type is `hθ` alone, the uniform edge scaling, which
   `tendstoUniformlyOn_edgeTheta_edgeArg` produces from the `eq:edge-morse` data.  The two
   identities
   it needs were *extracted* from `tendsto_edgeRatio` rather than restated, so each has one
   statement in the tree: `TwoCluster.edgeRatio_eq_div` (the ratio is `T_n/D_n` off the origin) and
   `divSineLimit_eq_csinc`.  Two further combinators were needed and are worth naming, because the
   obvious one does not apply: `tendstoUniformlyOn_comp_const`, for composition with a map
   continuous only at the limit point — `A` is not globally continuous, so `tendstoUniformlyOn_comp`
   cannot take it — and `tendstoUniformlyOn_const_mul`.  Inside the finished proof `hLlb` is used
   exactly twice, to keep `θ_n` off the origin and to keep the denominator bounded below, so the
   count of two `L ≠ 0` dependencies is now confirmed *from a proof* rather than inferred by
   reading.

   **This does not close item 1's first half**, and the distinction matters.  `hunif` has moved from
   an assumption to a derivation, but the derivation carries two hypotheses that are statements
   about the paper's own `𝒟_{n,k}` which this development does not supply.  Both have since moved.

   **`hreal` is closed.**  `EdgeUniform.edgeRatio_ofReal` gives it verbatim, reduced to the
   conjugation symmetry of `prop:two-cluster` written as Schwarz reflection of the two analytic
   data: `EdgeReflective g := ∀ z, g (-z) = conj (g (conj z))`, inherited by `edgeProfileFn` and
   passed to `divSine`.  The `x = 0` case is the one with content — it needs `Φ'(0)` purely
   imaginary, obtained by differentiating `Φ(-x) = conj Φ(x)` along `ℝ`.  **The reflection is not
   "`A` has real Taylor coefficients", and assuming that would be assuming something false**: it
   forces the coefficients real in *even* degree and purely *imaginary* in odd degree, since real
   throughout would give `A(-z) = A(z)`, i.e. `A` even, a different object.  This is consistent
   with what the tree already proves — `divSine Φ 0 = -2iΦ'(0)` is real exactly when `Φ'(0)` is
   imaginary, and `A(0)` is real.  The script catches it: the obvious `A(z) = A₀e^{αz}` with `A₀,
   α` real fails the identity on the first assert, and a real cubic coefficient in `Lg` breaks the
   reflection and the ratio stops being real.

   **`hθ` is proved**, as `EdgeUniform.tendstoUniformlyOn_edgeTheta_edgeArg`, and it is not an
   equicontinuity statement — it needs neither Arzelà–Ascoli nor the derivative-bound criteria that
   `Analysis/Calculus/UniformLimitsDeriv.lean` does carry, because \eqref{eq:edge-morse} is an
   *identity* in the Morse coordinate (`TwoCluster.edgeParam_level`), so the edge scaling is
   available in closed form.  `natMul_edgeParam_sq` gives `(nu_n)² = -λ/(κp_*(p_* - λ/n²))` exactly;
   `tendstoUniformlyOn_natMul_sq` converges it through `tendstoUniformlyOn_div`, the denominator
   tending uniformly to the nonzero constant `κp_*²`; and `eq_of_sq_eq_of_branch` extracts the root.
   That last step turned the anticipated friction into algebra rather than analysis: `w² = v²` with
   `v ≠ 0` leaves `w = ±v`, and `‖w - v‖ ≤ ‖w + v‖` excludes `w = -v`, where it would read
   `2‖v‖ ≤ 0`.  So the branch condition — the paper's choice of `t_+` in the closed upper
   half-plane, carried as a hypothesis because `w_n = -σ` satisfies everything else — discharges
   both the square root and the constant identification, and no real-root-against-complex-`σ`
   mismatch arises.  `edgeConst_identity` supplies the constant.

   **The two edges are the same theorem with `κ` negated, and mixing them is inconsistent.**  The
   statement is for `p = p_* - λ/n²`, where \eqref{eq:Cpm} has `f''(τ_+) > 0`, so `κ > 0`,
   `𝒞 = π²κp_*²τ² > 0`, `σ² = -λ/(κp_*²) < 0`, `σ` is imaginary and `σ·l'/i` is **real** — which is
   why `θ` is real on the band side.  The lower edge runs `p = p_* + λ/n²` with `f''(τ_-) < 0`, and
   \eqref{eq:Cpm}'s explicit minus makes `𝒞 = -π²κp_*²τ² > 0`.  A first test model paired a
   lower-edge `κ` with the upper-edge parametrization and failed immediately; both consistent
   combinations are now exercised, and the structure is recorded in the docstrings rather than left
   for a later reader to re-derive wrong.

   **`hunif` is therefore proved outright.**  `tendstoUniformlyOn_edgeProfile` carried two
   hypotheses and both are discharged — `hreal` from `EdgeReflective A` and `EdgeReflective Lg`,
   `hθ` from the above — so what it now rests on is the two reflections and the choice of `t_+`.

   **One of those three is stated more strongly than the paper supplies it, and only the lower edge
   sees the difference.**  `edgeRatio_ofReal` asks for `EdgeReflective Lg` *on the nose*, but
   `𝔯_+(0) = 𝔯_I(p_*)τ` is real and, by the paper's own `Θ_* = arg(𝔯_I(p_*)τ) ∈ {0,π}`, may be
   **negative** — and at a negative value no branch of the logarithm reflects on the nose.
   `EdgeBranch.exp_eq_of_reflective` shows the defect always lies in `2πiℤ`, and it is measured as
   exactly `1 × 2πi` where `g(0) < 0` and `0` where `g(0) > 0`.  So an instantiation built against
   the on-the-nose form would fail at the lower edge and nowhere else — the kind of defect that
   surfaces late.  `EdgeBranch.edgeProfileFn_reflective_of_periodic` is the version that survives,
   and it costs nothing, since `Lg` enters only through `e^{-nLg}` and `e^{-2πinc} = 1`.  **That
   upgrade is done.**  `divSine_conj_eq` and `edgeRatio_ofReal` used the two on-the-nose
   reflections at exactly one point, to build `EdgeReflective (edgeProfileFn A Lg n)`, so both now
   take *that* as their hypothesis and neither mentions `A` or `Lg` reflecting on its own.
   `eventually_exists_root_near_lattice_of_periodic` is the lattice statement against the surviving
   form; `eventually_exists_root_near_lattice_of_reflective` remains as its `c = 0` special case, so
   an instantiation at an edge where the branch does reflect exactly is unaffected, and one at the
   lower edge now has a statement to land on.

   **The instantiation layer between `hunif` and `𝒟_{n,k}` is four statements, not one**, and they
   split by whether they route through the packet expansion.  Six of the seven ingredients
   `tendstoUniformlyOn_edgeProfile` consumes are now present and `hgap`-independent: the analytic
   root branches (`ClusterDerivative`), `𝒜_+` analytic along them (`AmplitudeBranch`), `𝒟_{n,k}`
   analytic in the parameter (`MinorHolomorphy`), the regularized `A` with `A(0) ≠ 0` in the Morse
   coordinate (`TwoCluster.amplitude_mul_eq`, `amplitudeExt_ne_zero`), an analytic **branch of
   `log 𝔯_+`** (`EdgeBranch.exists_analyticAt_log`, whose `L'(0) = g'(0)/g(0)` is exactly what
   `EdgeUniformizer.branchDeriv_eq` consumes), and the reflection algebra.

   The seventh is `eq:two-cluster` itself with a remainder **uniform in `λ`** — pointwise it is
   already the hypothesis set of `TwoCluster.tendsto_edgeRatio_of_twoCluster` — and it consumes
   `prop:app-local-extraction` at packet size `k+1`.  `MixedRatio.norm_mixed_le_gap_mul_rootTerm`'s
   bound is `λ`-free *in form*, its constants being `K a` from `hfac` and `q` from `hgap`, so
   uniformity reduces to whether those constants can be chosen **once for a whole compact
   `p`-set** rather than per point.  That question was recorded here as unchecked; it is now
   checked, and it splits.

   **For the outer variables the constant is uniform, and that is a theorem.**
   `MixedRatio.exists_bound_circleIntegral_factor_outer_uniform` gives one `B` serving every
   `p ∈ S` and every exponent `j ≤ J`, by composing
   `MixedTerm.norm_circleIntegral_factor_outer`'s `ML` estimate with
   `AmplitudeBranch.exists_bound_pencilSymbol_on_sphere`, which is *already* uniform over a
   compact parameter set and needs only non-vanishing of the pencil on the one circle.  Uniformity
   in `j` is `pow_le_max_one`.  The composition also makes `AmplitudeBranch` a consumed module
   rather than a leaf reached only by the root re-export.

   **For the inner variables it is uniform as well, and the ingredient recorded here as missing
   was not missing but unattempted.**  An inner factor is *evaluated* rather than bounded —
   `MixedTerm.circleIntegral_factor_at_root` reads it as the exact residue
   `2πi·ζ^j·ζ^m·C(ζ)/H_p'(ζ)` — so its constant carries `1/H_p'(ζ)` and one constant over a compact
   set needs a **lower** bound on `|H_p'(ζ p)|`.  This file called that "uniform simplicity of the
   selected roots", a statement about the packet that nothing supplied.  It is in fact the extreme
   value theorem: `AndreiefRep.exists_lower_bound_derivative_hpPoly` gets it from simplicity **at
   every point** of a compact set carrying a continuous root selection, `H_p'` being jointly
   continuous because `H_p` is affine in `p` (`continuous_derivative_hpPoly`).
   `MixedRatio.exists_bound_rootResidue_uniform` then bounds the whole residue in one step, the
   two non-vanishing hypotheses entering only to make the negative power and the quotient
   continuous, with uniformity over `j ≤ J` by the finite-sum bound.  It is stated about the
   residue *value*, so it carries no `ε`, `δ` or isolation hypothesis.

   **What the hypotheses do cost is the continuous selection, and that cost is real.**
   `check_uniform_residue_bound.py` measures it on `H_p = z² - 4(1-p)z + 3(1-p)`, whose roots
   collide at `p_* = 1/4`.  On `[0.4, 0.8]` the minimum of `|H_p'(ζ p)|` is `1.2` and one constant
   `24.457` bounds the residue over every `p` and every `j ≤ 4`, both stable under grid refinement
   from 51 to 3201 points — so these are a genuine minimum and supremum, not grid artifacts.
   Approaching `p_*`, `|H_p'| ∼ 2√3·√δ` and the residue `∼ 0.403/√δ`, growing by 93.6 over four
   decades of `δ` against the 100 the rate predicts, so no uniform bound survives a set whose
   closure meets `p_*`.  **The selection fails before the bound does**: the two roots are
   themselves `O(√δ)` apart — for a monic quadratic `|H_p'(ζ₁)| = |ζ₁-ζ₂|` exactly, which the
   table exhibits — so no continuous choice of an *individual* root extends through `p_*`, and the
   theorem is empty there rather than false.  That is the same simple-locus restriction
   `AmplitudeBranch` already records as mathematics rather than formalization, reached here from a
   second direction.

   **Both constants are also available in the shape `hfac` actually consumes**, which the plain
   bounds are not: `hfac` wants *(an `n`-free constant) × (its own base)^m* per factor, and
   `exists_split_bound_rootResidue_uniform` and `exists_split_bound_factor_outer_uniform` are that
   constant, `p`-uniform, for a residue variable and for an outer one respectively.  The
   `n`-dependence sits entirely in the base, `‖ζ p‖^m` or `R^m`, which is what makes the assembled
   estimate `n`-free in form.

   So neither half of the constant is the obstruction, and neither is `hgap`, which
   `GapDischarge.hgap_of_pointwise` discharges at every `ℓ`.  What is left of item 1's seventh
   ingredient is assembling these into `eq:two-cluster` with a `λ`-uniform remainder at packet size
   `k+1` — a composition, against a compact `p`-neighborhood, with the pieces now present on both
   sides and in the right shape.

   **The combinator that composition runs through is now built.**
   `EdgeUniform.tendstoUniformlyOn_div_add_of_negligible` is the uniform counterpart of
   `TwoCluster.tendsto_div_add_of_negligible`, which is what stood between the uniform core
   (`tendstoUniformlyOn_edgeRatio`, already proved) and a uniform statement *with remainders*:
   the pointwise assembly divides through by `D` and reads the quotient as
   `(N/D + rN/D)/(1 + rD/D)`, and doing that uniformly needs a denominator uniformly near the
   constant `1`, which is bounded below by `1` with no hypothesis — so none of the `0 < a` care
   that `tendstoUniformlyOn_div` needs in general arises here.  What the uniform statement
   consumes is the two remainders being uniformly negligible.

   **The collapse of the constants is now proved, and the shape it takes is worth stating.**
   `Shields.exists_forall_of_isCompact_of_directedOn` is the finite-subcover-then-maximum step in
   one statement, for a **directed** family of conditions rather than a monotone order: the pairs
   `(C, q)` that work are not upward closed, since `q < 1` is lost the moment a maximum is taken
   against an inadmissible `q`, and a `SemilatticeSup` hypothesis on the constants would lose
   exactly that clause.  Admissibility rides on a set instead.
   `Shields.tendstoUniformlyOn_div_of_local_geometric` composes it with the reading of a geometric
   bound as a uniform limit, and `PacketUniform.exists_rem_tendstoUniformlyOn_of_local` is the
   packet split carrying that remainder — the identity at every index and parameter, and
   `rem/E → 0` uniformly on the compact set, which is precisely
   `tendstoUniformlyOn_div_add_of_negligible`'s hypothesis.  Two hypotheses that looked necessary
   are not: the scale need not be nonvanishing, since where it vanishes the geometric bound forces
   the remainder to vanish with it and `0/0 = 0`; and the constant need not be nonnegative,
   `max C 0` absorbing a negative one.

   What is left of the seventh ingredient is therefore no longer the collapse but the
   **instantiation**: producing the local geometric bound for the actual packet terms and scale,
   which is `prop:app-local-extraction` at packet size `k+1` read at each parameter.  Its two
   constants are both in hand (`exists_split_bound_rootResidue_uniform`,
   `exists_split_bound_factor_outer_uniform`) and its gap ratio is a neighborhood statement
   (`PacketGap.exists_nhd_packet_gap_ratio`), which is exactly the local shape the collapse
   consumes.

   **The bridge between the two shapes is built.**  `PacketUniform.local_geometric_of_gap` takes
   the packet's own form — a subdominant term of modulus `C_s·P_s(y)^{-m}`, its product above the
   dominant scale by the gap factor `1/q`, the scale itself `S(y)^{-m}` — and returns the geometric
   bound at rate `q`; `exists_rem_tendstoUniformlyOn_of_gap` composes it with the collapse, so the
   hypothesis bundle a caller has to supply is stated in packet quantities rather than in
   `‖r‖ ≤ Cq^m‖d‖`.  It is `norm_rootTerm_le_of_gap`'s first consumer outside its own module.
   The bundle has eight clauses, which is where an unsatisfiable combination hides, so
   `exists_rem_tendstoUniformlyOn_of_gap_nonvacuous` instantiates it at three selections with a
   genuinely subdominant third — the empty-rest witness exercises no gap at all.  And they are now supplied:
   `PacketInstance.exists_rem_tendstoUniformlyOn_rootTerm` is the statement about
   `LocalFactor.rootTerm` rather than about an abstract family, `norm_rootTerm_eq_amp` putting
   `MixedRatio.norm_rootTerm_eq` at `n = m - k` where the exponent `-n-k` becomes `-m`.

   One shape had to change to get there.  The amplitude is **not** parameter-free — it carries
   `‖Δ(ζ∘v)‖²` and the residue denominators, both moving with the parameter — so the constant can
   only be a *bound* on it, and `local_geometric_of_gap`'s equality is the wrong form for the
   concrete terms.  `local_geometric_of_gap_le` is the right one, and noticing that is the whole
   difference between the abstract statement and the instantiated one.

   What is left is producing that theorem's own hypotheses at the pencil: the gap ratio from
   `PacketGap.exists_nhd_packet_gap_ratio` and the amplitude bound from `MixedRatio`'s split
   bounds, both at the actual `ζ` and `p`.  That is composition against named objects, with no
   shape mismatch left in it.

   One hypothesis came out weaker than drafted, and it is worth recording because the first
   version asserted the opposite.  Non-vanishing of `D + rD` is **not** a second assumption
   alongside `D ≠ 0`: `rD/D → 0` uniformly puts `‖rD/D‖ < 1/2` eventually, so `‖1 + rD/D‖ > 1/2`
   and `D + rD = D(1 + rD/D)` is a product of non-zeros.  The pointwise version carries it
   separately, which is avoidable there too.

   **And that composition needs a cover for its radius but not for its constants**, which was worth
   separating.  `RootConvergence.exists_uniform_norm_ge` gives a *single* positive lower bound for
   `‖g z t‖` over a whole compact parameter set at a fixed contour radius, with no cover at all:
   `K ×ˢ` sphere is compact and `‖g‖` continuous and positive there, so it attains a positive
   minimum.  That is stronger than collapsing `exists_finite_cover_norm_ge`'s cover, and it locates
   what the cover in `lem:app-subset-gap` is really carrying — the **radius**, which genuinely
   cannot be chosen globally, and not the constants, which can.  Worth keeping in view: `PacketGap.exists_nhd_packet_gap_ratio` is a *neighborhood*
   statement, and item 5 measures that no single radius serves a whole compact set even where the
   gap holds pointwise, so the assembly is a finite cover with a max over finitely many constants,
   exactly as `lem:app-subset-gap` does it, and never one global choice.  No single radius serves a whole
   compact set even where the gap holds pointwise, which is measured in item 5.

   **The Vitali absence recorded here was wrong.**  The pinned Mathlib does carry the upgrade, as
   `_root_.TendstoLocallyUniformlyOn.deriv` in `Analysis/Complex/LocallyUniformLimit.lean`: a
   locally uniform limit of holomorphic families upgrades to the derivatives, by the Cauchy
   estimate and with no normal-families theorem involved.  That *is* `hunif'`.  The name-shaped
   search that produced the absence missed it because it is declared with a `_root_.` prefix.  What
   is genuinely absent is a Vitali theorem upgrading a *pointwise* limit to a locally uniform one —
   a different and weaker gap, and one not needed once the assembly above supplies the uniform
   limit directly.  **`hunif'` is now proved**, as
   `EdgeUniform.tendstoUniformlyOn_deriv_ofComplex`: `TendstoLocallyUniformlyOn.deriv` does the
   upgrade, `tendstoLocallyUniformlyOn_iff_forall_isCompact` restricts to the compact image, and
   `HasDerivAt.real_of_complex` with `Complex.abs_re_le_norm` descends to `ℝ`.  No normal-families
   theorem enters.

   Its one hypothesis that genuinely costs something is `hloc` — locally uniform convergence on a
   complex *neighborhood* of `K`, strictly stronger than uniform convergence on `K` — and it was
   checked rather than assumed to be available.  It is: `tendstoUniformlyOn_edgeRatio` quantifies
   over an arbitrary type and set, so it instantiates at a complex neighborhood directly, where
   `π√(λ/𝒞)` is still bounded above and away from zero.  Measured on a complex thickening of
   `[a,b]`, the sup error runs `1.54e-2 → 3.75e-3` against `1.52e-2 → 3.68e-3` on the real interval
   — same rate, same order, with `inf|L| = 1.36 > 0` there — so the extra strength of `hloc` costs
   nothing at the edge.  The holomorphy hypothesis is discharged for the edge ratios by
   `divSine (edgeProfileFn A Lg n)` being entire, composed with `θ_n` analytic off the origin.
2. **The charge density of the dominance jump.**  The *dichotomy* is proved: `InterfaceCharge`
   realises the charge as the mean-value defect `circleAverage 𝒰 c R - 𝒰(c)`, shows it is `0`
   where one sheet dominates the whole disc (`circleAverage_potential_eq_of_le`) and strictly
   positive where the two exchange dominance (`lt_circleAverage_potential`,
   `lt_circleAverage_potential_of_exchange`), which is what `prop:collision-filter` at `j = k`
   asserts.  The exchange form takes its two signs at `c ± iR`, exactly the output of the
   already-proved `Band.dominance_exchange`.  `circleAverage_lt_circleAverage` — the strict form,
   where Mathlib carries only `circleAverage_mono` — was built for it, and
   `HarmonicOnNhd.circleAverage_eq` with `AnalyticAt.harmonicAt_log_norm` discharge the two-sheet
   model's hypotheses for the paper's actual sheets rather than assuming them.

   **The density is now proved, and it needed neither of the two absences it was recorded
   against.**  `ChargeDensity` gives the jump in the normal derivative outright:
   `normalJump_half_abs_sheetGap` shows the one-sided derivatives of `|d|` along the normal at a
   regular point of `{d = 0}` are `±‖F'(c)‖`, so the jump for `½|d|` is `‖F'(c)‖ = |∇d(c)|`.  The
   route is local — `d = Re F` is differentiable at `c`, `d(c) = 0`, and `|·|` turns one derivative
   into two one-sided ones of opposite sign — so no divergence theorem and no co-area formula
   enters.  `tendsto_circleAverage_abs_re_div` then gives the *rate*: the mean-value defect of
   `½|d|` is `(|∇d(c)|/π)R + o(R)` at a general interface point, by Taylor's theorem to first order
   against `circleAverage_abs_re_linear`, which is `ModelCharge`'s computation at an arbitrary
   amplitude and phase (a rotation of the integration variable, which a full period does not see).
   So `1/π` is not an artefact of the linear model.

   `check_charge_density_general.py` closes the loop the co-area formula would have closed: it
   integrates `log(R/|w-c|)` against `(|∇d|/2π)H¹` along the *actual curved* level set of a cubic
   `F` with `F'(0) = 0.7 + 1.3i`, and the prediction matches the measured defect to `3×10⁻⁶`
   relative at three radii.  The constant a co-area computation would have to produce is the one
   proved here.

   What is left of this item is the **identification of the charge as a measure** — that the defect
   is `∫log(R/|w-c|)dμ` for `μ = (|∇d|/2π)H¹⌞{d = 0}`, rather than that its density and rate are
   what they are.  That is a Riesz decomposition, and it is a *different* absence from the two
   below.  The textbook route for the density consumed `min(u₊,u₋) = u₋ + ½(d - |d|)` with `d`
   harmonic, making the charge `-½Δ|d|`, i.e. `|∇d|` against `H¹⌞{d = 0}`: a co-area computation
   against a measure-valued distributional Laplacian.  That route is not the only one, which is the
   finding.  Present: `InnerProductSpace.laplacian`
   (pointwise, `C²`), `HarmonicAt`/`HarmonicOnNhd`, `hausdorffMeasure`, the divergence theorem on
   a box, `TemperedDistribution`, `Sobolev`.  Absent, searched by statement shape rather than by
   name: subharmonic functions — the sub-mean-value inequality against `circleAverage` — the Riesz
   decomposition, and any Laplacian valued in measures.  (The `Riesz` declarations in the library
   are Riesz–Markov–Kakutani, a homonym.)

   **Items 2 and 3 do not in fact share a dependency.**  This was recorded as "density against
   density" — this item's normal-derivative jump and item 3's `μ' > 0` — but item 3's density needs
   only a vertical boundary limit, which `PoissonDensity.plemeljBoundary_of_tendsto` converts with
   no potential theory at all; see item 3.  What follows applies to **this** item's
   normal-derivative jump alone.  Naming the shared dependency "subharmonic functions" both
   understates how far away it is and overstates how much of it is needed.  A minimal layer for
   these two uses is four things: `Δ|d|` as a distribution for `d` harmonic, which is a definition
   once the framework is in hand; integration by parts on `{d > 0}` and `{d < 0}` separately;
   identification of the boundary term with `|∇d|` against `H¹⌞{d = 0}`; and `∇d ≠ 0` on the level
   set away from isolated points.  The first and last are small.  **The second and third are each a
   Mathlib-scale contribution**: the divergence theorem at the pin
   (`integral_divergence_of_hasFDerivAt_off_countable`) is stated on a *box*, with nothing for a
   `C¹` domain, and the boundary here is the level curve `{d = 0}`; and there is **no co-area
   formula in Mathlib at all** — `hausdorffMeasure` exists, the formula relating it to a level-set
   integral does not, confirmed by a library-wide search returning nothing.  **Both absences are
   against Mathlib `8e45b05`, and neither is in flight**: an open-PR search by statement shape as
   well as by name — `coarea`, `co-area`, `divergence theorem`, `Stokes theorem manifold boundary`,
   `subharmonic`, `distributional Laplacian`, `Green's theorem` — returns nothing relevant.  They
   are no longer on this item's path, since the density above is proved without them; they would be
   needed only for the measure identification.

   **The model case is computed, and it pins the constant.**  `max vp vm = vm + ½(d + |d|)` isolates
   the whole non-harmonic contribution as `½|d|`, since `vm` and `d` are harmonic and contribute
   nothing to a mean-value defect; at `d(w) = s·Re w` — the leading order at a Morse interface —
   `ModelCharge.circleAverage_half_abs_linear` gives the defect as `(s/π)|R|`.  **Linear in `R`** is
   the content: a one-dimensional charge on the interface curve gives that, a two-dimensional
   density would give `R²`.  So the model confirms where the charge sits and turns `1/π` into a
   check on any future co-area computation rather than something to be discovered by it.
   `integral_abs_cos_two_pi` is proved here because Mathlib carries no `∫|cos|`.

   **`Potential.Missing.laplacian` should be re-measured before it stays on this list.**  It asks
   that L¹_loc convergence carry weak convergence of Riesz measures, and the pinned Mathlib has a
   *general* distribution framework, not only the tempered one: `Analysis/Distribution/` supplies
   `𝓓^{n}(Ω, F)` with its LF topology, `𝓓'(Ω, F)`, `Distribution.delta`, and
   `TestFunction.integrable_bilin`, which pairs a `LocallyIntegrableOn` function against a test
   function.  What remains is continuity of `u ↦ ⟪u, Δφ⟫` in L¹_loc, one estimate.  `Potential.lean`'s
   "Mathlib carries neither subharmonic functions nor logarithmic potentials" is accurate about
   those objects and misleading about this step.

   A local model of the potential as a `max` of *two* sheets is only correct when exactly two
   `k`-subsets compete, which is `eq:packet-gaps` — so the closure of that clause is a
   **prerequisite** of this item's model, and the dependency runs that way and not the other.
   `PacketGap.prod_erase_lt_of_gap` is the link: each `k`-subset of a `(k+1)`-root packet omits one
   member, omitting a larger modulus gives a smaller product, so the two smallest products omit the
   pair's two ranks and every other subset is separated by exactly the lower gap ratio — checked
   numerically to ten digits, separation and gap ratio both `0.1266171486`.
3. **`thm:compact-band`**, whose four clauses have **three different dependencies**, so treating it
   as one item was too coarse.

   *Support*, `[p_{k,-},p_{k,+}] ⊆ supp μ`, carried as `hbandSupp`, is **closed** and needed none
   of the potential theory the paper's route uses.  Off the carrier the mean-value equality for the
   logarithmic potential holds *exactly* — `BandSupport.circleAverage_logPotential_eq`, by Fubini
   through `intervalIntegral_integral_swap` with joint integrability from the kernel being trapped
   between `log(δ-R)` and `log(D+R)` on the product of the circle with the compact carrier, then
   `AnalyticAt.harmonicAt_log_norm` and `HarmonicOnNhd.circleAverage_eq` evaluating the inner
   average.  Its contrapositive `mem_of_lt_circleAverage` says a point where the potential strictly
   fails that equality cannot lie outside the carrier, and a strict failure at an interior band
   point is exactly what `InterfaceCharge.lt_circleAverage_potential` delivers.  So `hbandSupp`
   reduces to `eq:potential-identity` plus the interface dichotomy — **no subharmonic functions, no
   Riesz decomposition, no distributional Laplacian.**  Non-vacuity is witnessed at a Dirac mass.

   *Containment* is `Band.BandData.support_subset_of_zeros`, already present.

   *Confinement* — every zero of `P_{n,k}` strictly inside the band, which is the `hbandZeros` this
   item used to be named after — consumes strict interlacing, `lem:edge-zeros`, the zero-free
   interval from `thm:cluster`, and exterior duality.  All four are cluster-expansion analysis with
   no potential theory anywhere, so **it belongs with item 5**, waiting on `prop:two-cluster` and
   `lem:edge-normal-form`, and not with item 2.

   *Density* — positive and real analytic in the interior — was listed here as the clause touching
   item 2's shared dependency, through `cor:phase-density` and Sokhotski–Plemelj to the Riesz
   measure.  **That is wrong, and `PoissonDensity` shows why.**  `PlemeljBoundary` is *exactly* the
   statement that `G` has a vertical boundary limit at every real point, and
   `plemeljBoundary_of_tendsto` turns that limit into the density with **no further input** — no jump
   formula, no Riesz measure, no subharmonic functions.  The absolutely continuous side is proved
   outright: `plemeljBoundary_withDensity` for any bounded continuous probability density, and
   `integral_eq_phase_density_of_density` composing it with every side condition of
   `integral_eq_phase_density` discharged.  `phase_density_pos` supplies the positivity of `-θ'/π`.

   So this clause shares **nothing** with item 2.  What it needs is the *vertical boundary limit of*
   `G_{f,k} = -d/dz log 𝔛_k(1/z)` *on the band from above* — analytic continuation of the selected
   branch to a two-sided neighborhood — and the same input gives the real-analyticity half.
   Nothing here constructs it: `Band.BandData` carries one opaque switching set, and the selected
   branch is not built as an analytic function near the band.  That is a much smaller target than
   the co-area formula item 2 would need, and it is not in Mathlib's court at all.

   **The dependency is now in a type rather than in prose.**
   `PoissonDensity.plemeljBoundary_of_continuousExtension` takes an extension of `G` across the real
   axis — continuous at every real point, agreeing with `G` above it — and returns the density
   `-Im(Gext)/π` outright, through `tendsto_vertical_of_continuousAt` and
   `plemeljBoundary_of_tendsto`.  So what remains of this clause is exactly the *existence* of that
   extension and nothing else about boundary behavior.

   **And the branch of the logarithm is not what has to be continued.**  `eq:Gk` writes `G` through
   `log 𝔛_k(1/z)`, which is why this item was recorded as needing analytic continuation of the
   *selected branch*.  Differentiating `exp ∘ L = Y` gives `L' = Y'/Y` immediately
   (`Increment.hasDerivAt_eq_logDeriv`), so **every** analytic branch of `log Y` has the same
   derivative and the logarithmic derivative is a single-valued analytic function wherever `Y` is
   analytic and nonvanishing.  `Increment.hasDerivAt_comp_inv` carries the `1/z` of `eq:Gk` through
   the chain rule, so the two readings agree.  What the extension asks for is therefore analyticity
   and non-vanishing of `𝔛_k` itself on a two-sided neighborhood — no branch, no cut, and no
   choice — and `Increment.plemeljBoundary_of_analytic_nonvanishing` *builds* the extension from
   exactly that, `-Y'/Y` being continuous because a complex-differentiable function on an open set
   has an analytic derivative there.

   **And that statement is now proved from the root branches.**  `𝔛_k(1/z)` is a product over the
   modulus-minimal packet, and the packet is a *set*, not a labeling; so what makes the product
   analytic is that the set is **locally constant**.  It is, for a reason with no analysis in it:
   `BandExtension.eventually_packet_sep` says the separation is finitely many strict inequalities
   between continuous functions and so survives a perturbation, and uniqueness then forces the
   *same* set rather than merely one of the same size (`eventually_packet_eq`).  The rest is a
   finite product, and `tendsto_vertical_of_packet_branches` discharges `cor:phase-density`'s
   hypothesis at a real point.

   What this does **not** ask, and the distinction is the whole content, is that the
   *modulus-selected* product be analytic across the band.  It is not — the labels exchange at a
   collision.  What is asked is that the branches continue, which at a Morse collision they do, and
   the local constancy is what lets the fixed-set product stand in for the selected one on the side
   where the selection picks that set.  So item 3 is now conditional on the same two things the rest
   of the edge analysis is: analytic root branches, and the modulus gap of item 4.

   One scope note, because it is a real limitation and not a formality.  `PlemeljBoundary` is a
   statement about *every* real point at once, so that theorem asks for the symbol on a
   neighborhood of the whole axis.  The mechanism is local, and
   `Increment.tendsto_vertical_of_analytic_nonvanishing` is the local form: analyticity and
   non-vanishing near one real point give the boundary limit there.  A localized `PlemeljBoundary`
   would be assembled from it point by point, with the band and its complement supplying the symbol
   by different arguments.  `tendsto_vertical_of_continuousAt` was over-stated in the same way and
   is now local, taking continuity at the single point it is applied at.

   Two things the separation buys.  **Only continuity is used, not analyticity**: analytic
   continuation is how such an extension would be obtained, but the boundary limit asks no more than
   continuity at the real point, so no further boundary regularity is hiding in the gap.  And the
   hypotheses are checked satisfiable — `plemeljBoundary_extension_nonvacuous` instantiates at
   `Gext = -i`, where the density is `π⁻¹ > 0`, matching the sign `Rigidity.phase_density_pos`
   asserts.  That witness is worth keeping because `hagree` constrains `G` on the *upper* half-plane
   and a sign slip there would leave the hypotheses unsatisfiable with nothing in the conclusion to
   show it.
4. **The modulus-minimal packet.**  The *supply* half is closed at `γ > 0` outright
   (`NoEscape.infinite_setOf_levelRoot`) **and at `γ = 0` on the infinite-parameter model**:
   `InfiniteCoeff.infinite_setOf_root_gamma_zero` proves `lem:no-escape` there for
   `A(z) = ∏'(1 - αᵢz)` and `C(z) = ∏'(1 + βⱼz)` — genuine `tprod`s, not a `Fin a`/`Fin b` model —
   discharging every coefficient hypothesis of `NoEscapeCoeff.no_escape_of_gamma_zero` through
   `exists_taylorCoeff`, with `infinite_setOf_root_gamma_zero_geom` the non-vacuity witness at the
   geometric family.  **The infinite analogue of `esymmFin` is therefore not needed and is not a
   gap**: `coeff_eq_esymm` takes the coefficient sequence as data, and `exists_taylorCoeff` supplies
   one existentially with positivity, which is all the consumer reads.  Naming that sequence an
   elementary symmetric function would add a definition and prove nothing further — the same
   decision `InfiniteCoeff`'s own docstring records.  What follows is the earlier reading of this
   item, kept for the analytic input it names:
   `NoEscapeCoeff` bridges the polynomial's coefficients to the Taylor coefficients
   `(-1)^m e_m(α) + q e_m(β)` and closes both branches of the paper's argument.  What is left is
   **narrower than the convergence statement this used to name**: that statement is built.
   `Shields.Analysis.Complex.CanonicalProduct` gives a canonical product over an infinite summable
   family as an entire function (`differentiable_canonicalProduct`) of minimal exponential type
   (`exists_bound_of_minimalType`) whose zero set is exactly the family
   (`canonicalProduct_eq_zero_iff`) and is discrete (`finite_setOf_mem_ball`) — and this tree
   already reaches it through the `EdreiClass/CanonicalProduct.lean` re-export shim.  The genuine
   remainder is the *coefficients*: `NoEscapeCoeff.coeff_eq_esymm` is stated for `esymmFin`, the
   elementary symmetric function of a **finite** family, and the infinite analogue is not there;
   The **multiplicity is now closed**: `analyticOrderAt_canonicalProduct` gives the order of
   vanishing at a nonzero `z₀` as exactly the number of indices carrying it — `0` when none does,
   so it also says where the product is nonzero.  The route is `canonicalProduct_eq_pow_mul`,
   peeling a whole packet at once by induction on the finite index set on top of the existing
   one-factor `canonicalProduct_peel`, with `‖0‖⁻¹ = 0` the reason zeroing indices out keeps the
   reciprocal norms summable (`summable_inv_norm_zeroed`).  The two halves consume the two
   directions of "`S` collects the indices carrying `z₀`" separately: the factorization needs only
   that every index in `S` carries `z₀`, so `S` may be a sub-packet, while the cofactor's
   nonvanishing needs that `S` collects every such index.  Note the
   `γ = 0` case *cannot* be stated on the `Fin a`/`Fin b` model: such a symbol is rational,
   `A + qC` is a polynomial, and `lem:no-escape`'s conclusion is false there, exactly as its
   nonrationality hypothesis requires.  The *selection* half — that the constructed family is
   the modulus-minimal `k`-packet — now has the step that needed the infinite-parameter model.
   `Shields.exists_finset_lt_of_notMem` gives an **initial segment by modulus of any prescribed
   size**: for every `k` a finite set of at least `k` indices whose moduli are all *strictly* below
   every modulus outside it.  The set is a sublevel set `{n | ‖aₙ‖ < r}` — finite because the moduli
   tend to infinity, and containing `{0,…,k-1}` once `r` clears their maximum — and being a sublevel
   set is exactly what makes the separation strict and why no ordering of the index type is needed.
   `exists_finset_zero_lt_of_notMem` states it on the zeros of the product, where
   `analyticOrderAt_canonicalProduct` supplies the multiplicity.  So "the `k` smallest moduli" can
   now be *spoken of* on an infinite family, which is what the item said had to come first.

   **The identification with the paper's packet is now the uniqueness statement, and it is proved
   unconditionally.**  `Shields.eq_of_forall_lt_of_card_eq`: two finite sets of the same
   cardinality, each of whose members is strictly below every non-member, are equal.  So the segment
   `exists_finset_lt_of_notMem` produces is *the* modulus-minimal packet of its size, not one choice
   among several, and "the zeros of smallest modulus" names a definite object.  The proof is
   antisymmetry with no analysis in it — if the sets differ, equal cardinality forces an `i` in the
   first but not the second and a `j` in the second but not the first, and the two separation
   hypotheses give `f i < f j` and `f j < f i` — so it is stated over any linear order, with
   `eq_of_forall_norm_lt_of_card_eq` the instance at the moduli.

   **What is *not* unconditional is existence at cardinality exactly `k`**, and
   `Shields.not_forall_lt_of_eq` says precisely why: strict separation cannot split a tie, so when
   several indices share the boundary modulus no `k`-element set has the separation property at
   all.  `exists_finset_lt_of_notMem` accordingly delivers `k ≤ S.card` and not equality.  A modulus
   gap at rank `k` is exactly the hypothesis that excludes the tie — the same `M < μ` that item 5
   carries, reached here from the selection side.  So what remains of this item is that gap, which
   is a scope condition on the pencil rather than an unproved assertion.

   **The gap is now explicit, and shown to be a threshold.**  `HasModulusGap ζ k` is the condition,
   and `hasModulusGap_iff` is the point: it holds exactly when some radius carries `k` roots
   strictly inside and **none on it**.  So it is a property one reads off a family by sorting its
   moduli, which is what "scope condition rather than unproved assertion" has to mean if it is to
   mean anything.  Under it `existsUnique_packet_of_hasModulusGap` gives the packet of size
   *exactly* `k`, existence being what the gap buys and uniqueness needing none of it, so the
   `k ≤ S.card` above becomes equality.  `not_hasModulusGap_tie` exhibits the failure: two roots of
   equal modulus cannot be split at rank `1`.

   Two clauses of `lem:app-subset-gap` were listed here on the ground that they wait on the
   selection object.  **They do not, and both are now proved.**  Clause (2) is
   `GapDischarge.hgap_of_pointwise`, which cannot detect minimality at all — see item 5.  Clause (1)
   is `exists_radius_separating`, elementary on the finite-parameter model: for the polynomial
   pencil the remaining-root set is finite, so selecting the `k` smallest moduli is a finite sort,
   and the primitive was already in the tree — `orderStat`, with monotonicity, the
   Lipschitz bound and continuity all proved (now `Shields.orderStat`, shared, and re-exported
   by `Switching`).  This file's own note that it is "never applied to the
   zero set" was right, and applying it is a one-liner rather than a construction.

   **What genuinely needs the infinite-parameter model** is the Schoenberg–Edrei statement, where
   `H_z` is entire with infinitely many zeros and "the `k` smallest moduli" must first be shown to
   *exist*.  And there **one primitive unblocks both halves of this item**:

   > a canonical product `∏(1 - z/aᵢ)` over an infinite family with `∑ 1/|aᵢ| < ∞` converges
   > locally uniformly on `ℂ` to an entire function whose zero set is exactly `{aᵢ}` with
   > multiplicity.

   All of that is now proved in `Shields.Analysis.Complex.CanonicalProduct`, multiplicity
   included, so what this item waits on is the infinite elementary symmetric functions alone —
   neither the convergence nor the order.

   That gives the `γ = 0` supply half its entire function of minimal type with the stated
   coefficients, and gives the selection half the two things it lacks — that the zero set is
   *discrete*, so the `k` smallest moduli exist, and that it is *exactly* the `aᵢ`, so the selection
   ranges over the right set.

   **That primitive is now built**, as `CanonicalProduct`, and the Mathlib verdict it was scoped
   against had gone stale.  The pin carries
   `Summable.hasProdLocallyUniformlyOn_nat_one_add` — locally uniform convergence of `∏(1 + fₙ)` on
   an open set under a summable dominating sequence — and `tprod_one_add_ne_zero_of_summable` for
   nonvanishing, neither of which the earlier reading of "infinite products for `Multipliable` in
   normed fields" accounted for.  With `TendstoLocallyUniformlyOn.differentiableOn` for the limit,
   `canonicalProduct a z = ∏' n, (1 - z/aₙ)` is entire (`differentiable_canonicalProduct`) and
   vanishes exactly on the range of `a` (`canonicalProduct_eq_zero_iff`), with
   `finite_setOf_mem_ball` giving the discreteness the selection half consumes.  Non-vacuity is
   witnessed at `aₙ = 2ⁿ`.

   **The infinite-parameter numerator is now built too**, as `InfiniteSymbol`.  `A₊(z) = ∏(1 + αᵢz)`
   for a positive summable family is `canonicalProduct` at `aᵢ = -1/αᵢ`, since
   `1 - z/(-1/αᵢ) = 1 + αᵢz` and `‖-1/αᵢ‖⁻¹ = αᵢ`, so summability of the parameters *is* the
   summable-reciprocal hypothesis and everything transports: `differentiable_numerInf` (entire),
   `exists_bound_numerInf_minimalType` (minimal type, the predicate
   `NoEscape.exists_poly_of_minimalType` consumes), `numerInf_eq_zero_iff` (zeros exactly the
   `-1/αᵢ`) with `numerRoot_neg` giving the sign condition, and `exists_selection` (the `k`
   smallest moduli exist, by a greedy minimum outside a finite set iterated `k` times).  Both
   things the selection half was recorded as lacking are therefore supplied.

   **The denominator and the quotient are built too.**  `C₊(z) = ∏(1 - βⱼz)` is the same
   construction at `bⱼ = 1/βⱼ` and transports identically; `denomRoot_pos` puts its zeros on the
   positive reals where `numerRoot_neg` puts the numerator's on the negative ones, and
   `numerRoot_ne_denomRoot` reads the disjointness of the two zero sets off that sign opposition,
   which is what makes the poles of the quotient exactly the `1/βⱼ`.  `symbolInf` is
   `e^{γz}A₊/C₊`, holomorphic off its poles (`differentiableOn_symbolInf`), vanishing exactly on
   the zeros of `A₊` (`symbolInf_eq_zero_iff`), and normalized by `symbolInf_zero`.

   **The coefficient bridge is built, and this item is closed.**  `InfiniteCoeff` supplies the
   Taylor coefficients of `A₊` — *without* identifying them with an infinite elementary symmetric
   function, which is not needed: `no_escape_of_gamma_zero` uses only that the coefficient is real
   and eventually positive.  They come from the partial products through the recursion
   `c_{m+1}(N+1) = α_N c_m(N) + c_{m+1}(N)`, with `partialPoly_coeff_ge` bounding the `m`-th below
   by `∏_{i<m} αᵢ` — **by induction on `N`, not on `m`**, since stepping in `m` would need
   `α_N ≥ α_m`, false for a decreasing family.  The single analytic input is
   `tendstoLocallyUniformlyOn_iteratedDeriv`, locally uniform convergence carried to every
   iterated derivative.  `exists_taylorCoeff` then gives real coefficients positive for *every*
   `m`, and `iteratedDeriv_comp_neg_zero` puts `A` in the alternating form `eq:fAC` writes it in.

   `infinite_setOf_root_gamma_zero` is the result: for positive summable `α` and `β`, `A + qC`
   has infinitely many zeros.  Every hypothesis `NoEscapeCoeff` stated the lemma from is now
   discharged for the objects of `InfiniteSymbol`, so **`lem:no-escape` at `γ = 0` holds for the
   infinite-parameter symbol** rather than for a hypothetical family.

5. **The mixed-term `n`-decay bound of the Andréief deformation** — the former items 2 and 6 on
   power sums and `eq:Gk` folded into it, and `eq:packet-gaps`, once its own entry, is now closed.  **This item was mis-scoped until
   measured.**  It named the `2^k`-term expansion, which is not open: `Closures`'
   `torusIntegral_deform_expansion_aux` runs the induction over the `k` coordinates,
   `torusIntegral_deform_expansion_bool` regroups into the `2^k` terms,
   `torusIntegral_deform_split` separates head from remainder, and
   `DeformAndreief.deformStep_andreief` discharges the hypothesis — all sorry-free, all already
   in the tree.  \eqref{eq:app-cluster-derivative} was likewise recorded as untouched and is now
   proved (`ClusterDerivative.exists_const_cluster_final_and_derivative`, both clauses of
   `thm:app-cluster` with one constant and the same `q`), by Cauchy's estimate through
   `Complex.norm_cderiv_le` and `cderiv_eq_deriv` with the enlargement radius from
   `IsCompact.exists_cthickening_subset_open`.  The enlargement is load-bearing, not decorative:
   a bound on `K` alone yields no derivative bound on `K`, since `z ↦ Mz^N` is bounded by `M` on
   the closed unit disc for every `N` while its derivative there is `MN`.

   What closed around it:
   \eqref{eq:app-relative-error} was never rank-limited (`ClusterRelative.relative_error_packet`
   is `relative_error_rank_one` applied at the packet product, one line); the error hypothesis it
   needs is now produced with decay **in `n` at fixed outer radius**
   (`norm_circleIntegralPow_outer_packet_le`, constant free of `n`, rate `s/R < 1`); and the
   uniform `q_K` and single constant over a compact parameter set follow
   (`cluster_relative_error_uniform`).  Item 2's power sums come from the same place:
   `StieltjesLimit.exists_tendsto_powerSum_of_tendsto_logDeriv` derives them from the cluster
   estimate through compactness, transform continuity and Stieltjes determinacy — the paper's own
   route, which never passes through coefficients and so is untouched by `PowerSums`'
   coefficient-criterion refutation.  (Checked: the exact pair that refutation uses has *distinct*
   Cauchy transforms, so this does not route around it.)

   What actually remains is the **`n`-decay bound on a mixed term at fixed `R`**, and
   `norm_circleIntegralPow_outer_packet_le` is the wrong shape for it in two independent ways: it
   is stated for a pure `ℓ`-fold polycircle at a common centre and radius, whereas a mixed term
   sits at mixed centres and radii with `Δ(t)²` coupling the outer variables to the inner ones;
   and the inner variables have to be *evaluated as residues* rather than bounded — a sup bound on
   `|t-ζ|=ε` carries `(|ζ|-ε)^m` where the residue carries `|ζ|^m`, so a sup route survives only
   under `q^ℓ(1-ε/|ζ_min|)^{-(k-ℓ)} < 1`, coupling the small-circle radius to the gap.  The shape
   it needs is the `(σ,τ)` decoupling already in `ResidueEval`, and that shape mismatch is now
   fixed: `MixedTerm.torusIntegral_andreief_factored` equals a mixed torus integral of the Andréief
   integrand **at arbitrary centres and radii** with `∑_{(σ,τ)} sgn·sgn ∏_a ∮ kernelFactor`, on the
   sole hypothesis that no contour meets a pole.  `circleIntegral_factor_at_root` evaluates an inner
   factor as the exact residue, carrying `|ζ|^m` rather than the `(|ζ|-ε)^m` a circle bound would,
   and `norm_circleIntegral_factor_outer` bounds an outer one by `2πR·R^{j+m}·M`.

   Two of the three remaining steps are proved, in `MixedBound`.  The per-configuration bound is
   `norm_torusIntegral_andreief_le`: `‖mixed term‖ ≤ (k!)²·∏_a B_a` over the exponent range
   `σ(a)+τ(a) < 2k`.  And the repeated-root vanishing is
   `sum_signed_prod_eq_zero_of_repeat`, with `torusIntegral_andreief_eq_zero_of_repeat` at the
   Andréief integrand — **and it is the paper's own reason, made available by the factorization
   rather than by a resummation**.  Once `circleIntegral_factor_at_root` collapses an inner
   variable to the point evaluation `j ↦ Kζ^j`, two inner variables at the same root carry the
   *same* function of `j`; transposing those two positions inside `σ` leaves the product pointwise
   unchanged, since `ζ^x·ζ^y` is symmetric, while `sgn σ` flips.  `Finset.sum_involution` closes
   it.  In the torus reading the pointwise argument still does not apply — the two variables are
   distinct points and `Δ(t)²` is nonzero there — and what vanishes is the integral.  The
   hypothesis is checked not to be idle: with the two inner variables at *different* roots the term
   does not vanish and the pairing demonstrably fails, so "the same point evaluation" is doing the
   work rather than restating "two inner variables".

   The third step is proved too, as `MixedRatio.norm_mixed_le_gap_mul_rootTerm`, so
   **\eqref{eq:app-local-error} at general rank now holds conditional on exactly one named typed
   hypothesis** — `hgap`, the gap ratio, which is \eqref{eq:app-gap-ratio} in the form the
   comparison consumes.  Item 5 is a chain with no unexamined gap, and its single remaining link to
   item 4 is visible in the type of the theorem that uses it.

   **That link now lands on the threshold.**
   `ModulusGap.exists_radius_and_hgap_of_hasModulusGap` produces the separating radius and `hgap` at
   every configuration drawn from the packet, from `HasModulusGap` alone, and
   `hgap_of_pointwise_on` is `GapDischarge.hgap_of_pointwise` with the pointwise bound asked only on
   the packet — which is all a configuration drawn from the packet uses.  So item 5's chain is
   conditional on a threshold on the pencil and on nothing else.

   Two of its four sub-statements came out differently than scoped, both in the direction of less
   work.  **No selection split is needed**: with every one-variable factor in the shape
   *(n-free constant) × (own base)^m*, the common exponent does the work through
   `Finset.prod_mul_distrib` and `Finset.prod_zpow`, so the outer/inner distinction never has to be
   made.  And the head is an **exact equality, not a lower bound** — `norm_rootTerm_eq` computes
   `‖rootTerm‖` as an `n`-free constant times `(∏_ν ‖ζ_{v(ν)}‖)^{-n-k}`, because norms multiply
   through the definition; the ratio is formed by division rather than by an estimate, with no
   compactness, no amplitude lower bound and no nonvanishing hypothesis.
   `ClusterRelative.exists_norm_amplitude_lower_bound` remains the right tool for
   \eqref{eq:app-cluster-final}'s *uniform* constant over a parameter set, and is simply not what
   this step needed.  What *is* real is the case split: `pow_le_max_one` bounds `x^j` by
   `max 1 (x^J)`, and each one-sided guess fails on the other side — `x^j ≤ x^J` is false for
   `x < 1`, `x^j ≤ 1` false for `x > 1`, both asserted.

   The hypothesis is checked not to be idle: pulling the outer radius inside the largest root makes
   the mixed term *grow* relative to the head and exceed it, so the conclusion genuinely fails
   without `hgap`.

   **Building an iterated-residue formalism was considered and rejected on evidence.**  Mathlib has
   no residue calculus at the pin — every `residue` in the library is a residue *field* or *ring*,
   or an L-function's residue at a point, none of it the meromorphic notion — its entire
   `torusIntegral` API is 17 lemmas with nothing exchanging a residue in one variable for a torus
   integral in the others, and the tree's own such exchange,
   `ResidueEval.tendsto_partialIntegrand_andreief_residue`, is itself proved *through* the `(σ,τ)`
   expansion.  So a residue formalism would have to re-derive the expansion to obtain its own
   interchange and then duplicate it.  Factoring once and reading the inner factors as residues
   yields both the paper's citable reason for the repeated-root vanishing and the decay estimate
   from one lemma.

   **`hM` is closed, and the degree drop it turns on is a coefficient rather than an obstruction.**
   `AmplitudeBranch.exists_bound_pencilSymbol_on_sphere` bounds `F_p = C/H_p` on a circle carrying
   no zero of the pencil, uniformly over a compact parameter set, from non-vanishing alone — but
   that is a **single-circle** bound and is not `DeformAndreief`'s `hM`, which quantifies over the
   whole exterior `R₁ ≤ ‖z‖` because its outer radius runs to infinity.  A circle carries no
   information at infinity, so the transfer needs the absence of a degree drop, and that is now
   supplied: `exists_bound_pencilSymbol_on_exterior` gives the exterior bound from non-vanishing
   plus `deg C ≤ deg H_p`, and `exists_radius_det_staircase_eq_root_subset_of_degree` is
   `..._of_order` with `hM` discharged — **both `M` and `R₁` leave the type**, since neither
   appears in the conclusion and the exterior can be placed beyond the whole root set.

   Two things made this cheap where the ledger had priced it as a gap.  The general statement is
   one Mathlib lemma away: `Polynomial.isBigO_cobounded_of_degree_le` already compares the growth
   of two polynomials along `cobounded`, and what was missing was only the step from that to a
   bound on their quotient over a *closed exterior* — a far-field radius, then a compact annulus.
   That is `Shields.exists_bound_eval_div_of_degree_le`, and its converse
   `not_bddAbove_norm_eval_div_of_degree_lt` proves the degree hypothesis **sharp**, so the
   hypothesis is mathematics rather than an artifact of the route.  And the degree comparison
   itself is decided by **one coefficient** of `H_p`, the one in degree `deg C`, namely
   `(1-p)·lc C + p·A_{deg C}` — `degree_le_degree_hpPoly`, with no relation between `deg A` and
   `deg C` assumed.  The two specializations `..._of_degree_lt` and `..._of_degree_gt` reduce it to
   `p ≠ 1` and to `p ≠ 0` respectively, and each fails on the other side; the family
   `f = ∏(1+α_i t)/∏(1-β_j t)` constrains neither degree, since they count the `α`'s and the `β`'s
   separately, so both cases are live.  `check_exterior_symbol_bound.py` measures all of it: the
   sup settling on `|lc C / lc H_p|`, the divergence at rate `R^{deg C - deg H_p}` when the
   coefficient vanishes, and that every divergent case is still bounded on each individual
   circle — which is exactly why the single-circle bound could not be transferred.

   **`hgap` is discharged, and the ledger's reason for thinking it could not be was wrong.**
   `GapDischarge.hgap_of_pointwise` gets it at every `ℓ` from a pointwise gap `‖ζ i‖ ≤ q·R` alone,
   and `exists_radius_separating` builds the circle from a modulus gap with `R = (M+μ)/2`,
   `q = M/R`.  Neither mentions minimality: `hgap` is a product inequality over an arbitrary finite
   family and **cannot detect** which packet it is applied to, so any packet inside `q·R` discharges
   it.  This file's ground — that the clause "quantifies over *the selected root*" — was true of the
   phrase and not of the mathematics.  `PacketGap`'s route reaches the same content independently at
   `ℓ = 1`; `GapBridge.prod_le_mul_prod_update` and `hgap_one_eq_pointwise` prove the two agree
   there, adjoining `R` to the modulus family through `Function.update`.  The matching lemma is
   `prod_erase_le_mul_prod_erase`, not `prod_erase_lt_of_gap`, because the competitor here is the
   contour radius, which is **not** a root modulus.  At `ℓ ≥ 2` the erase form would need iterating
   over an `ℓ`-element difference while the pointwise route covers every `ℓ` in one step; checked
   equal at `ℓ = 2, 3`.

   What item 5 still carries is therefore **not** the gap ratio but `M < μ`, a modulus gap at rank
   `k` — i.e. membership of `Ω_k^fin`.  `PacketGap.switchingSetAt` is precisely the locus where it
   fails.  It is demonstrably not idle: the test pencil has a conjugate pair of equal modulus, so at
   rank 3 no separating radius exists and the first run failed there.

   **No single radius serves a whole compact parameter set, even where the gap holds at every
   point** — packet modulus `1+z` against remainder `2+z` on `z ∈ [0,1]` has `sup M = inf μ = 2`, so
   a separating `R` would need `R > 2` and `R < 2`, while one exists at each individual parameter.
   That is why `lem:app-subset-gap` covers `K` by finitely many `U_j` with their own `R_j`: the
   finite cover is structural, not an artifact of the write-up.  `exists_nhd_packet_gap_ratio` gives
   the *ratio* uniformly on a neighborhood and cannot be converted into one global radius.

   **`lem:app-subset-gap` is not part of this item**, and listing it here was an error.  Its
   provable content is already in the tree: the lower-bound clause \eqref{eq:app-denominator-lower}
   is `RootConvergence.exists_finite_cover_norm_ge` with
   `Approximants.eventually_half_le_norm_edreiHApprox` for the `c/2` clause along the approximants,
   and that same cover *is* the covering half.  What remains of it — that `|t| = R_j` separates the
   selected `k`-packet from every remaining root, and `|ζ|/R_j ≤ q_j` — quantifies over *the
   selected root*, so it is blocked on the packet-selection object, which is item 4's selection
   half.  It belongs there, not here.

   Two premises inside this item were checked rather than assumed, and both moved.  The
   holomorphy the derivative clause consumes is available in a **different shape** than a
   `DifferentiableOn` hypothesis suggests — the tree produces `AnalyticAt` pointwise
   (`Confluence.amplitude_prod_analyticAt`, `LevelSet.exists_branch_at`), bridged by
   `AnalyticOnNhd.differentiableOn` — and of its three inputs none was a theorem.  The roots one
   is now proved and was cheap: solving \eqref{eq:Hp} for `p` is *explicit*,
   `p = C(t)/(C(t)-A(t))`, so the root locus is the graph of a rational map and each root branch
   is one of its local inverses, reached by the same one-variable `analyticAt_localInverse` that
   `LevelSet` already uses, with no two-variable implicit function theorem
   (`ClusterDerivative.exists_root_branch`; simplicity of the root is exactly non-vanishing of the
   locus map's derivative, `deriv_rootParam_mul`).  Holomorphy of `𝒜_k` is now proved too:
   `AmplitudeBranch.analyticAt_amplitude_comp` gives \eqref{eq:Asubset} analytic in the parameter
   along any analytic choice of the `k` roots, and `exists_analyticAt_amplitude_of_simple`
   discharges that choice outright from the pencil where the selected roots are simple.  Two
   Mathlib shape-bridges were built for it: `analyticAt_symbolDeriv`, since Mathlib carries no
   analyticity lemma for a `deriv` defined the way `symbolDeriv` is, and
   `analyticAt_vandermondeProd_comp`.  The simple-locus restriction is mathematics rather than
   formalization, and is measured: at a collision parameter a single branch's increment scales
   like `√dp` — ratio ≈ 10 per two decades, against > 50 off the collision — so its difference
   quotient diverges and no analytic branch exists there.  Continuing *through* a collision is a
   statement about the packet's elementary symmetric functions rather than about any branch, and
   no theorem claims it.  Holomorphy of `𝒟_{n,k}` is proved too, and cheaply:
   `pencilDenom p d = 1 - p·h` is **affine in `p`** with the symbol coefficients `d` those of
   `f = A/C`, which is pencil-*independent*, and `h` has zero constant term, so the geometric
   series terminates degreewise and every Toeplitz entry is a polynomial in `p` — which is exactly
   what `Base/StaircaseFactor.staircasePoly` already is.  `MinorHolomorphy.differentiable_staircaseMinor`
   makes it entire, `analyticAt_staircaseMinor_family` gives the shape `ClusterDerivative` consumes,
   and `analyticAt_toeplitzMinor_of_coeff` transfers it to `det_staircase_eq_andreief`'s
   Taylor-coefficient form with the object identification carried as an **explicit hypothesis**,
   since those coefficients do depend on `p`.  The approximants change `d` to `d^{(N)}` and leave
   it `p`-independent, so the argument applies unchanged with no uniformity needed.

   **All three holomorphy hypotheses of `ClusterDerivative` are therefore discharged** — roots by
   `exists_root_branch`, amplitude by `analyticAt_amplitude_comp`, minor by
   `analyticAt_staircaseMinor` — and item 5's remainder is the mixed-term bound alone.

   Separately, the distinctness step of `prop:app-local-extraction` is available to the paper but
   not, in the same form, to this development, and the difference is one of representation rather
   than of mathematics.  The paper deforms by
   `∮_{|t|=r₀} = ∮_{|t|=R_j} - 2πi Σ_a Res_{t=ζ_a}`, so a term's residue variables are genuine
   **residues**: assigning two of them the same root evaluates both at `ζ_a`, where `Δ(t)²` has a
   double zero against simple poles, and the iterated residue is zero.  The printed reason is
   valid, and transfers verbatim from the all-residue term to the mixed one.  A *contour*
   formalization is in the other representation — a term is a torus integral, two variables
   assigned the same root lie on the same small circle at different points, and `Δ(t)²` is nonzero
   at essentially every point of it (measured: `min|Δ²| = 6.0e-3` off the diagonal).  The term
   still vanishes, but as an integral: `(1/2πi)²∯ = 1.5e-37` against `1.35` at distinct roots.  So
   the assembly must prove the integral vanishes and cannot cite `vandermondeProd_eq_zero_of_eq`.
   The step is load-bearing — at packet moduli `{1,10,10}` with `R = 11` a nonzero repeated-root
   mixed term would exceed the leading term by `>10⁶` at `n = 64`, making \eqref{eq:app-local-error}
   false — and a census over all `5³` selections at `k = 3` with a four-root packet has a term
   vanish exactly when its residue roots repeat, 52 of 125.  `verify_repeated_root_vanishing.py`
   keeps the two readings apart.
### The full Schoenberg--Edrei class

`Rigidity` proves `lem:pick-rigidity` and `RootCount` proves `lem:circular-rigidity` for the
finite-parameter symbol of \eqref{eq:fAC}; `PickEdrei` proves `thm:Pick-Edrei`'s converse and
its residue arithmetic in the same setting.  The paper states all three for the full
Schoenberg–Edrei class, where the products may be infinite and the summability of
`∑ mᵢ/xᵢ + ∑ nⱼ/yⱼ` is a *conclusion* rather than a hypothesis.

**All three now run at an infinite family, with the summability as a hypothesis.**
`PickInfinite.edreiProductInf_converse` and `exists_eqOn_edreiProductInf_of_pick` are
`thm:Pick-Edrei`'s two directions; `edreiRInf_im_pos` is `lem:pick-rigidity`'s Pick half in its
strict form; `eq_or_conj_of_norm_eq` is `lem:circular-rigidity`, with `eq_or_conj_of_eq` its
equal-value specialization.

What is **not** proved is the summability being a *conclusion* — that a Schoenberg–Edrei symbol
has such a family and that `∑ mᵢ/xᵢ + ∑ nⱼ/yⱼ` converges of its own accord.  That is the paper's
real content here, and every statement in `PickInfinite` takes it as given.

**Its elementary half is separated out and proved.**  `SchoenbergSum.one_add_sum_le_prod_one_add` is
`1 + ∑ αᵢ ≤ ∏(1 + αᵢ)` for nonnegative terms, so bounded partial products give bounded partial sums
and a nonnegative series with bounded partial sums converges
(`summable_of_bounded_prod_one_add`, and `summable_inv_of_bounded_prod` in the `xᵢ = 1/αᵢ`
coordinates).  The summability is therefore **not an extra hypothesis about the family**: it follows
from a bound on the symbol, and what remained of the direction was a growth estimate — that a
totally positive Toeplitz symbol is entire of exponential type with its zeros on the negative ray,
which is the Aissen–Schoenberg–Whitney–Edrei analysis.  **Its finite necessity is now proved**
(`finiteASW`, below), leaving Edrei's Theorem A, whose elementary stage is proved in `TheoremA` and
whose deep stage is named there as `OddPartLinear`.  The bound is
load-bearing rather than decorative: the constant family's products grow like `2ⁿ` and its sum
diverges.

**Both halves of that growth estimate are now framework objects, and what remains is neither of
them.**  `SchoenbergGrowth` carries the two.

*Zeros on the ray* is a limit statement and is proved.
`Shields.mem_of_tendstoLocallyUniformly_of_zeros_subset` is Hurwitz's theorem in the form that a
*closed* constraint on the zeros survives a locally uniform limit — built from
`Shields.eventually_exists_zero_of_tendstoUniformlyOn`, which reads Rouché one-sidedly through
`exists_factoredOn`, so no simplicity and no multiplicity hypothesis enters — and `mem_negRay_of_zero`
is its instance at `negRay = {z | Im z = 0 ∧ Re z ≤ 0}`, which is closed and is all the theorem asks
of it.  Mathlib has no Hurwitz theorem at `8e45b05`: every `Hurwitz` occurrence in the library is
Hurwitz *zeta*.

*Exponential type* is proved for the representation.  `hasExpType_edreiEntirePart` gives
`e^{γz}∏(1 + z/xᵢ)` type `|γ| + ε` for every `ε > 0` from the summability alone, the product
contributing nothing because it has *minimal* type (`Shields.exists_bound_of_minimalType`).  Composed
with Jensen's inequality — `Shields.HasExpType.sum_divisor_le`, over Mathlib's
`AnalyticOnNhd.sum_divisor_le`, which the pinned revision **does** carry, in
`Analysis/Complex/JensenFormula.lean` — that bounds the zero count in `|z| ≤ r` by
`(log A + 2cr - log|f(0)|)/log 2`, so `n(r) = O(r)`, and `o(r)` for the canonical product alone.
Mathlib defines no predicate for exponential type and carries no Hadamard factorization
(`Analysis/Complex/Hadamard.lean` is the three-lines theorem), and neither is in flight: an open-PR
search by statement shape as well as by name returns nothing.

**The presentation itself is now constructed, not hypothesized.**  `IsNegRayLimit` is the class of
locally uniform limits of polynomials with roots on the closed negative ray, and
`isNegRayLimit_edreiEntirePart` puts **every** Edrei entire factor `e^{γz}∏(1 + z/xᵢ)` in it, with
infinitely many zeros allowed.  Three steps: `e^{γz}` is there by the Euler approximants
`(1 + γz/n)^n`, whose only root is `-n/γ` (`Shields.exists_tendstoLocallyUniformly_exp` records the
root, which `IsRealRooted` drops); multiplying by a polynomial with roots on the ray stays in the
class, the fixed factor being bounded on each compact set; and the class is closed under locally
uniform limits by the diagonal choice, which carries the partial products of the canonical product to
their limit.  So `mem_negRay_of_edreiEntirePart_eq_zero` concludes that the zeros lie on the ray with
**no hypothesis about presentations at all** — only the summability.  The diagonal argument is shared
rather than duplicated: `Shields.exists_poly_tendstoLocallyUniformly_of_tendstoLocallyUniformly` is
the Laguerre--Pólya closure lemma generalized to an arbitrary predicate on the approximants, and the
real-rooted class is now a corollary of it.

`PFSymbol` works from the other end, from total positivity with no presentation assumed, and gets two
things.  *Regularity*: the minors give `d ≥ 0`, log-concavity, no internal zeros, `d_{n+1} ≤ d_1 d_n`
and `d_n ≤ d_1^n`, so the symbol is analytic on `|z| < 1/d_1` and entire once the ratios beat every
bound — the first clause of their Theorem 1.  *The reciprocal*: `IsPF.reciprocal` is their Lemma 1,
from their Lemma 2 (`Shields.minorsNonneg_sigmaConj_inv`, already in the shared library) plus the
facts that a triangular Toeplitz matrix has determinant `1`, a Toeplitz inverse, and a Toeplitz
checkerboard conjugate.

**What remained was exactly the classification**: that a totally positive symbol *is* of the Edrei
form.  That is Aissen--Schoenberg--Whitney's Theorem 1 followed by Edrei's Theorem A — their
Theorem 1 gives a general entire `g` in the exponential and Edrei reduces `e^{g}` to `e^{γz}`.  The
finite necessity behind their Theorem 1 is proved below.  **Edrei's reduction is now proved apart
from one named input**, in `TheoremA`.

Edrei's proof splits `g` into its odd part `σ` and its even part `ε`.  Killing `ε` is elementary and
is proved: both `exp(g z)` and `exp(-g(-z))` have nonnegative coefficients — the second by
Aissen--Schoenberg--Whitney's Lemma 1 — so each attains its maximum modulus on `|z| = r` at `z = r`,
their product there is `exp(2σ(r))`, and each factor is at least `1`, so `Re g(z) ≤ 2σ(‖z‖)`.  Once
`σ` is linear that majorant is linear, and `Shields.eq_deriv_mul_of_re_le` reads a linear majorant on
the real part of an entire function vanishing at the origin as linearity — Mathlib's
Borel--Carathéodory theorem globalized by the single radius `R = 2‖z‖ + 1`, then Liouville on the
difference quotient.  `γ ≥ 0` comes from the same majorant at `z = -1`.

The other coefficient sequence is **supplied, not assumed**.  `isCoeffOf_recipSeq` proves that the
coefficients of `1/D(-z)` — the ones Aissen--Schoenberg--Whitney's Lemma 1 makes a Pólya-frequency
sequence — really expand `1/f(-z)` at every point of the plane.  The formal side gives the expansion
near the origin, from the geometric bound `e_n ≤ e_1^n` and one Cauchy product against
`convCoeff_neg_invCoeff`; zero-freeness of `f` carries it outward, through the new shared statement
`Shields.hasSum_of_entire_of_hasSum_ball` — a power series representing an entire function near the
origin represents it everywhere.  So `TheoremA` takes `IsPF d` and nothing else about the
coefficients.

Making `σ` linear is the deep half and is **not** proved.  It is `OddPartLinear`, and it is assumed
nowhere else.  Edrei and Karlin both get it from a theorem of Nevanlinna — an entire function
omitting `0` whose `(-1)`-points have exponent of convergence at most `ρ` has order at most `ρ` —
applied at `ρ = 2`, where the `(-1)`-points of `exp(g(z) - g(-z))` are the zeros of the even-index
symbol pulled back through `z²` (`IsPF.evenSub`) and the Schoenberg--Edrei sum bounds their exponent.
That is a corollary of the **second** main theorem of value distribution.  Mathlib at `8e45b05`
carries the *first* main theorem, Cartan's identity, and the characteristic, proximity and counting
functions, and no second main theorem.  **The second main theorem turns out not to be needed**: for a
function that omits a value the order bound follows from the first main theorem and a counting
estimate, and `Shields.oddPart_eq_of_summable` closes the analytic half outright.  An earlier note
here said an open-PR search returned nothing; that was a false negative from searching the title and
body for "Nevanlinna" alone --- ten in-flight pull requests were found by statement shape and are
vendored under `_lean_shared/Vendor/`.  `scripts/check_theorem_a.py` measures
that the `(-1)`-points of `exp(2σ)` for a polynomial `σ` of degree `d` have exponent of convergence
exactly `d`, so "order at most `2`" says `d ≤ 2` and no less.

The same script measures why the deep half cannot be replaced by a finite minor certificate:
`exp(z + cz³)` is caught by an explicit negative Toeplitz minor for `c ≥ 1/20` and by **no** minor of
size `≤ 3` in a `21×21` window at `c = 1/100`, and log-concavity alone catches only `c ≥ 1/12`.  That
is the unbounded detection depth already measured on polynomial symbols.

**The first half of the finite case is now proved, and the remainder is one inequality.**  `PFRoot`
proves that a totally positive *polynomial* symbol has a real negative root — the step the classical
proof takes through Pringsheim's theorem on power series with nonnegative coefficients.  It needs no
Pringsheim and no complex analysis.  Writing `h` for the coefficients of `1/P(-x)`, which
`IsPF.reciprocal` makes a Pólya-frequency sequence: the ratios `h_{k+1}/h_k` are antitone with
infimum `L`, so `h_k ≥ L^k`; the Cauchy product gives `P(-x)·∑h_kx^k = 1` where the series converges;
and `h_k ≥ L^k` gives `∑h_kx^k ≥ 1/(1-Lx)`, hence the **squeeze**

```
0 < P(-x) ≤ 1 - Lx      on [0, 1/L)
```

whose two ends close at `x = 1/L`, so `P(-1/L) = 0`.  `L > 0` is forced: otherwise the squeeze bounds
`|P(-x)|` by `1` on the whole positive axis, which a nonconstant polynomial does not obey.  The bound
is tight — at `P = 1 + az` it is the identity `P(-x) = 1 - ax`.

**Degree two is now discharged outright**, and the classification is a named proposition.
`finiteASW_of_natDegree_le_two` is the whole finite Aissen--Schoenberg--Whitney necessity at degree
two: the real root forces the discriminant, `b² - 4c = (2cx₀ - b)²`, and then `2cz + b` squares to a
nonnegative real for every root `z`, hence is real, hence so is `z`.  `FiniteASW` names the general
statement and `isNegRayLimit_of_finiteASW` wires it to the ray conclusion; `finiteASW` below
discharges it in general, so both the degree-two instance and the wiring are now special cases
rather than the state of the art.

**Reversal preserves total positivity** (`IsPF.reverse`), which gives a second real negative root at
the other end of the modulus scale (`eval_neg_ratioInf_rev`).  The proof is an index identity, not a
determinant identity: the reversed window's `(i,j)` entry is `(d_N)⁻¹` times the original's
`(j + N, i)` entry, and the lower-triangular zeros and the vanishing past `N` match on the nose.  This
is the complementation identity `s_{(k^{N-1})}(α) = (∏α)^k h_k(1/α)` made elementary.

What the induction on the degree would need next is that the peeled sequence `h'_k = h_k - L h_{k-1}`
is log-concave again, and **that expands exactly** as

```
A - L·B + L²·C ≥ 0,   A = h_{k+1}² - h_k h_{k+2},
                      B = h_k h_{k+1} - h_{k-1} h_{k+2},   (rows two apart)
                      C = h_k² - h_{k-1} h_{k+1}
```

in three minors that total positivity already makes nonnegative.  The middle sign is wrong, and the
inequality is not a consequence of `A, B, C ≥ 0`: for `∏(1+az)` with `a = (3,1)` the quadratic
`Cx² - Bx + A` is `3(x-1)(x-3)`, zero at `x = L = 3` and `-3` at `x = 2`.  So it holds *at* `L` and
fails just below it.

**That inequality is not a smaller target — it is equivalent to the theorem**, and two routes to it
are now refuted by measurement.  In the three consecutive ratios `a ≥ b ≥ c ≥ L` it reads
`ab(b-c) - Lb(a-c) + L²(a-b) ≥ 0`, an identity equal to `a(b-c)²` at `L = c`; but at `(a,b,c) =
(3,2,2)` with `L = 3/2` — an ordering an antitone ratio sequence permits — it is `-3/4`.  So
log-concavity cannot imply it.  And the band-minor route reaches too weak a conclusion: its
log-concavity input is free (one Desnanot--Jacobi identity gives
`(g^{(r)}_k)² = g^{(r)}_{k+1}g^{(r)}_{k-1} + g^{(r-1)}_kg^{(r+1)}_k`, hence log-concavity in both the
size and the shift), but what it concludes — that for each `r` some maximal-modulus `r`-subset
product of the reciprocal roots is real positive — is satisfied by `{m, me^{iθ}, me^{-iθ}}`, whose
maximal products `m`, `m²`, `m³` are all real positive while the multiset is not real.

**The finite Aissen--Schoenberg--Whitney necessity is now proved** (`finiteASW`), sorry-free and on
the ambient axioms, so `isNegRayLimit_of_isFinitePFPoly` carries a locally uniform limit of finite
Pólya-frequency symbols to the ray with no hypothesis left over.  The route is Karlin's --- *Total
Positivity*, Ch. 8 § 3 --- but not his construction, and it needs neither the peel nor Whitney's
reduction.

The primitive is **Schoenberg's variation-diminishing property**, `S⁻(Ax) ≤ S⁻(x)` for a totally
nonnegative `A`, now in the shared library as `Shields.altIndices_mulVec_le` and
`Shields.signChanges_mulVec_le`.  Its proof here uses **neither a density theorem nor rank theory**.
The classical argument perturbs `A` to a strictly totally positive matrix, which is Whitney's
reduction theorem and has no upstream work; instead the degenerate case is consumed.  Reduce the
acting vector to a strictly alternating one by the block factorization `x = Wv`, where `W` places
`|x_j|` in the column indexed by the number of sign changes before `j` — `W` has at most one nonzero
per row, so its minors are `0` or `1`, and `AW` inherits nonnegative minors by Cauchy--Binet.  Then
induct on the number of columns: augmenting the `(p+1)×p` restriction with its own image gives a
singular square matrix whose Laplace expansion along the appended column is an alternating sum of
maximal minors against a strictly alternating vector, so **every term is nonnegative and the sum is
zero**, killing every maximal minor.  Cauchy--Binet then reads `det(CᵀC)` as the sum of the squares
of those minors, so the columns are dependent, one is deleted, and the image is unchanged.

Karlin's own proof is stated for `PF_r` and buys the sector `|arg z| < rπ/(m+r-1)` from an
overlapping-block matrix whose total positivity needs a Laplace expansion on the overlap.  With
total positivity of *all* orders in hand that construction is unnecessary: rows `m, …, N` of the
plain Toeplitz band annihilate the kernel vector exactly, with no boundary rows to repair
(`bandMat`, `bandMat_mulVec_eq_zero`), and letting `N → ∞` gives `ψ ≥ π` in one step rather than a
sequence of sectors.  The rest is bookkeeping: the band's square block on its first `R` columns is
triangular with determinant `d_m^R`, hence invertible, so an alternating target has a preimage
(`det_bandBlock`, `exists_bandMat_preimage`); the kernel vector `Im(e^{iφ}β^j) = ‖β‖^j sin(jψ+φ)`
has no zero entry once `φ` avoids finitely many bad phases in `(0,π)` (`exists_phase`), so a small
perturbation does not move a single sign; and the sign count of that sequence is the terminal value
of `⌊(jψ+φ)/π⌋` (`jumpCount_sineSeq_le`).  Variation diminution then forces `N - m ≤ Nψ/π + 1` for
every `N`, which fails for large `N` exactly when `ψ < π`.

The phase is what removes the delicate step.  Karlin's `ρ^j sin(jθ)` vanishes at every `j` with
`jθ ∈ πℤ`, and he has to argue those zeros are nodal so the perturbation costs at most two sign
changes; shifting the phase makes every entry nonzero and the count exact.  `check_variation_diminution.py`
measures the whole mechanism: the parity `sign(sin t) = (-1)^{⌊t/π⌋}`, the alternating-sum identity,
the core bound on matrices with positive maximal minors, variation diminution on 250 totally
nonnegative matrices of which 129 are singular, the band matrix's kernel and triangular block, and
the final chain in exact rational arithmetic.  It also measures **why the argument has to range over
every window size**: `1 + 5z + 9z²` has nonreal roots, yet every Toeplitz minor of size at most `4`
is nonnegative in a `10×10` window and the first negative one has size `5`, value `-160`.  A
bounded-depth minor test would have called it totally positive, which is the same obstruction
`check_pf_minors_and_gap.py` records from the other side.

The theorem has teeth in both directions.  `isPF_rootProdCoeff` inhabits the hypothesis at every
degree, so the statement is not empty; and `not_isFinitePFPoly_one_add_X_pow_three` runs it backwards
at `1 + z^3`, whose zero `e^{iπ/3}` is nonreal, refuting total positivity of that coefficient
sequence — so the conclusion is not satisfied by default either.  Edrei's Theorem A remains
separate.

Two cheap routes to it are measured and refuted, in `check_pf_minors_and_gap.py`.  **The `2×2` minors
and the complete-homogeneous family are both blind**: `(1+z)^3(1+z+z²)`, `(1+10z)^3(1+z+z²)` and
`(1+2z)^5(1+z+z²)` are log-concave *and* have every coefficient of `1/f(-z)` nonnegative, while their
quadratic factor has the nonreal roots `(-1 ± i√3)/2`.  What detects the pair is a deeper minor — the
shift-2 size-6 minor `-5`, the shift-4 size-3 minor `-9.3×10⁸`, the shift-5 size-6 minor `-1.34×10⁹` —
and the depth is not bounded by the degree: for `(1+z)^8(1+z+z²)`, where the real root sits at the
pair's own modulus, no minor of shift `≤ 8` and size `≤ 8` is negative at all.  So a proof cannot be
assembled from the minors this development proves things from.  And **the Taylor sections are the
wrong approximating family**: `1 + z + z²/2` has discriminant `-1`, and the degree-4 section of `exp`
already fails a Toeplitz minor at `-1/576`, while `(1 + z/n)^n` has its only root at `-n`.  The
approximants in the presentation must be the Euler ones, which is what the construction above uses.
`edreiRInf_im_pos`, on it by `exists_deriv_edreiRInf_real_pos`, which is \eqref{eq:Rprime} — a
statement `edreiRInf_im` cannot make, since on the axis its left side is `0`.  Two further clauses
stay finite and are not claimed: `thm:Pick-Edrei`'s residue arithmetic, and `lem:pick-rigidity`'s
nondegeneracy `f''(τ) ≠ 0`, which `Rigidity` reads off `PickEdrei.edreiProduct`.

The forward half of `thm:Pick-Edrei` used to carry the Nevanlinna canonical representation as
the `hrepr` field of `AtomicPickData`.  It no longer does: `PickRepresentation` **proves** it,
and `eqOn_edreiProduct_of_pick` is the forward direction with the exponent `γ` produced rather
than assumed.  What is assumed of `f` is structural — holomorphic and nonvanishing off its
listed zeros and poles, `f(0) = 1`, and `R = -z f'/f` meromorphic on `ℂ` with exactly those
simple poles — together with reality on the axis and the Pick property itself.

The classical route is Donoghue Ch. II Thm. I followed by the reflection lemma (Ch. II, Lem. 2),
and Mathlib still has neither: no Pick or Nevanlinna class, and no Herglotz *representation* —
it carries `herglotzRieszKernel` for the disc, the kernel and not the representation — with
nothing in flight.  Neither is used.  `Shields.eq_affine_add_principalParts_of_pick` needs only
that `Im E · Im z` be bounded **below** once the principal parts are subtracted, and a real pole
supplies a bounded defect, `|λ - z| ≥ |Im z|` forcing `c (Im z)²/|λ - z|² ≤ c`.  So the entire
part is never shown to be a Pick function, only to be one up to `Σ cᵢ` — which is exactly what
the reflection lemma exists to supply, and why it drops out.

Stieltjes inversion was never among the absences either: it is proved here
(`PotentialTheory.tendsto_integral_poissonExtension_mul`), giving the uniqueness half of a
half-plane Herglotz representation.  The `Nevanlinna` hits in the library are
value-distribution theory, a different object under the same name.

**The finiteness above is no longer analytic.**
`Shields.eq_affine_add_regularizedParts_of_pick` proves the same representation at an **infinite**
pole family, assuming only `Σ cᵢ/λᵢ² < ∞` — the integrability condition of the classical
representation, transported to the poles — with the series taken in its regularized form
`cᵢ(1/(λᵢ - u) - 1/λᵢ)`, the only form that converges there.  Two things carry it: the sharp
identity `λ²(Im z)² ≤ ‖z‖²|λ - z|²`, which buys *quadratic* control of the defect where a finite
family gave a constant one, and `Shields.nonneg_slope_of_pick`, which recovers the slope's sign
from `Im R(it) ≥ 0` as `t → ∞` once the quadratic slack has spent it.  What keeps
`PickRepresentation` finite is that `edreiProduct` is indexed by `Fin a`/`Fin b`: a construction,
not a missing theorem.

**Half of that construction is now built.**  `PickInfinite` carries \eqref{eq:PickR} at an
infinite family — `edreiRInf`, converging off the poles under `∑ mᵢ/|xᵢ| < ∞`,
vanishing at the origin, and with `Im R = Im z · R'` for the weight of \eqref{eq:Rprime}, hence a
Pick function on the closed upper half-plane.  Two things make it short.  The pole family is the
zero family **reflected** — `n z/(z + y) = -(n z/((-y) - z))` — so one summand definition and one
imaginary-part lemma serve both, and that lemma is `im_mul_div_sub`, the same one the finite
`im_edreiR` uses: the infinite family changes the summation, not the summand.  And **no
regularization is needed**: `z/(xᵢ - z)` is asymptotically `z/xᵢ`, so the Schoenberg–Edrei sum is
exactly the convergence hypothesis.  The regularized form `cᵢ(1/(λᵢ - u) - 1/λᵢ)` that
`Shields.eq_affine_add_regularizedParts_of_pick` needs is not a rival coordinate system: the
paper's summand **is** it.  `pickTerm_eq_regularized` is the identity
`m z/(x - z) = (m x)(1/(x - z) - 1/x)`, so the constant `-c/λ` sits inside the summand rather than
beside it, with weight `c = m x` — the same `atomWeight` the finite `PickRepresentation` uses.
What genuinely diverges is the **un**regularized `c/(λ - u)`, whose terms tend to `c/λ = m`.  An
earlier version of this paragraph read the contrast as being between the paper's coordinates and
the regularized ones; it is between regularized and unregularized, and the paper's are the
former.

`|xᵢ| → ∞` is not assumed and is not needed: the multiplicities are natural numbers, so wherever
`mᵢ ≥ 1` the summand dominates `1/|xᵢ|` and convergence forces `1/|xᵢ| → 0` there, while `mᵢ = 0`
zeroes the term outright.  What cannot be dropped is `xᵢ ≠ 0` — at `xᵢ = 0` the quotient
`mᵢ/|xᵢ|` is `0` by Lean's division convention while the term is the constant `-mᵢ`, so the
hypothesis would be met by a series that diverges.  That is a defect the statement *would* have
had, caught by asking what the convention does at the excluded point rather than by a build error.

**And the link from the series to a product is built — mostly by Mathlib, which is worth stating
plainly because the uniform version here was written before the library was searched.**  Mathlib
carries `Complex.logDeriv_tendsto`, the pointwise passage of a logarithmic derivative to a locally
uniform limit, and `logDeriv_tprod_eq_tsum`, the pointwise identity for an infinite product.  That
identity is what `PickInfinite` should consume, and what meets it is one computation per factor
shape: `PickEdrei.neg_mul_logDeriv_zeroFactor` gives `-z·(g'/g)(z) = m z/(x - z)` for
`g(w) = (1 - w/x)^m`, and `neg_mul_logDeriv_poleFactor` gives `n z/(z + y)` for
`(1 + w/y)^{-n}` — the same computation twice, the two factor shapes differing only in the sign of
the reciprocal of the point.

`LogDerivLimit` adds the *locally uniform* upgrade, which Mathlib does not have and which is a
different argument: `logDeriv_tendsto` divides two pointwise limits, whereas a uniform quotient
needs the denominator bounded below on each compact set.  Non-vanishing is assumed of the *limit*
only, the approximants inheriting it — Hurwitz's theorem in the one form this needs, derived inside
`EdgeUniform.tendstoUniformlyOn_div` rather than assumed.

**And the product is built too.**  What was left between `edreiRInf` and an infinite factorization
was the product's own convergence, and `Shields.Analysis.Complex.CanonicalProduct` already had it —
including `logDeriv_canonicalProduct`, `F'/F = -∑(aₙ - z)⁻¹`, which is one multiplication from the
`eq:PickR` summands.  `PickEdrei.edreiProductInf` is `eq:Pick-factorization` with the zeros and
poles listed **with multiplicity**, so every exponent is `1` and the pole product is the canonical
product at the reflected points; `edreiProductInf_zero` is `f(0) = 1` with no summability at all,
every factor being `1` at the origin; and `neg_mul_logDeriv_edreiProductInf` is
`-z f'/f = edreiRInf` exactly, so `im_neg_mul_logDeriv_edreiProductInf_nonneg` is the whole chain
in one statement: `R` is a Pick function for an infinite Schoenberg–Edrei factorization.  The two summability hypotheses are the same object in two
spellings — `Summable ‖xᵢ‖⁻¹` here and `Summable (mᵢ/|xᵢ|)` in `summable_pickTerm` — the
multiplicities having moved from the coefficients into the repetitions of the list.  The witness is
`xᵢ = yᵢ = 2ⁱ` at `z = i`, where summability and pole-avoidance both hold, which they need not.

**The converse direction is now restated there.**  `edreiProductInf_converse` bundles the three
clauses `PickEdrei` proves at `Fin a`/`Fin b` — `edreiProduct_zero`, `edreiProduct_conj`,
`mapsUpper_edreiProduct` — for the infinite factorization, the third read through `R` rather than
through `MapsUpper` since `R` is where the series lives.  Reality is a two-line consequence of
conjugation being a continuous ring homomorphism, which passes through the product, each factor
being fixed at a real point.

**The forward direction's analytic step now runs there too.**
`exists_affine_entirePart_of_pick_inf` applies `Shields.eq_affine_add_regularizedParts_of_pick` at
`c = atomWeightInf`, `λ = atomPointInf`, and what makes it applicable is that the paper's summands
already are the regularized partial fractions — the integrability condition `∑ cₖ/λₖ²` *is* the
Schoenberg–Edrei sum, not a second hypothesis.  `split_edreiRInf` witnesses the bundle, exactly as
`PickRepresentation.split_edreiProduct` does at `Fin a`/`Fin b`: `edreiRInf`'s own split has
entire part `γz`, so nothing there is vacuous and the entire part the theorem produces is the
right one.

**And the recovery runs there too.**  `eqOn_edreiProductInf_of_neg_mul_logDeriv` is
`thm:Pick-Edrei`'s last step at an infinite family: a normalized nonvanishing holomorphic `f` on a
preconnected open set avoiding the atoms, whose `-z f'/f` is `edreiRInf`, *is* `edreiProductInf`
there.  Underneath it is `eqOn_of_neg_mul_logDeriv_eq`, which is not Edrei-specific: Mathlib's
`logDeriv_eqOn_iff` supplies the constant, `f(0) = g(0)` pins it to `1`, and the factor `-z` — which
cancels off the origin and says nothing at it — need say nothing, because both logarithmic
derivatives are analytic and agreement on a punctured neighborhood forces agreement at the
puncture.

So the forward direction's two analytic steps, the representation and the recovery, are both
available at an infinite family.  What is **not** assembled is the step between them in the
finite proof — `PickRepresentation.exists_atomicPickData_of_pick`, which reads the pole data and
the constant `Σⱼnⱼ - Σᵢmᵢ` off `R` and packages them — and the two rigidity lemmas, which read `R`
off `PickEdrei.edreiProduct`.  Both are bookkeeping over a `Fintype` index, and neither is an
analytic gap.  What `PickInfinite`
does not contain, and does not claim, is that a Schoenberg–Edrei symbol *has* such a family with
such a sum — that is the direction the theorem proves.

### Conditional on `IsNegRayLimit`: the Newton ladder

`LaguerreOrigin` proves the first three rungs of the Schoenberg--Edrei ladder --- for a locally
uniform limit of polynomials with roots on the closed negative ray, normalized at the origin, and
over **every finite set of zeros**:

* `k = 1`, already in the tree: `Σ‖xᵢ‖⁻¹ ≤ a₁`.
* `k = 2`: `Σ‖xᵢ‖⁻² ≤ a₁² - 2a₀a₂` (`sum_inv_norm_sq_le_laguerre_of_isNegRayLimit`).
* `k = 3`: `Σ‖xᵢ‖⁻³ ≤ a₁³ - 3a₀a₁a₂ + 3a₀²a₃` (`sum_inv_norm_cube_le_newtonThree_of_isNegRayLimit`).

No representation and no summability is assumed; the power sum is a *conclusion*.  The `S = ∅`
case is the Laguerre inequality itself (`laguerre_nonneg_of_isNegRayLimit`,
`laguerre_nonneg_of_isFinitePFPolyLimit`), so the ladder subsumes the target and says what the
slack is for.

**`IsNegRayLimit` is load-bearing in the conclusion, not only in the proof.**  A nonnegative head
does not give the bound: on `(1+z)^N(1+bz+z²)` with `b² < 4` the conjugate pair has modulus
exactly `1`, so `Σ‖x‖⁻ᵏ = N + 2` at every `k` while the head `N + b² - 2` stays positive, and the
bound fails at 72 of the tested rungs.  The rungs that survive there are exactly those with
`Re(tᵏ) ≥ 0`.

**The polynomial half is uniform in `k`**; the analytic half is not.  With
`_lean_shared/…/NewtonMultiset.lean` the recursion holds at every `k`, bridged by
`psum_neg_inv_roots_eq_ofReal` and `esymm_neg_inv_roots_eq_coeff`, and rungs 2 and 3 are its
`k = 2, 3` cases unwound.  What remains is the shift estimate at general `k` (constant `c = k`,
measured sharp) and the disc/ε argument parameterized by `k`.  Nothing further is needed from
Mathlib.

**The odd rungs from `IsPF` alone are open and un-obstructed, but not cheap.**  No `N₃` violator
exists and none can — passing every minor places a symbol in the Edrei class, where
`N₃ = Σα³ + Σβ³ ≥ 0` — yet `N₃ ≥ 0` is not finitely certifiable: perturbing `a₃` downward from
`exp` by `δ` puts the first negative minor at size 2, 3, 4, 6 for `δ = 10⁻¹…10⁻⁴` and past 7 by
`10⁻⁵`, so the depth diverges as the margin shrinks.  Any proof must consume infinitely many
minors in an essential limiting way.

### Results with no Lean counterpart

One: `q:rank-order`, which is the paper's own open problem rather than a gap.  Every other
numbered result in the paper is named in the development.

**Named is not proved**, and the distinction is the whole content of the list above.  A result
is *named* when some declaration states it or consumes it; it is *proved* when no hypothesis in
that declaration's type is one of the paper's own assertions.  Read at the level of individual
displayed equations rather than of numbered results, the conditional surface is wider than the
numbered-result census suggests: the analytic spine — `thm:cluster`, `thm:app-cluster`,
`prop:app-L1`, and everything that reads a density or a transform off them — is carried by typed
hypotheses throughout.  Each module's docstring says so at the point of use; items 1 and 5 above are where that surface is recorded in aggregate.  The unnumbered assertions the
paper makes in running prose are covered on the same terms, and the ones that were not are
item 4.

All absence verdicts are against Mathlib at commit
`8e45b0548034eeda677a64e1e0b07837390835b6`.  One unmerged PR is vendored:
`_lean_shared/Vendor/MathlibPR/PR40473/CauchyBinet.lean`, upstream's Cauchy–Binet file copied whole with
its copyright, author and license preserved.

## Verification

`EdreiClass/AxiomCheck.lean` pins the `#print axioms` footprint of **325 headline results**
with `#guard_msgs`, grouped by the paper section each discharges, and seventy-seven further
modules pin their own at the end of their files — **712** guards over **687** results the
central file does not carry, the largest collections being `PadeTable` 66,
`SchoenbergSumBound` 48 and `SchoenbergSumPole` 44, and the list falling away through double
and single figures to a tail of modules carrying two.  **1037** guards over **1012** distinct
results in all, the gap between them being the results a module and `AxiomCheck` both pin.
1032 report the ambient `[propext, Classical.choice, Quot.sound]`; five —
`pencilDual_index_ge`, `toeplitz_rev_eq_transpose`, `pencilWindow_apply`,
`candMatrix_eq_hookMatrix`, `denom_lt_of_terminal_lt` — report the shorter
`[propext, Quot.sound]`, their proofs needing no choice.  Pinning the
*actual* footprint rather than the ambient one is the point of the guard.  No other axiom name
occurs in any guard: `sorryAx` appears nowhere, and the development declares no axiom of its own.

The guards are a regression test, not documentation.  That was checked negatively: replacing
the proof of `det_dvd_pow_of_forall_dvd` by `sorry` makes the footprint report `sorryAx`,
`#guard_msgs` reports a mismatch, and `lake build` exits 1.

`scripts/check_lean_guard_census.py` derives every count above from the module sources and
asserts it, taking the census over the transitive closure of imports from `EdreiClass.lean`
rather than over a listing of the directory — the `lean_lib` glob compiles a file the root
does not import, so the two sets are not the same question.  What `lake build` checks is that
the pins are true; what the script checks is that this census of them is accurate, which is
the half that drifts.  A guard added or removed without the paragraph following it therefore
fails `scripts/run_all.sh` rather than going unnoticed.

## License

MIT — see `LICENSE.txt` in this directory. This directory is also subject to
the patent and trademark terms in the LICENSE.txt at the root of the
repository.
