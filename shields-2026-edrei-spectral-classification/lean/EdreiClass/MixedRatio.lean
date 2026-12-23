import EdreiClass.AmplitudeBranch
import EdreiClass.MixedBound

/-!
# `eq:app-local-error`: a mixed term against the all-residue term

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A
(`prop:app-local-extraction`, `eq:app-local-error`, `eq:app-gap-ratio`).

`MixedBound.norm_torusIntegral_andreief_le` bounds a mixed contour–residue term by `(k!)²`
times a product of per-variable bounds.  This module turns that into the *relative* estimate
`eq:app-local-error` states: a term leaving `ℓ ≥ 1` variables on the outer contour is smaller
than the all-residue term by `q^{ℓ(n+k)}`.

The route is the one the proof of `prop:app-local-extraction` takes, and it is arithmetic once
the factors are in the right shape.  Every one-variable factor splits as

  (an `n`-free constant) · (its own base)^m,   `m = -n-k`,

because the exponent a variable carries is `σ(a) + τ(a) < 2k`, which does not involve `n`:
`norm_factor_outer_le_split` on the outer contour, `norm_factor_inner_le_split` on a small
circle, both resting on `pow_le_max_one`.  **That last lemma is where the case split
lives**: `x^j` for `0 ≤ j ≤ J` is bounded by `max 1 (x^J)` whether `x` exceeds `1` or not, and
assuming either side would be wrong for the other.  The product over the `k` variables then
collapses by `Finset.prod_zpow` to `(∏ K_a) · (∏ x_a)^m` with **no split along the selection
needed** — the common exponent `m` does that work.

The all-residue term needs no lower bound by compactness: `norm_rootTerm_eq` computes its
modulus **exactly**, as an `n`-free constant times `(∏_ν ‖ζ_{v(ν)}‖)^m`.  Comparing the two is
then a single inequality between the two bases, which is `eq:app-gap-ratio`.

**The gap ratio is carried as a typed hypothesis.**  `hgap : ∏ ν, ‖ζ (v ν)‖ ≤ q ^ ℓ * ∏ a, x a`
is `eq:app-gap-ratio` in the form the comparison consumes, and it is what
`lem:app-subset-gap` clause (2) supplies.  Discharging it needs the modulus-minimal packet, so
it stays a hypothesis here and no theorem below claims otherwise.

`scripts/verify_lean_mixed_ratio.py` checks the factor split on both sides of `x = 1`, the
exact modulus of the all-residue term, the ratio bound at several ranks and orders, and that
the estimate genuinely fails when the gap hypothesis is dropped.

Sorry-free.
-/

open scoped Real BigOperators
open Set Filter Topology MeasureTheory Complex

namespace EdreiClass.MixedRatio

open EdreiClass.ResidueEval EdreiClass.MixedTerm EdreiClass.MixedBound

/-! ## The exponent range, on both sides of `x = 1` -/

/-- **The `n`-free part of a factor is bounded over the exponent range.**  For `0 ≤ j ≤ J` the
value `x^j` is at most `max 1 (x^J)`, and the two cases are genuinely different: for `x ≥ 1`
the maximum sits at `j = J`, for `x ≤ 1` at `j = 0`.  Assuming either alone would be false for
the other. -/
theorem pow_le_max_one {x : ℝ} (hx : 0 ≤ x) {J j : ℕ} (hj : j ≤ J) :
    x ^ j ≤ max 1 (x ^ J) := by
  rcases le_total 1 x with h1 | h1
  · exact le_max_of_le_right (pow_le_pow_right₀ h1 hj)
  · exact le_max_of_le_left (pow_le_one₀ hx h1)

/-! ## Each one-variable factor, split as constant times base to the `m` -/

/-- **The outer factor, split.**  On `|t| = R` the one-variable factor is at most an `n`-free
constant times `R^m`. -/
theorem norm_factor_outer_le_split {p : ℂ} {A C : Polynomial ℂ} {R M : ℝ} {m : ℤ}
    (J j : ℕ) (hj : j ≤ J) (hR : 0 < R)
    (hM : ∀ z : ℂ, ‖z‖ = R → ‖pencilSymbol p A C z‖ ≤ M) (hM0 : 0 ≤ M) :
    ‖∮ z in C((0 : ℂ), R), kernelFactor p A C j m z‖
      ≤ (2 * π * R * max 1 (R ^ J) * M) * R ^ m := by
  refine (norm_circleIntegral_factor_outer j m hR hM).trans ?_
  have hsplit : R ^ ((j : ℤ) + m) = R ^ j * R ^ m := by
    rw [zpow_add₀ hR.ne', zpow_natCast]
  rw [hsplit]
  have hjb := pow_le_max_one hR.le hj
  have hzm : (0 : ℝ) < R ^ m := zpow_pos hR m
  calc 2 * π * R * (R ^ j * R ^ m * M)
      = (2 * π * R * M) * R ^ j * R ^ m := by ring
    _ ≤ (2 * π * R * M) * max 1 (R ^ J) * R ^ m := by
        have hc : (0 : ℝ) ≤ 2 * π * R * M := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjb hc) hzm.le
    _ = (2 * π * R * max 1 (R ^ J) * M) * R ^ m := by ring

/-- **The inner factor, split.**  On a small circle about an isolated simple root the
one-variable factor is *exactly* a residue, whose modulus is an `n`-free constant times
`‖ζ‖^m`. -/
theorem norm_factor_inner_le_split {p : ℂ} {A C : Polynomial ℂ} {ζ : ℂ} {ε δ : ℝ} {m : ℤ}
    (J j : ℕ) (hj : j ≤ J) (hε : 0 < ε) (hεδ : ε < δ) (hζ0 : ζ ≠ 0)
    (hroot : (hpPoly p A C).eval ζ = 0) (hd0 : (hpPoly p A C).derivative.eval ζ ≠ 0)
    (hpunct : ∀ z ∈ Metric.ball ζ δ, z ≠ ζ → z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    ‖∮ z in C(ζ, ε), kernelFactor p A C j m z‖
      ≤ (2 * π * max 1 (‖ζ‖ ^ J)
          * ‖C.eval ζ / (hpPoly p A C).derivative.eval ζ‖) * ‖ζ‖ ^ m := by
  have hζp : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  rw [circleIntegral_factor_at_root j m hε hεδ hζ0 hroot hd0 hpunct]
  have hnorm : ‖2 * π * I * (ζ ^ j * (ζ ^ m * C.eval ζ / (hpPoly p A C).derivative.eval ζ))‖
      = 2 * π * (‖ζ‖ ^ j * (‖ζ‖ ^ m
          * ‖C.eval ζ / (hpPoly p A C).derivative.eval ζ‖)) := by
    simp only [norm_mul, norm_div, norm_pow, norm_zpow, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring
  rw [hnorm]
  have hjb := pow_le_max_one hζp.le hj
  have hzm : (0 : ℝ) < ‖ζ‖ ^ m := zpow_pos hζp m
  calc 2 * π * (‖ζ‖ ^ j * (‖ζ‖ ^ m
        * ‖C.eval ζ / (hpPoly p A C).derivative.eval ζ‖))
      = (2 * π * ‖C.eval ζ / (hpPoly p A C).derivative.eval ζ‖) * ‖ζ‖ ^ j
          * ‖ζ‖ ^ m := by ring
    _ ≤ (2 * π * ‖C.eval ζ / (hpPoly p A C).derivative.eval ζ‖) * max 1 (‖ζ‖ ^ J)
          * ‖ζ‖ ^ m := by
        have hc : (0 : ℝ) ≤ 2 * π * ‖C.eval ζ / (hpPoly p A C).derivative.eval ζ‖ := by
          positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjb hc) hzm.le
    _ = (2 * π * max 1 (‖ζ‖ ^ J)
          * ‖C.eval ζ / (hpPoly p A C).derivative.eval ζ‖) * ‖ζ‖ ^ m := by ring

/-! ## The product collapses without splitting along the selection -/

/-- **The common exponent does the bookkeeping.**  A product of factors each of the shape
`K_a · x_a^m` is `(∏ K_a) · (∏ x_a)^m`, so no partition of the variables into outer and inner
is needed to assemble the bound. -/
theorem prod_split_shape {k : ℕ} (K x : Fin k → ℝ) (m : ℤ) :
    (∏ a, K a * x a ^ m) = (∏ a, K a) * (∏ a, x a) ^ m := by
  rw [Finset.prod_mul_distrib, Finset.prod_zpow]

/-! ## The all-residue term, exactly -/

/-- **The modulus of the residue term of `eq:root-subset`, exactly.**  No compactness and no
lower bound by an amplitude argument: the modulus is an `n`-free constant times
`(∏_ν ‖ζ_{v(ν)}‖)^{-n-k}`, because norms multiply through the definition. -/
theorem norm_rootTerm_eq {k N : ℕ} (n : ℤ) {p : ℂ} {A C : Polynomial ℂ} {ζ : Fin N → ℂ}
    (v : Fin k → Fin N) :
    ‖LocalFactor.rootTerm n p A C ζ v‖
      = (‖vandermondeProd (ζ ∘ v)‖ ^ 2
          * ∏ ν, (‖p‖ * ‖symbolDeriv A C (ζ (v ν))‖)⁻¹)
        * (∏ ν, ‖ζ (v ν)‖) ^ (-n - (k : ℤ)) := by
  rw [LocalFactor.rootTerm, norm_mul, norm_pow, norm_prod]
  have hterm : ∀ ν : Fin k,
      ‖ζ (v ν) ^ (-n - (k : ℤ)) / (p * symbolDeriv A C (ζ (v ν)))‖
        = (‖p‖ * ‖symbolDeriv A C (ζ (v ν))‖)⁻¹ * ‖ζ (v ν)‖ ^ (-n - (k : ℤ)) := by
    intro ν
    rw [norm_div, norm_zpow, norm_mul, div_eq_inv_mul]
  rw [Finset.prod_congr rfl fun ν _ => hterm ν, prod_split_shape]
  ring

/-! ## `eq:app-local-error` -/

/-- **A mixed term against the all-residue term.**  With every one-variable factor in the split
shape, the mixed term is at most `(k!)²·(∏ K_a)` times `(∏ x_a)^m`, and the gap hypothesis
`eq:app-gap-ratio` turns that into `q^{ℓ(n+k)}` times the exact modulus of the residue term.

`hgap` is the typed hypothesis: `lem:app-subset-gap` clause (2) supplies it, and discharging it
needs the modulus-minimal packet, which is not proved here. -/
theorem norm_mixed_le_gap_mul_rootTerm {k N : ℕ} {n m : ℤ} {p : ℂ} {A C : Polynomial ℂ}
    {c : Fin k → ℂ} {r : Fin k → ℝ} {ζ : Fin N → ℂ} {K x : Fin k → ℝ} {q : ℝ} {ℓ : ℕ}
    (hgood : GoodConfig p A C c r)
    (hK0 : ∀ a, 0 ≤ K a) (hx0 : ∀ a, 0 < x a)
    (hfac : ∀ a : Fin k, ∀ j < 2 * k,
      ‖∮ z in C(c a, r a), kernelFactor p A C j m z‖ ≤ K a * x a ^ m)
    (hm : m = -n - (k : ℤ))
    (v : Fin k → Fin N) (hζ0 : ∀ ν, ζ (v ν) ≠ 0)
    (hgap : (∏ ν, ‖ζ (v ν)‖) ≤ q ^ ℓ * ∏ a, x a)
    (hnk : 0 ≤ n + (k : ℤ)) :
    ‖∯ t in T(c, r), vandermondeProd t ^ 2 * ∏ a, t a ^ m * pencilSymbol p A C (t a)‖
      ≤ ((Nat.factorial k : ℝ) ^ 2 * ∏ a, K a) * q ^ (ℓ * (n + (k : ℤ)).toNat)
        * (∏ ν, ‖ζ (v ν)‖) ^ m := by
  set E : ℕ := (n + (k : ℤ)).toNat with hEdef
  have hEcast : ((E : ℕ) : ℤ) = n + (k : ℤ) := Int.toNat_of_nonneg hnk
  have hmE : m = -((E : ℕ) : ℤ) := by rw [hEcast, hm]; ring
  set P : ℝ := ∏ ν, ‖ζ (v ν)‖ with hPdef
  set X : ℝ := ∏ a, x a with hXdef
  have hP0 : 0 < P := Finset.prod_pos fun ν _ => norm_pos_iff.mpr (hζ0 ν)
  have hX0 : 0 < X := Finset.prod_pos fun a _ => hx0 a
  have hPE : P ^ E ≤ q ^ (ℓ * E) * X ^ E :=
    calc P ^ E ≤ (q ^ ℓ * X) ^ E := pow_le_pow_left₀ hP0.le hgap E
      _ = q ^ (ℓ * E) * X ^ E := by rw [mul_pow, ← pow_mul]
  have hXne : X ^ E ≠ 0 := (pow_pos hX0 E).ne'
  have hPne : P ^ E ≠ 0 := (pow_pos hP0 E).ne'
  have hkey : X ^ m ≤ q ^ (ℓ * E) * P ^ m := by
    rw [hmE, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have hstep := mul_le_mul_of_nonneg_right hPE
      (inv_nonneg.mpr (mul_pos (pow_pos hX0 E) (pow_pos hP0 E)).le)
    calc (X ^ E)⁻¹ = P ^ E * (X ^ E * P ^ E)⁻¹ := by field_simp
      _ ≤ q ^ (ℓ * E) * X ^ E * (X ^ E * P ^ E)⁻¹ := hstep
      _ = q ^ (ℓ * E) * (P ^ E)⁻¹ := by field_simp
  have hKprod : (0 : ℝ) ≤ ∏ a, K a := Finset.prod_nonneg fun a _ => hK0 a
  have hconst : (0 : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 * ∏ a, K a := by positivity
  calc ‖∯ t in T(c, r), vandermondeProd t ^ 2 * ∏ a, t a ^ m * pencilSymbol p A C (t a)‖
      ≤ (Nat.factorial k : ℝ) ^ 2 * ∏ a, (K a * x a ^ m) :=
        norm_torusIntegral_andreief_le m hgood hfac
    _ = ((Nat.factorial k : ℝ) ^ 2 * ∏ a, K a) * X ^ m := by
        rw [prod_split_shape]; ring
    _ ≤ ((Nat.factorial k : ℝ) ^ 2 * ∏ a, K a) * (q ^ (ℓ * E) * P ^ m) :=
        mul_le_mul_of_nonneg_left hkey hconst
    _ = ((Nat.factorial k : ℝ) ^ 2 * ∏ a, K a) * q ^ (ℓ * E) * P ^ m := by ring

/-! ## The outer factor bound, uniform in the parameter

`norm_mixed_le_gap_mul_rootTerm`'s bound is already free of the microscopic parameter *in form* —
its constants are `K a` from `hfac` and `q` from `hgap`.  What a `λ`-uniform remainder additionally
needs is that those constants can be chosen **once for a whole compact set of parameters** rather
than per point.  For the outer variables that is now a theorem.
-/

/-- **One outer-factor constant for a whole compact parameter set.**
`MixedTerm.norm_circleIntegral_factor_outer` bounds an outer factor by `2πR·R^{j+m}·M` where `M`
bounds the symbol on the circle `|z| = R`, and
`AmplitudeBranch.exists_bound_pencilSymbol_on_sphere` produces such an `M` uniformly over a
compact set of parameters from non-vanishing of the pencil on that circle alone.  Composing them
removes the per-point character of the constant: one `B` serves every `p ∈ S` and every exponent
`j ≤ J`.

Uniformity in `j` is `pow_le_max_one` again, since `R^{j+m} = R^j·R^m` and `R^j ≤ max 1 (R^J)`;
neither one-sided guess works, exactly as in the factor split above.

This settles the outer half of the uniformity question and no more.  The inner variables are
evaluated as residues rather than bounded on a contour
(`MixedTerm.circleIntegral_factor_at_root`), so their constant carries `1/(p·H_p'(ζ))`, and
choosing it once over a compact set needs a *uniform lower* bound on `|H_p'(ζ(p))|` — uniform
simplicity of the selected roots, which is a statement about the packet and not about a contour.
Nothing here supplies it. -/
theorem exists_bound_circleIntegral_factor_outer_uniform {A C : Polynomial ℂ} {R : ℝ}
    (hR : 0 < R) {S : Set ℂ} (hS : IsCompact S) (m : ℤ) (J : ℕ)
    (hne : ∀ p ∈ S, ∀ z : ℂ, ‖z‖ = R → (hpPoly p A C).eval z ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ S, ∀ j ≤ J,
      ‖∮ z in C((0 : ℂ), R), kernelFactor p A C j m z‖ ≤ B := by
  obtain ⟨M, hM0, hM⟩ := AmplitudeBranch.exists_bound_pencilSymbol_on_sphere hS hne
  have hRm : (0 : ℝ) ≤ R ^ m := zpow_nonneg hR.le m
  have hmax : (0 : ℝ) ≤ max 1 (R ^ J) := le_trans zero_le_one (le_max_left _ _)
  have hpre : (0 : ℝ) ≤ 2 * π * R := by positivity
  refine ⟨2 * π * R * (max 1 (R ^ J) * (R ^ m * M)),
    mul_nonneg hpre (mul_nonneg hmax (mul_nonneg hRm hM0)), fun p hp j hj => ?_⟩
  refine (norm_circleIntegral_factor_outer j m hR fun z hz => hM p hp z hz).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hpre
  rw [zpow_add₀ hR.ne', zpow_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_max_one hR.le hj) (mul_nonneg hRm hM0)

/-- **The inner factor's constant is uniform too, once the root selection is continuous.**  An
inner variable is *evaluated* rather than bounded — `MixedTerm.circleIntegral_factor_at_root` reads
it as the exact residue `2πi·ζ^j·ζ^m·C(ζ)/H_p'(ζ)` — so a constant serving a whole parameter set
needs that residue bounded there, and its denominator is what could spoil it.

It does not.  The residue is continuous in `p` on `S`, so compactness bounds it in one step; the
two non-vanishing hypotheses enter only to make the negative power and the quotient continuous, and
`AndreiefRep.exists_lower_bound_derivative_hpPoly` is the same extreme-value argument isolated for
the denominator alone.  Uniformity over `j ≤ J` is the finite-sum bound, not a growth estimate.

Stated about the residue *value*, so it carries no `ε`, `δ` or isolation hypothesis;
`circleIntegral_factor_at_root` is the rewrite that turns it into a statement about the contour
integral.  What the hypotheses genuinely cost is a root selection continuous on the whole of `S`:
across a collision no continuous selection of an individual root exists, so this says nothing
there rather than saying something false. -/
theorem exists_bound_rootResidue_uniform {A C : Polynomial ℂ} {S : Set ℂ}
    (hS : IsCompact S) (m : ℤ) (J : ℕ) {ζ : ℂ → ℂ} (hζ : ContinuousOn ζ S)
    (hζ0 : ∀ p ∈ S, ζ p ≠ 0)
    (hd0 : ∀ p ∈ S, (hpPoly p A C).derivative.eval (ζ p) ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ S, ∀ j ≤ J,
      ‖2 * π * I * (ζ p ^ j * (ζ p ^ m * C.eval (ζ p)
        / (hpPoly p A C).derivative.eval (ζ p)))‖ ≤ B := by
  have hden : ContinuousOn (fun p => (hpPoly p A C).derivative.eval (ζ p)) S :=
    continuous_derivative_hpPoly.comp_continuousOn (continuousOn_id.prodMk hζ)
  have hnum : ContinuousOn (fun p => C.eval (ζ p)) S :=
    (Polynomial.continuous C).comp_continuousOn hζ
  have hzm : ContinuousOn (fun p => ζ p ^ m) S :=
    hζ.zpow₀ m fun p hp => Or.inl (hζ0 p hp)
  have hGc : ContinuousOn (fun p => ∑ i ∈ Finset.range (J + 1),
      ‖2 * π * I * (ζ p ^ i * (ζ p ^ m * C.eval (ζ p)
        / (hpPoly p A C).derivative.eval (ζ p)))‖) S := by
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.norm ?_
    exact continuousOn_const.mul ((hζ.pow i).mul ((hzm.mul hnum).div hden hd0))
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hGc
  refine ⟨max B 0, le_max_right _ _, fun p hp j hj => ?_⟩
  have hle := Finset.single_le_sum
    (f := fun i : ℕ => ‖2 * π * I * (ζ p ^ i * (ζ p ^ m * C.eval (ζ p)
      / (hpPoly p A C).derivative.eval (ζ p)))‖)
    (fun i (_ : i ∈ Finset.range (J + 1)) => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hsum : ∑ i ∈ Finset.range (J + 1),
      ‖2 * π * I * (ζ p ^ i * (ζ p ^ m * C.eval (ζ p)
        / (hpPoly p A C).derivative.eval (ζ p)))‖ ≤ B := by
    have h := hB p hp
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  exact (hle.trans hsum).trans (le_max_left B 0)

/-- **The inner constant in the split shape, uniformly.**  `hfac` of
`norm_mixed_le_gap_mul_rootTerm` wants each factor bounded by *(an `n`-free constant) × (its own
base)^m*, so the plain bound above is not yet the shape it consumes.  This is that constant for a
residue variable, chosen once for a whole compact parameter set.

The `n`-dependence sits entirely in `‖ζ p‖^m` and the constant is free of it, which is what makes
the assembled estimate `n`-free in form; `norm_factor_inner_le_split` is the pointwise version and
this is its uniform counterpart. -/
theorem exists_split_bound_rootResidue_uniform {A C : Polynomial ℂ} {S : Set ℂ}
    (hS : IsCompact S) (m : ℤ) (J : ℕ) {ζ : ℂ → ℂ} (hζ : ContinuousOn ζ S)
    (hζ0 : ∀ p ∈ S, ζ p ≠ 0)
    (hd0 : ∀ p ∈ S, (hpPoly p A C).derivative.eval (ζ p) ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ S, ∀ j ≤ J,
      ‖2 * π * I * (ζ p ^ j * (ζ p ^ m * C.eval (ζ p)
        / (hpPoly p A C).derivative.eval (ζ p)))‖ ≤ K * ‖ζ p‖ ^ m := by
  have hden : ContinuousOn (fun p => (hpPoly p A C).derivative.eval (ζ p)) S :=
    continuous_derivative_hpPoly.comp_continuousOn (continuousOn_id.prodMk hζ)
  have hnum : ContinuousOn (fun p => C.eval (ζ p)) S :=
    (Polynomial.continuous C).comp_continuousOn hζ
  have hquot : ContinuousOn
      (fun p => ‖C.eval (ζ p) / (hpPoly p A C).derivative.eval (ζ p)‖) S :=
    (hnum.div hden hd0).norm
  have hGc : ContinuousOn (fun p => ∑ i ∈ Finset.range (J + 1),
      2 * π * ‖ζ p‖ ^ i * ‖C.eval (ζ p) / (hpPoly p A C).derivative.eval (ζ p)‖) S := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (continuousOn_const.mul (hζ.norm.pow i)).mul hquot
  obtain ⟨K, hK⟩ := hS.exists_bound_of_continuousOn hGc
  refine ⟨max K 0, le_max_right _ _, fun p hp j hj => ?_⟩
  have hζp : 0 < ‖ζ p‖ := norm_pos_iff.mpr (hζ0 p hp)
  have hnorm : ‖2 * π * I * (ζ p ^ j * (ζ p ^ m * C.eval (ζ p)
        / (hpPoly p A C).derivative.eval (ζ p)))‖
      = (2 * π * ‖ζ p‖ ^ j
          * ‖C.eval (ζ p) / (hpPoly p A C).derivative.eval (ζ p)‖) * ‖ζ p‖ ^ m := by
    simp only [norm_mul, norm_div, norm_pow, norm_zpow, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring
  rw [hnorm]
  refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hζp.le m)
  have hle := Finset.single_le_sum
    (f := fun i : ℕ => 2 * π * ‖ζ p‖ ^ i
      * ‖C.eval (ζ p) / (hpPoly p A C).derivative.eval (ζ p)‖)
    (fun i (_ : i ∈ Finset.range (J + 1)) => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hsum : ∑ i ∈ Finset.range (J + 1), 2 * π * ‖ζ p‖ ^ i
      * ‖C.eval (ζ p) / (hpPoly p A C).derivative.eval (ζ p)‖ ≤ K := by
    have h := hK p hp
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  exact (hle.trans hsum).trans (le_max_left K 0)

/-- **The outer constant in the split shape, uniformly.**  The companion of
`exists_split_bound_rootResidue_uniform` for a variable left on the outer circle: one `n`-free
constant, good over a whole compact parameter set and every exponent `j ≤ J`, times `R^m`.

With the two together, **every factor of `hfac` has a `p`-uniform constant in the split shape** —
outer variables through the `ML` bound and a symbol bound uniform on the circle, inner variables
through the residue's continuity.  What is still to be assembled is `eq:two-cluster` itself at
packet size `k+1`, over a finite cover of the compact parameter set; no single radius serves the
whole of one, which item 5 of `../README.md` measures. -/
theorem exists_split_bound_factor_outer_uniform {A C : Polynomial ℂ} {R : ℝ} (hR : 0 < R)
    {S : Set ℂ} (hS : IsCompact S) (m : ℤ) (J : ℕ)
    (hne : ∀ p ∈ S, ∀ z : ℂ, ‖z‖ = R → (hpPoly p A C).eval z ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ S, ∀ j ≤ J,
      ‖∮ z in C((0 : ℂ), R), kernelFactor p A C j m z‖ ≤ K * R ^ m := by
  obtain ⟨M, hM0, hM⟩ := AmplitudeBranch.exists_bound_pencilSymbol_on_sphere hS hne
  have hmax : (0 : ℝ) ≤ max 1 (R ^ J) := le_trans zero_le_one (le_max_left _ _)
  refine ⟨2 * π * R * max 1 (R ^ J) * M,
    mul_nonneg (mul_nonneg (by positivity) hmax) hM0, fun p hp j hj => ?_⟩
  exact norm_factor_outer_le_split J j hj hR (fun z hz => hM p hp z hz) hM0

/-! ## Axiom-footprint guards -/

/-- info: 'EdreiClass.MixedRatio.pow_le_max_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pow_le_max_one

/-- info: 'EdreiClass.MixedRatio.norm_factor_outer_le_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_factor_outer_le_split

/-- info: 'EdreiClass.MixedRatio.norm_factor_inner_le_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_factor_inner_le_split

/-- info: 'EdreiClass.MixedRatio.norm_rootTerm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_rootTerm_eq

/-- info: 'EdreiClass.MixedRatio.norm_mixed_le_gap_mul_rootTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_mixed_le_gap_mul_rootTerm

/-- info: 'EdreiClass.MixedRatio.exists_bound_circleIntegral_factor_outer_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_bound_circleIntegral_factor_outer_uniform

/-- info: 'EdreiClass.MixedRatio.exists_bound_rootResidue_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_bound_rootResidue_uniform

/-- info: 'EdreiClass.MixedRatio.exists_split_bound_rootResidue_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_split_bound_rootResidue_uniform

/-- info: 'EdreiClass.MixedRatio.exists_split_bound_factor_outer_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_split_bound_factor_outer_uniform

end EdreiClass.MixedRatio
