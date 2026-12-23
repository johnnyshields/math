/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.SchoenbergSumBound
import EdreiClass.PadeTable

/-!
# `split_edreiRInf`'s summability hypotheses, in its own coordinates

`SchoenbergSumBound` bounds the zeros' weighted reciprocal sum by `d_1`, in the coordinate a zero
of `f` naturally has.  `PickInfinite` writes the symbol in the reflected variable and splits the
sum into a zero family and a pole family; this file supplies both of `split_edreiRInf`'s
summability hypotheses in that spelling --- `hxs` and `hx` by transporting the bound, `hys` from
the Pade table.  Neither half is new analysis: the zero side is a change of coordinate, and the
pole side is a reindexing of a sum `PadeTable` already bounds.

**The zero side.**  The reflected variable lists the zeros as positive reals `xᵢ`, a zero of `f`
sitting at `-xᵢ`; `summable_div_abs_pickCoord_of_isNegRayLimit` and
`summable_div_pickCoord_of_isNegRayLimit` state the conclusion in that coordinate, which is
`split_edreiRInf`'s `hxs` verbatim, and `pos_pickCoord_of_isNegRayLimit` gives its `hx` --- a
coordinate carrying a zero of positive order is strictly positive, because the zero lies on the ray
and the origin is not a zero.

**The pole side, from the Pade table.**  `PadeTable` bounds the multipliers of `S^{(infinity,n)}(z)
= prod_{j<n}(1 + beta_j z)` by `HasPropertyP.tsum_padeBetaLimit_le`.  That those `beta_j` *are* the
poles' reciprocals with multiplicity is Edrei's construction, which this file does not prove and
does not use: every statement below takes the correspondence as the hypothesis `hval` and is exactly
as strong as what supplies it.  Granting it, `hys` is a reindexing of `sum beta_j` rather than new
analysis: `summable_nsmul_inv_of_fiberIndexing` regroups the sequence along the fibers of an
injective `e : (Sigma j, Fin n_j) -> N`, which is what absorbs the two things that would otherwise
break the correspondence --- a repeated value is one pole of higher order, and a `beta_j = 0`
contributes no pole and must be dropped rather than inverted.
`summable_div_abs_pole_of_hasPropertyP` is the result in `split_edreiRInf`'s spelling, with the same
`a_1/a_0` bounding both sides, and `summable_div_abs_pole_of_padeBetaLimit_pos` is the zero-free
case where no reindexing is needed.  Fibers are finite by type (`Fin n_j`);
`finite_setOf_le_of_summable` records the fact behind that being no restriction --- a summable
nonnegative sequence exceeds any positive level only finitely often --- and is not itself used.

**The padded family.**  `split_edreiRInf` wants total `y, n` with every `y_j > 0`, so the entries
where `beta_j = 0` are padded with multiplicity `n_j = 0` and a `y_j` *already present* in the
family (`summable_div_abs_pole_of_padded`).  The value is reused rather than invented because
`atomPointInf` lists a point for every index whatever its weight, and a fresh `y_j` would exclude
`-y_j` for every caller of `split_edreiRInf`.  Where every `beta_j` vanishes there is nothing to
reuse; that case is `summable_div_abs_pole_of_forall_padeBetaLimit_eq_zero`, stated with the family
degenerate and no sign hypothesis on `y` at all.

**The composite.**  `hasSum_split_edreiRInf_of_isPF_of_isNegRayLimit` runs both chains and feeds
`PickEdrei.split_edreiRInf`, which is the only check that the two sides' shapes agree.  Two things
it does not do, both recorded in its docstring: it bounds the zero side by the entire factor's own
`d₁` rather than by `a₁/a₀`, because putting both under one constant would force the symbol of `a`
to be entire while `hj₀` gives it a pole; and it does not add the two bounds, so the
Schoenberg--Edrei identity `γ + ∑αᵢ + ∑βⱼ = a₁/a₀` is strictly stronger than what it proves.

**The zero family as a conclusion.**  `exists_split_edreiRInf_of_isPF_of_isNegRayLimit` takes no
zero family at all: `x`, `m` and the injectivity of `x` are built from `IsNegRayLimit f` and
`f 0 = 1`, the zero set of a nonzero entire function being countable.  What it does *not* carry is
`hm0 : ∀ i, m i ≠ 0`, and that is forced rather than chosen --- `hm0` and injectivity are jointly
unsatisfiable as soon as `f` has finitely many zeros, which `not_exists_zero_enumeration_one_add`
exhibits at `1 + z`.  Indices of order `0` are padding, exactly as on the pole side.
`exists_isNegRayLimit_infinite_zeros` and `exists_zero_family_infinite_support` inhabit the
remaining hypotheses, the latter exhibiting the family rather than quantifying over it.

**Multiplier coordinates, and what the Pade table can and cannot supply for an entire symbol.**
`IsNegRayLimit` asks for polynomials with roots on the closed negative ray converging locally
uniformly, and `SchoenbergGrowth` builds them in the reciprocal coordinate `x_i = 1/alpha_i`, which
cannot express a vanishing multiplier and so has no presentation for a symbol with finitely many
zeros.  `isNegRayLimit_exp_mul_multiplierProd` is the same construction in the multiplier
coordinate `1 + alpha_i z`, assuming only `gamma >= 0`, `alpha_i >= 0` and `sum alpha_i < infinity`.

The Pade table then supplies those hypotheses --- but for the reflected reciprocal, not for `a`
itself, and the two directions come out differently.  Read off `1/f(-z)`, whose coefficient
sequence inherits property (P) by `HasPropertyP.recip`, the multipliers `recipMultiplier a` are
nonnegative and summable with `recipExpParam a >= 0` left over, so
`isNegRayLimit_of_padeMultiplierRepr` reduces membership to the single identity
`f = e^{gamma z} prod (1 + alpha_j z)` --- which is the representation theorem itself, and is the
only thing missing.  Read off `a` instead, the table degenerates:
`padeSLimitPoly_eq_one_of_radius_eq_top` shows that for an entire symbol every `padeBetaLimit a j`
vanishes and `S^{(infinity,n)}` is the constant `1`, so those denominators converge uniformly on the
plane to `1` and carry none of `f`.  That degeneracy needs one inequality `PadeTable` does not
carry, `padeBeta a m (n+1) <= padeBeta a m n` from some `m_0` on, and it is a hypothesis here
rather than a `sorry`: Dodgson turns it, for `m >= 1`, into log-*convexity* of the ratios
`A_{m+1}^{(n+1)}/A_m^{(n+1)}`, one order past the log-concavity `IsPF.toeplitzA_log_concave`
proves, and the two directions do not compose.  The `m_0` is not slack --- the unconditional form
is false, `e^{z/3}(1+z)(1+z/2)(1+z/4)` refuting it at `m = 2` --- and no uniform `m_0` covers every
symbol, so it stays a parameter.

**A growth bound along the positive axis, from one ratio inequality.**  What Jensen's formula
consumes is `log f(R) = O(R^sigma)` for some `sigma < 3/2`, a statement about `f` on a ray that says
nothing about where the zeros are, so it is not the negative-ray question above.  `NewtonRatio`
supplies it in one line of hypothesis: `(n+1) a_0 a_{n+1} <= a_1 a_n` iterates to
`n! a_n <= a_0 (a_1/a_0)^n` (`factorial_mul_le_of_newtonRatio`) and hence to
`f(R) <= a_0 exp((a_1/a_0) R)` (`tsum_mul_pow_le_exp_of_newtonRatio`), which is `sigma = 1` against
the ceiling `3/2`.  Two finitary sufficient conditions are recorded, both refuted for a symbol with
a pole: `newtonRatio_of_antidiagonal_antitone`, off `sum_padeBeta_antidiagonal`'s exact partition of
`a_1/a_0` into the `n+1` positive Pade ratios along `m = 0`, and `newtonRatio_of_invRatio_convex`,
convexity of `k |-> a_{k-1}/a_k`.  Property (P) does not give either, and the obstruction is
structural: `exp(gamma z)/prod(1 - alpha_i z)` has every `A_m^{(n)}` strictly positive and finite
radius, so total positivity holds while no growth bound does at any exponent.  The minors give the
ratios' monotone convergence and entirety gives the limit `0`; the rate is what neither supplies.

Sorry-free.
-/
open scoped BigOperators NNReal ENNReal Topology

namespace EdreiClass

/-! ### The Pick coordinate

`PickEdrei.edreiProductInf` lists the symbol's zeros as *positive* reals `xᵢ`, because it is written
in the reflected variable: its zero factor is `canonicalProduct (fun i => xᵢ)`, which vanishes at
`+xᵢ`, while `edreiForm` vanishes at `-1/αᵢ`.  A zero of `f` on the closed negative ray is therefore
a Pick point `-x` with `x > 0`, and the two summability statements differ only by `|-x| = |x|`.
-/

/-- **`PickEdrei.split_edreiRInf`'s zero-side hypothesis, discharged from `IsNegRayLimit`.**  The
`xᵢ` are the Pick coordinates, so the zeros of `f` are at `-xᵢ`. -/
theorem summable_div_abs_pickCoord_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f)
    (hf0 : f 0 = 1) {x : ℕ → ℝ} (hinj : Function.Injective x) {m : ℕ → ℕ}
    (hm : ∀ i, HasZeroOfOrder f ((-(x i) : ℝ) : ℂ) (m i)) :
    Summable fun i => (m i : ℝ) / |x i| := by
  have h := summable_div_abs_of_isNegRayLimit hf hf0 (x := fun i => -(x i))
    (fun a b hab => hinj (neg_injective hab)) hm
  exact h.congr fun i => by rw [abs_neg]

/-- The same without the absolute value, for the `HasSum (fun i => mᵢ/xᵢ) A` hypotheses: with the
Pick coordinates positive the two spellings agree, and `Summable.hasSum` supplies the value. -/
theorem summable_div_pickCoord_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f)
    (hf0 : f 0 = 1) {x : ℕ → ℝ} (hx : ∀ i, 0 < x i) (hinj : Function.Injective x) {m : ℕ → ℕ}
    (hm : ∀ i, HasZeroOfOrder f ((-(x i) : ℝ) : ℂ) (m i)) :
    Summable fun i => (m i : ℝ) / x i := by
  have h := summable_div_abs_pickCoord_of_isNegRayLimit hf hf0 hinj hm
  exact h.congr fun i => by rw [abs_of_pos (hx i)]


/-- A zero of order `m ≠ 0` is a zero. -/
theorem HasZeroOfOrder.eq_zero {f : ℂ → ℂ} {x : ℂ} {m : ℕ} (h : HasZeroOfOrder f x m)
    (hm : m ≠ 0) : f x = 0 := by
  obtain ⟨G, -, -, heq⟩ := h
  rw [heq x, sub_self, zero_pow hm, zero_mul]

/-- **`split_edreiRInf`'s `hx`.**  A Pick coordinate carrying a genuine zero is strictly positive:
the zero lies on the ray, so `x ≥ 0`, and `x = 0` would put the zero at the origin, where
`f 0 = 1`. -/
theorem pos_pickCoord_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f) (hf0 : f 0 = 1)
    {x : ℝ} {m : ℕ} (hm : m ≠ 0) (hzero : HasZeroOfOrder f ((-x : ℝ) : ℂ) m) : 0 < x := by
  have hne : ∃ w, f w ≠ 0 := ⟨0, by rw [hf0]; exact one_ne_zero⟩
  have hray := hf.mem_negRay hne (hzero.eq_zero hm)
  have hre : ((-x : ℝ) : ℂ).re ≤ 0 := hray.2
  rw [Complex.ofReal_re] at hre
  have hx0 : (0 : ℝ) ≤ x := by linarith
  rcases hx0.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have := hzero.eq_zero hm
    rw [← heq, neg_zero, Complex.ofReal_zero, hf0] at this
    exact one_ne_zero this

/-! ### The pole side, from the Padé table

`PadeTable` produces the multipliers `βⱼ` of `S^{(∞,n)}(z) = ∏_{j<n}(1 + βⱼ z)` and bounds their
sum: `HasPropertyP.summable_padeBetaLimit` and `HasPropertyP.tsum_padeBetaLimit_le`.  Those `βⱼ`
are the poles' reciprocals, so `PickInfinite`'s pole weight `nⱼ/|yⱼ|` at `yⱼ = βⱼ⁻¹` is `nⱼβⱼ`,
and the pole side of the summability is a *reindexing* of `∑ βⱼ`, not new analysis.

Two things the reindexing has to absorb.  A `βⱼ = 0` contributes no pole and cannot be inverted;
a repeated value is one pole of higher order.  Both are handled by listing the `β`-indices
fiberwise: `e : (Σ j, Fin (nⱼ)) → ℕ` is injective, sends the fiber over `j` to indices where `β`
takes the value `yⱼ⁻¹`, and every index outside its range carries `β = 0`.
-/

/-- A summable nonnegative sequence exceeds any positive level only finitely often.  This is why
listing the multiplier indices in finite fibers costs nothing: a pole of any given order accounts
for finitely many multipliers.  Nothing below consumes it; it is recorded because it is the fact
that makes the fiberwise hypothesis of `summable_nsmul_inv_of_fiberIndexing` reasonable to
impose. -/
theorem finite_setOf_le_of_summable {β : ℕ → ℝ} (hsum : Summable β) {c : ℝ} (hc : 0 < c) :
    {i | c ≤ β i}.Finite := by
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (hsum.tendsto_atTop_zero.eventually_lt_const hc)
  refine Set.Finite.subset (Set.finite_Iio N) fun i hi => ?_
  by_contra hlt
  exact absurd (hN i (by simpa [Set.mem_Iio, not_lt] using hlt)) (not_lt.mpr hi)

/-- **Summation over the fibers of a multiplicity indexing.**  `e` lists the indices carrying every
nonzero term of `β`, grouped so that the fiber over `j` has `nⱼ` members and `β` takes the value
`yⱼ⁻¹` on all of them.  The grouped sum is the original one. -/
theorem summable_nsmul_inv_of_fiberIndexing {β : ℕ → ℝ} (hsum : Summable β)
    {y : ℕ → ℝ} {n : ℕ → ℕ} {e : (Σ j : ℕ, Fin (n j)) → ℕ} (he : Function.Injective e)
    (hval : ∀ p, β (e p) = (y p.1)⁻¹) (hzero : ∀ i, i ∉ Set.range e → β i = 0) :
    (Summable fun j => (n j : ℝ) * (y j)⁻¹) ∧
      ∑' j, (n j : ℝ) * (y j)⁻¹ = ∑' i, β i := by
  have hcomp : Summable (β ∘ e) := (he.summable_iff hzero).mpr hsum
  have hfun : (β ∘ e) = fun p : (Σ j : ℕ, Fin (n j)) => (y p.1)⁻¹ := funext hval
  rw [hfun] at hcomp
  have hfib : ∀ j : ℕ, (∑' _k : Fin (n j), (y j)⁻¹) = (n j : ℝ) * (y j)⁻¹ := by
    intro j
    rw [tsum_fintype]
    simp [nsmul_eq_mul]
  have hsupp : Function.support β ⊆ Set.range e := by
    intro i hi
    by_contra hc
    exact hi (hzero i hc)
  refine ⟨?_, ?_⟩
  · have := hcomp.sigma
    simpa only [hfib] using this
  · have h1 : (∑' c, β (e c)) = ∑' c : (Σ j : ℕ, Fin (n j)), (y c.1)⁻¹ := tsum_congr hval
    have h2 : (∑' c : (Σ j : ℕ, Fin (n j)), (y c.1)⁻¹)
        = ∑' (j : ℕ) (_k : Fin (n j)), (y j)⁻¹ := hcomp.tsum_sigma
    rw [← he.tsum_eq hsupp, h1, h2]
    exact (tsum_congr hfib).symm

/-- **`split_edreiRInf`'s `hys`, discharged from property (P).**  The poles are `yⱼ` with
multiplicity `nⱼ`, listed against the Padé multipliers by `e`; the pole-side sum is bounded by the
same `a₁/a₀` that bounds the zero side.  No sign hypothesis on `y` is needed: at an index of
nonzero multiplicity `(yⱼ)⁻¹` is a Padé multiplier and so nonnegative, and elsewhere the term is
zero.  `split_edreiRInf` still wants `0 < yⱼ` at *every* index, which is a fact about the family
the caller presents, not about this bound. -/
theorem summable_div_abs_pole_of_hasPropertyP {a : ℕ → ℝ} (h : HasPropertyP a)
    {y : ℕ → ℝ} {n : ℕ → ℕ}
    {e : (Σ j : ℕ, Fin (n j)) → ℕ} (he : Function.Injective e)
    (hval : ∀ p, padeBetaLimit a (e p) = (y p.1)⁻¹)
    (hzero : ∀ i, i ∉ Set.range e → padeBetaLimit a i = 0) :
    (Summable fun j => (n j : ℝ) / |y j|) ∧ ∑' j, (n j : ℝ) / |y j| ≤ a 1 / a 0 := by
  obtain ⟨hs, hval'⟩ :=
    summable_nsmul_inv_of_fiberIndexing h.summable_padeBetaLimit he hval hzero
  have hrw : ∀ j : ℕ, (n j : ℝ) * (y j)⁻¹ = (n j : ℝ) / |y j| := by
    intro j
    rcases Nat.eq_zero_or_pos (n j) with h0 | h0
    · simp [h0]
    · have hk : Fin (n j) := ⟨0, h0⟩
      have hnn : 0 ≤ (y j)⁻¹ := by
        rw [← hval ⟨j, hk⟩]
        exact h.padeBetaLimit_nonneg _
      rw [abs_of_nonneg (inv_nonneg.mp hnn), div_eq_mul_inv]
  refine ⟨hs.congr hrw, ?_⟩
  rw [← tsum_congr hrw, hval']
  exact h.tsum_padeBetaLimit_le

/-- The zero-free case, where no reindexing is needed: every `βⱼ` positive makes `yⱼ = βⱼ⁻¹` a
simple pole and the pole-side sum is `∑ βⱼ` verbatim. -/
theorem summable_div_abs_pole_of_padeBetaLimit_pos {a : ℕ → ℝ} (h : HasPropertyP a)
    (hpos : ∀ j, 0 < padeBetaLimit a j) {y : ℕ → ℝ} (hy : ∀ j, y j = (padeBetaLimit a j)⁻¹) :
    (∀ j, 0 < y j) ∧ (Summable fun j => (1 : ℝ) / |y j|) ∧
      ∑' j, (1 : ℝ) / |y j| ≤ a 1 / a 0 := by
  have hypos : ∀ j, 0 < y j := fun j => by rw [hy j]; exact inv_pos.mpr (hpos j)
  have hrw : ∀ j : ℕ, (1 : ℝ) / |y j| = padeBetaLimit a j := by
    intro j
    rw [abs_of_pos (hypos j), hy j, one_div, inv_inv]
  exact ⟨hypos, h.summable_padeBetaLimit.congr fun j => (hrw j).symm,
    (tsum_congr hrw).le.trans h.tsum_padeBetaLimit_le⟩


/-! ### The padded pole family

`split_edreiRInf` takes the pole family as total functions `y : ℕ → ℝ` and `n : ℕ → ℕ` with every
`y j` strictly positive, while `padeBetaLimit` is a sequence whose zero entries carry no pole.  The
family is therefore indexed by the `β`-index directly, with multiplicity `1` where `βⱼ ≠ 0` and
`0` where it vanishes.  No grouping is needed: `split_edreiRInf` does not ask for `y` injective, so
a pole of order two appears as two entries at the same point, each of weight one, and the total
weight is right.  This is what the `β` of a double pole do --- both limits equal the pole's
reciprocal --- so the direct indexing is not a simplification of the fiberwise one but the shape
the data already has.

**A padded entry takes a `yⱼ` already present in the family, never a fresh value.**
`atomPointInf x y = Sum.elim x (fun j => -(y j))` lists a *point* for every index, and
`split_edreiRInf` hypothesizes `u` away from all of them.  A padded entry contributes its point
even though its weight `nⱼ/yⱼ` is zero, so a fresh `yⱼ` would silently exclude `-yⱼ` for every
caller.  Repeating an existing pole excludes nothing new.

**Where every `βⱼ` vanishes there is no value to reuse**, and that case is stated separately:
`summable_div_abs_pole_of_forall_padeBetaLimit_eq_zero` takes `nⱼ = 0` for all `j` and no sign
hypothesis on `y` at all.  A caller still has to hand `split_edreiRInf` some positive `y`, whose
negation is then excluded as an atom point of weight zero; that exclusion is an artifact of the
interface, not of the mathematics.
-/

/-- **The padded pole family.**  `yⱼ = βⱼ⁻¹` where `βⱼ ≠ 0`, and the padded entries repeat the
pole at `j₀`; multiplicities are `1` and `0` respectively.  Every point of the family, padded or
not, is the point of a genuine pole entry, so the padding adds no atom point. -/
theorem summable_div_abs_pole_of_padded {a : ℕ → ℝ} (h : HasPropertyP a) {j₀ : ℕ}
    (hj₀ : padeBetaLimit a j₀ ≠ 0) {y : ℕ → ℝ} {n : ℕ → ℕ}
    (hy : ∀ j, y j
      = if padeBetaLimit a j = 0 then (padeBetaLimit a j₀)⁻¹ else (padeBetaLimit a j)⁻¹)
    (hn : ∀ j, n j = if padeBetaLimit a j = 0 then 0 else 1) :
    (∀ j, 0 < y j) ∧ (∀ j, ∃ i, n i ≠ 0 ∧ y j = y i) ∧
      (Summable fun j => (n j : ℝ) / |y j|) ∧ ∑' j, (n j : ℝ) / |y j| ≤ a 1 / a 0 := by
  classical
  have hpos : ∀ j, padeBetaLimit a j ≠ 0 → 0 < padeBetaLimit a j :=
    fun j hj => (h.padeBetaLimit_nonneg j).lt_of_ne (Ne.symm hj)
  have hypos : ∀ j, 0 < y j := by
    intro j
    rw [hy j]
    split_ifs with hj
    · exact inv_pos.mpr (hpos j₀ hj₀)
    · exact inv_pos.mpr (hpos j hj)
  have hn0 : ∀ j, padeBetaLimit a j = 0 → n j = 0 := fun j hj => by rw [hn j, ite_eq_left hj]
  have hn1 : ∀ j, padeBetaLimit a j ≠ 0 → n j = 1 := fun j hj => by rw [hn j, ite_eq_right hj]
  have hreuse : ∀ j, ∃ i, n i ≠ 0 ∧ y j = y i := by
    intro j
    by_cases hj : padeBetaLimit a j = 0
    · exact ⟨j₀, by rw [hn1 j₀ hj₀]; exact one_ne_zero,
        by rw [hy j, hy j₀, ite_eq_left hj, ite_eq_right hj₀]⟩
    · exact ⟨j, by rw [hn1 j hj]; exact one_ne_zero, rfl⟩
  have hne : ∀ (j : ℕ), Fin (n j) → padeBetaLimit a j ≠ 0 := by
    intro j k hj
    have h1 := k.isLt
    have h2 := hn0 j hj
    omega
  have he : Function.Injective (fun p : (Σ j : ℕ, Fin (n j)) => p.1) := by
    rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ hEq
    simp only at hEq
    subst hEq
    have hone : n j₁ = 1 := hn1 j₁ (hne j₁ k₁)
    have hk : k₁ = k₂ := by
      refine Fin.ext ?_
      have h1 := k₁.isLt
      have h2 := k₂.isLt
      omega
    rw [hk]
  have hval : ∀ p : (Σ j : ℕ, Fin (n j)), padeBetaLimit a p.1 = (y p.1)⁻¹ := by
    rintro ⟨j, k⟩
    rw [hy j, ite_eq_right (hne j k), inv_inv]
  have hz : ∀ i, i ∉ Set.range (fun p : (Σ j : ℕ, Fin (n j)) => p.1) → padeBetaLimit a i = 0 := by
    intro i hi
    by_contra hnz
    exact hi ⟨⟨i, ⟨0, by have := hn1 i hnz; omega⟩⟩, rfl⟩
  obtain ⟨hs, hb⟩ := summable_div_abs_pole_of_hasPropertyP h he hval hz
  exact ⟨hypos, hreuse, hs, hb⟩

/-- The padded family exists whenever some multiplier is nonzero. -/
theorem exists_pole_family_of_hasPropertyP {a : ℕ → ℝ} (h : HasPropertyP a) {j₀ : ℕ}
    (hj₀ : padeBetaLimit a j₀ ≠ 0) :
    ∃ (y : ℕ → ℝ) (n : ℕ → ℕ), (∀ j, 0 < y j) ∧ (∀ j, ∃ i, n i ≠ 0 ∧ y j = y i) ∧
      (∀ j, padeBetaLimit a j ≠ 0 → n j = 1 ∧ y j = (padeBetaLimit a j)⁻¹) ∧
      (Summable fun j => (n j : ℝ) / |y j|) ∧ ∑' j, (n j : ℝ) / |y j| ≤ a 1 / a 0 := by
  classical
  refine ⟨fun j => if padeBetaLimit a j = 0 then (padeBetaLimit a j₀)⁻¹ else (padeBetaLimit a j)⁻¹,
    fun j => if padeBetaLimit a j = 0 then 0 else 1, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ :=
    summable_div_abs_pole_of_padded h hj₀ (y := fun j =>
      if padeBetaLimit a j = 0 then (padeBetaLimit a j₀)⁻¹ else (padeBetaLimit a j)⁻¹)
      (n := fun j => if padeBetaLimit a j = 0 then 0 else 1) (fun _ => rfl) (fun _ => rfl)
  exact ⟨h1, h2, fun j hj => ⟨ite_eq_right hj, ite_eq_right hj⟩, h3, h4⟩

/-- **The degenerate case.**  With every multiplier zero there is no pole and no value to reuse, so
the family is stated with all multiplicities zero and no sign hypothesis on `y`.  The bound holds
because the sum is zero and `a₁/a₀ ≥ 0`. -/
theorem summable_div_abs_pole_of_forall_padeBetaLimit_eq_zero {a : ℕ → ℝ} (h : HasPropertyP a)
    {y : ℕ → ℝ} {n : ℕ → ℕ} (hn : ∀ j, n j = 0) :
    (Summable fun j => (n j : ℝ) / |y j|) ∧ ∑' j, (n j : ℝ) / |y j| ≤ a 1 / a 0 := by
  have hz : ∀ j, (n j : ℝ) / |y j| = 0 := by
    intro j
    rw [hn j]
    simp
  have hb : (0 : ℝ) ≤ a 1 / a 0 := by simpa using h.sum_padeBetaLimit_le 0
  refine ⟨summable_zero.congr fun j => (hz j).symm, ?_⟩
  rw [tsum_congr hz, tsum_zero]
  exact hb


/-! ### The composite

Nothing above states the chain as one theorem, so nothing above checks that its links meet.  The
pole side runs `IsPF` -> property (P) -> the Pade multipliers -> the family, and the zero side runs
`IsNegRayLimit` -> the zeros' weighted sum -> `hx` and `hxs`.  The two are then fed to
`PickEdrei.split_edreiRInf` together, which is the only test that the shapes agree.

The hypothesis on the `IsPF` side is the *recurrence-free* branch of
`IsPF.hasPropertyP_or_exists_recurrence`, not rationality: `IsRationalSymbol` is stated in the
parameters `γ, α, β`, which exist only once the representation is in hand, so it cannot be a
hypothesis of the theorem that produces the representation.  `0 < a 0` is carried explicitly because
the dichotomy needs it --- it is what keeps the minimal vanishing minor away from `m = 0`, where
`A_0^{(n)} = a_0^n`.
-/

/-- **The pole side, end to end.**  Total positivity, a nonzero constant term, and no linear
recurrence on the tail give the pole family `split_edreiRInf` consumes, with no property-(P)
hypothesis in the statement.  `hj₀` is not a disguised property (P): it says the symbol has at least
one pole, which is what makes a pole family with a reusable point exist at all. -/
theorem exists_pole_family_of_isPF {a : ℕ → ℝ} (hpf : IsPF a) (ha0 : 0 < a 0)
    (hnr : ¬ ∃ (c : ℕ → ℝ) (A B : ℕ), c 0 = 1 ∧
      ∀ μ : ℤ, (A : ℤ) < μ → ∑ r ∈ Finset.range (B + 1), c r * coeffExt a (μ - r) = 0)
    {j₀ : ℕ} (hj₀ : padeBetaLimit a j₀ ≠ 0) :
    ∃ (y : ℕ → ℝ) (n : ℕ → ℕ), (∀ j, 0 < y j) ∧ (∀ j, ∃ i, n i ≠ 0 ∧ y j = y i) ∧
      (∀ j, padeBetaLimit a j ≠ 0 → n j = 1 ∧ y j = (padeBetaLimit a j)⁻¹) ∧
      (Summable fun j => (n j : ℝ) / |y j|) ∧ ∑' j, (n j : ℝ) / |y j| ≤ a 1 / a 0 :=
  exists_pole_family_of_hasPropertyP (hpf.hasPropertyP_of_no_recurrence ha0 hnr) hj₀

/-- The same with no hypothesis on the multipliers, at the price of a disjunctive conclusion, and
with the bound delivered on both branches so that the case split costs the caller nothing.

The reuse clause `∀ j, ∃ i, nᵢ ≠ 0 ∧ yⱼ = yᵢ` is what forces the split: with every multiplier zero
it is not merely unproved but false, since no index has nonzero multiplicity.  So the degenerate
branch drops it and quantifies over every all-zero family instead, which is the strongest thing
true there --- no pole means no point to reuse and no sign constraint to satisfy. -/
theorem exists_pole_family_or_degenerate_of_isPF {a : ℕ → ℝ} (hpf : IsPF a) (ha0 : 0 < a 0)
    (hnr : ¬ ∃ (c : ℕ → ℝ) (A B : ℕ), c 0 = 1 ∧
      ∀ μ : ℤ, (A : ℤ) < μ → ∑ r ∈ Finset.range (B + 1), c r * coeffExt a (μ - r) = 0) :
    ((∀ j, padeBetaLimit a j = 0) ∧ ∀ (y : ℕ → ℝ) (n : ℕ → ℕ), (∀ j, n j = 0) →
        (Summable fun j => (n j : ℝ) / |y j|) ∧ ∑' j, (n j : ℝ) / |y j| ≤ a 1 / a 0) ∨
      ∃ (y : ℕ → ℝ) (n : ℕ → ℕ), (∀ j, 0 < y j) ∧ (∀ j, ∃ i, n i ≠ 0 ∧ y j = y i) ∧
        (Summable fun j => (n j : ℝ) / |y j|) ∧ ∑' j, (n j : ℝ) / |y j| ≤ a 1 / a 0 := by
  classical
  have hP := hpf.hasPropertyP_of_no_recurrence ha0 hnr
  by_cases hall : ∀ j, padeBetaLimit a j = 0
  · exact Or.inl ⟨hall, fun _ _ hn => summable_div_abs_pole_of_forall_padeBetaLimit_eq_zero hP hn⟩
  obtain ⟨j₀, hj₀⟩ := not_forall.mp hall
  obtain ⟨y, n, h1, h2, -, h4, h5⟩ := exists_pole_family_of_isPF hpf ha0 hnr hj₀
  exact Or.inr ⟨y, n, h1, h2, h4, h5⟩

/-- **The zero side, end to end.**  Every listed Pick coordinate carrying a genuine zero, `hx` and
`hxs` come together: positivity from `pos_pickCoord_of_isNegRayLimit` at each index, summability
from the transported bound.  `hm0` is what makes `hx` a conclusion rather than a hypothesis --- a
coordinate whose order is `0` names no zero, and nothing places it. -/
theorem pos_and_summable_div_abs_pickCoord_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f)
    (hf0 : f 0 = 1) {x : ℕ → ℝ} (hinj : Function.Injective x) {m : ℕ → ℕ} (hm0 : ∀ i, m i ≠ 0)
    (hm : ∀ i, HasZeroOfOrder f ((-(x i) : ℝ) : ℂ) (m i)) :
    (∀ i, 0 < x i) ∧ Summable fun i => (m i : ℝ) / |x i| :=
  ⟨fun i => pos_pickCoord_of_isNegRayLimit hf hf0 (hm0 i) (hm i),
    summable_div_abs_pickCoord_of_isNegRayLimit hf hf0 hinj hm⟩

/-- The zero side's bound, in the Pick coordinate: the same `d₁` that bounds the sum over the zeros
of `f` bounds it over the reflected coordinates, since `‖-x‖ = |x|`. -/
theorem tsum_div_abs_pickCoord_le_coeff_one {d : ℕ → ℝ} {f : ℂ → ℂ} (hd : IsCoeffOf d f)
    (h0 : d 0 = 1) (hf : IsNegRayLimit f) {x : ℕ → ℝ} (hinj : Function.Injective x) {m : ℕ → ℕ}
    (hm : ∀ i, HasZeroOfOrder f ((-(x i) : ℝ) : ℂ) (m i)) :
    (Summable fun i => (m i : ℝ) / |x i|) ∧ ∑' i, (m i : ℝ) / |x i| ≤ d 1 := by
  have hinj' : Function.Injective fun i => ((-(x i) : ℝ) : ℂ) := fun p q hpq =>
    hinj (neg_injective (Complex.ofReal_injective hpq))
  obtain ⟨hs, hle⟩ :=
    summable_nsmul_inv_norm_le_coeff_one_of_isNegRayLimit hd h0 hf hinj' hm
  have hrw : ∀ i, (m i : ℝ) * ‖((-(x i) : ℝ) : ℂ)‖⁻¹ = (m i : ℝ) / |x i| := by
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, div_eq_mul_inv]
  refine ⟨hs.congr hrw, ?_⟩
  rw [← tsum_congr hrw]
  exact hle

/-- **The two sides meet.**  Everything `PickEdrei.split_edreiRInf` asks for is produced: `hx` and
`hxs` from `IsNegRayLimit`, `hy` and `hys` from `IsPF`, and each sum bounded --- the zeros by `d₁`,
the poles by `a₁/a₀`.

**The two bounds are in different currencies, and that is a statement about what is available, not
a convenience.**  The natural form would take `d = a/a₀`, putting both sides under `a₁/a₀`; but
`IsCoeffOf` asks for a power series converging at *every* point of the plane, so it forces the
symbol of `a` to be entire, while `hj₀` says the symbol has a pole.  Nothing here proves those two
contradict --- that needs the identification of the `βⱼ` with the poles' reciprocals, which is
Edrei's construction and is not available --- but nothing exhibits a symbol satisfying both either,
so the shared-currency form would be a theorem with no known instance.  `f` is therefore the
entire factor and `d` its own coefficient sequence, and the object that would tie `d` to `a` is
exactly the missing construction.

`hinj` and `hm0` together restrict this to functions with infinitely many zeros, and
`not_exists_zero_enumeration_one_add` shows the restriction is real rather than notional.
`exists_split_edreiRInf_of_isPF_of_isNegRayLimit` drops `hm0`, produces `x` and `m`, and covers the
finite case too; `exists_isNegRayLimit_infinite_zeros` inhabits the case both forms share.

The Schoenberg--Edrei identity is not claimed.  The two bounds are proved independently; nothing
here adds them, and `γ + ∑αᵢ + ∑βⱼ = a₁/a₀` is strictly stronger than the pair. -/
theorem hasSum_split_edreiRInf_of_isPF_of_isNegRayLimit {a d : ℕ → ℝ} {f : ℂ → ℂ} (γ : ℝ)
    (hpf : IsPF a) (ha0 : 0 < a 0)
    (hnr : ¬ ∃ (c : ℕ → ℝ) (A B : ℕ), c 0 = 1 ∧
      ∀ μ : ℤ, (A : ℤ) < μ → ∑ r ∈ Finset.range (B + 1), c r * coeffExt a (μ - r) = 0)
    {j₀ : ℕ} (hj₀ : padeBetaLimit a j₀ ≠ 0)
    (hd : IsCoeffOf d f) (h0 : d 0 = 1) (hf : IsNegRayLimit f)
    {x : ℕ → ℝ} (hinj : Function.Injective x) {m : ℕ → ℕ} (hm0 : ∀ i, m i ≠ 0)
    (hm : ∀ i, HasZeroOfOrder f ((-(x i) : ℝ) : ℂ) (m i)) :
    ∃ (y : ℕ → ℝ) (n : ℕ → ℕ),
      (∀ j, ∃ i, n i ≠ 0 ∧ y j = y i) ∧
      ∑' i, (m i : ℝ) / |x i| ≤ d 1 ∧ ∑' j, (n j : ℝ) / |y j| ≤ a 1 / a 0 ∧
      ∀ u : ℂ, (∀ k, ((PickEdrei.atomPointInf x y k : ℝ) : ℂ) ≠ u) →
        HasSum (fun k => ((PickEdrei.atomWeightInf x m y n k : ℝ) : ℂ)
          * (1 / (((PickEdrei.atomPointInf x y k : ℝ) : ℂ) - u)
            - 1 / ((PickEdrei.atomPointInf x y k : ℝ) : ℂ)))
          (PickEdrei.edreiRInf γ x m y n u - (γ : ℂ) * u) := by
  have hf0 : f 0 = 1 := by rw [hd.eval_zero, h0, Complex.ofReal_one]
  obtain ⟨hx, -⟩ := pos_and_summable_div_abs_pickCoord_of_isNegRayLimit hf hf0 hinj hm0 hm
  obtain ⟨hxs, hxb⟩ := tsum_div_abs_pickCoord_le_coeff_one hd h0 hf hinj hm
  obtain ⟨y, n, hy, hreuse, -, hys, hyb⟩ := exists_pole_family_of_isPF hpf ha0 hnr hj₀
  exact ⟨y, n, hreuse, hxb, hyb, fun u hu => PickEdrei.split_edreiRInf hx hy hxs hys u hu⟩


/-! ### Enumerating the zeros

`hasSum_split_edreiRInf_of_isPF_of_isNegRayLimit` takes the zero family `x`, its orders `m`, the
injectivity of `x` and `hm0 : ∀ i, m i ≠ 0` as hypotheses.  Three of the four can be produced, and
the fourth cannot: `hm0` and `Function.Injective x` are *jointly unsatisfiable* whenever `f` has
finitely many zeros, and `1 + z` --- which is `IsNegRayLimit` --- has exactly one.
`not_exists_zero_enumeration_one_add` is that witness.

The repair is not to weaken injectivity but to drop `hm0`, which is the convention
`PickEdrei.split_edreiRInf` already uses on the pole side: an index whose order is `0` names no
atom and contributes nothing to either sum.  `exists_zero_family_of_isNegRayLimit` builds the
family that way.  The zero set of a nonzero entire function is countable --- isolated zeros give a
codiscrete complement, and a hereditarily Lindelöf space has only countably many points of a
discrete subset --- so the positive Pick coordinates of the zeros form a countable set `Z`.
Adjoining `{1, 2, 3, ...}` makes it infinite without disturbing positivity, `Denumerable` lists the
union injectively, and `exists_hasZeroOfOrder` reads the order off each listed coordinate: nonzero
exactly at the indices that landed on a zero.

The bound this route proves is `(deriv f 0).re`, not `d 1`.  Nothing is lost --- the two agree
whenever `IsCoeffOf d f` holds --- and it is what lets `exists_isNegRayLimit_infinite_zeros`
exhibit an instance, since `IsCoeffOf` for a canonical product would need its Taylor coefficients
proved real. -/

/-- The zero set of an entire function that is nonzero somewhere is countable. -/
theorem countable_setOf_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ} (hw : f w ≠ 0) :
    {z : ℂ | f z = 0}.Countable := by
  have hanalytic : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  rcases hanalytic.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · exact absurd (h (Set.mem_univ w)) hw
  · have hcod : {z : ℂ | f z = 0}ᶜ ∈ Filter.codiscreteWithin (Set.univ : Set ℂ) :=
      Filter.eventually_iff.mp h
    have hd := isDiscrete_of_codiscreteWithin hcod
    rw [Set.inter_univ] at hd
    exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd

/-- **An injective positive list reaching every zero on the negative ray.**  The listed values are
the zeros' Pick coordinates together with `1, 2, 3, ...`; taking a *union* rather than a
concatenation is what keeps the list injective when a padding value is already a zero.  Injectivity
and positivity hold at every index, while the covering property is claimed only for the zeros ---
an index off the zero set is padding, and `exists_zero_family_of_isNegRayLimit` gives it order
`0`. -/
theorem exists_injective_pos_covering {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ}
    (hw : f w ≠ 0) :
    ∃ x : ℕ → ℝ, Function.Injective x ∧ (∀ i, 0 < x i) ∧
      ∀ t : ℝ, 0 < t → f ((-t : ℝ) : ℂ) = 0 → ∃ i, x i = t := by
  classical
  set Z : Set ℝ := {t : ℝ | 0 < t ∧ f ((-t : ℝ) : ℂ) = 0} with hZ
  have hmapinj : Function.Injective fun t : ℝ => ((-t : ℝ) : ℂ) := fun p q hpq =>
    neg_injective (Complex.ofReal_injective hpq)
  have hZc : Z.Countable :=
    ((countable_setOf_eq_zero hf hw).preimage hmapinj).mono (fun t ht => ht.2)
  set S : Set ℝ := Z ∪ Set.range (fun n : ℕ => (n : ℝ) + 1) with hS
  have hSc : S.Countable := hZc.union (Set.countable_range _)
  have hrinj : Function.Injective fun n : ℕ => (n : ℝ) + 1 := by
    intro p q hpq
    exact_mod_cast add_right_cancel hpq
  have hSi : S.Infinite :=
    (Set.infinite_range_of_injective hrinj).mono Set.subset_union_right
  have hpos : ∀ t : S, 0 < (t : ℝ) := by
    rintro ⟨t, ht | ⟨n, rfl⟩⟩
    · exact ht.1
    · positivity
  haveI : Encodable S := hSc.toEncodable
  haveI : Infinite S := hSi.to_subtype
  haveI : Denumerable S := Denumerable.ofEncodableOfInfinite S
  refine ⟨fun n => (((Denumerable.eqv S).symm n : S) : ℝ), ?_, fun i => hpos _, ?_⟩
  · exact Subtype.coe_injective.comp (Equiv.injective _)
  · intro t htpos htz
    have htS : t ∈ S := Or.inl ⟨htpos, htz⟩
    exact ⟨Denumerable.eqv S ⟨t, htS⟩, by simp⟩

/-- A zero of order `0` is not a zero.  The converse of `HasZeroOfOrder.eq_zero`, and what makes
the order a decision procedure: `m i ≠ 0` holds exactly at the indices naming a zero. -/
theorem HasZeroOfOrder.ne_zero_of_eq_zero {f : ℂ → ℂ} {x : ℂ} (h : HasZeroOfOrder f x 0) :
    f x ≠ 0 := by
  obtain ⟨G, -, hGx, heq⟩ := h
  rw [heq x, pow_zero, one_mul]
  exact hGx

/-- The zero side's bound with the derivative as the constant, which needs no coefficient sequence
and so no entirety of the symbol.  Where `IsCoeffOf d f` does hold the two constants agree, since
`d 1` is the linear Taylor coefficient. -/
theorem tsum_div_abs_pickCoord_le_deriv {f : ℂ → ℂ} (hf : IsNegRayLimit f) (hf0 : f 0 = 1)
    {x : ℕ → ℝ} (hinj : Function.Injective x) {m : ℕ → ℕ}
    (hm : ∀ i, HasZeroOfOrder f ((-(x i) : ℝ) : ℂ) (m i)) :
    (Summable fun i => (m i : ℝ) / |x i|) ∧ ∑' i, (m i : ℝ) / |x i| ≤ (deriv f 0).re := by
  have hinj' : Function.Injective fun i => ((-(x i) : ℝ) : ℂ) := fun p q hpq =>
    hinj (neg_injective (Complex.ofReal_injective hpq))
  obtain ⟨hs, hle⟩ := summable_nsmul_inv_norm_of_isNegRayLimit hf hf0 hinj' hm
  have hrw : ∀ i, (m i : ℝ) * ‖((-(x i) : ℝ) : ℂ)‖⁻¹ = (m i : ℝ) / |x i| := by
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, div_eq_mul_inv]
  refine ⟨hs.congr hrw, ?_⟩
  rw [← tsum_congr hrw]
  exact hle

/-- **The zero family, as a conclusion.**  `x`, `m`, the injectivity of `x`, the positivity of
every coordinate, the summability and its bound are all produced from `IsNegRayLimit f` and
`f 0 = 1` alone.

What replaces `hm0` is the two-way statement `m i ≠ 0 ↔ f (-xᵢ) = 0` together with the covering
clause: every zero of `f` is listed at an index of nonzero order, and every index of zero order is
padding.  That is the same convention the pole side already runs on, and unlike `hm0` it is
satisfiable when `f` has finitely many zeros --- which `not_exists_zero_enumeration_one_add` shows
is not a hypothetical case. -/
theorem exists_zero_family_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f) (hf0 : f 0 = 1) :
    ∃ (x : ℕ → ℝ) (m : ℕ → ℕ), Function.Injective x ∧ (∀ i, 0 < x i) ∧
      (∀ i, HasZeroOfOrder f ((-(x i) : ℝ) : ℂ) (m i)) ∧
      (∀ z : ℂ, f z = 0 → ∃ i, ((-(x i) : ℝ) : ℂ) = z ∧ m i ≠ 0) ∧
      (∀ i, m i ≠ 0 ↔ f ((-(x i) : ℝ) : ℂ) = 0) ∧
      (Summable fun i => (m i : ℝ) / |x i|) ∧
      ∑' i, (m i : ℝ) / |x i| ≤ (deriv f 0).re := by
  classical
  have hne : f 0 ≠ 0 := by rw [hf0]; exact one_ne_zero
  obtain ⟨x, hinj, hx, hcov⟩ := exists_injective_pos_covering hf.differentiable hne
  choose m hm using fun i => exists_hasZeroOfOrder hf.differentiable hne (((-(x i) : ℝ) : ℂ))
  have hiff : ∀ i, m i ≠ 0 ↔ f ((-(x i) : ℝ) : ℂ) = 0 := by
    intro i
    refine ⟨fun h => (hm i).eq_zero h, fun h => ?_⟩
    intro h0
    exact (h0 ▸ hm i).ne_zero_of_eq_zero h
  obtain ⟨hs, hle⟩ := tsum_div_abs_pickCoord_le_deriv hf hf0 hinj hm
  refine ⟨x, m, hinj, hx, hm, ?_, hiff, hs, hle⟩
  intro z hz
  have hray := hf.mem_negRay ⟨0, hne⟩ hz
  have him : z.im = 0 := hray.1
  have hre : z.re ≤ 0 := hray.2
  have hz0 : z ≠ 0 := by rintro rfl; exact hne hz
  have hrepos : z.re < 0 := by
    rcases hre.lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.ext h him) hz0
  have hzeq : ((-(-z.re) : ℝ) : ℂ) = z := by
    apply Complex.ext <;> simp [him]
  obtain ⟨i, hi⟩ := hcov (-z.re) (by linarith) (by rw [hzeq]; exact hz)
  refine ⟨i, by rw [hi, hzeq], ?_⟩
  rw [hiff i, hi, hzeq]
  exact hz

/-- `1 + z` is a limit of polynomials whose roots lie on the negative ray --- it is one of them. -/
theorem isNegRayLimit_one_add : IsNegRayLimit (fun z : ℂ => 1 + z) :=
  (isNegRayLimit_eval rootsInNegRay_X_add_one).congr fun z => by
    simp [add_comm]

/-- **`Function.Injective x` and `∀ i, m i ≠ 0` cannot both hold for a function with finitely many
zeros.**  `1 + z` is `IsNegRayLimit` and vanishes only at `-1`, so every listed coordinate of
nonzero order equals `1` and injectivity fails at the first repeat.  Requiring both is therefore a
hypothesis no such `f` satisfies, which is why `exists_zero_family_of_isNegRayLimit` pads with
order `0` instead. -/
theorem not_exists_zero_enumeration_one_add :
    ¬ ∃ (x : ℕ → ℝ) (m : ℕ → ℕ), Function.Injective x ∧ (∀ i, m i ≠ 0) ∧
      ∀ i, HasZeroOfOrder (fun z : ℂ => 1 + z) ((-(x i) : ℝ) : ℂ) (m i) := by
  rintro ⟨x, m, hinj, hm0, hm⟩
  have hval : ∀ i, x i = 1 := by
    intro i
    have h := (hm i).eq_zero (hm0 i)
    have h2 : ((-(x i) : ℝ) : ℂ) = -1 := by
      have hz : (1 : ℂ) + ((-(x i) : ℝ) : ℂ) = 0 := h
      linear_combination hz
    have hr : (-(x i) : ℝ) = -1 := by exact_mod_cast h2
    linarith
  exact zero_ne_one (α := ℕ) (hinj ((hval 0).trans (hval 1).symm))

/-- The canonical product is normalized at the origin, so `edreiEntirePart γ x 0 = 1`. -/
theorem edreiEntirePart_zero (γ : ℝ) (x : ℕ → ℝ) : edreiEntirePart γ x 0 = 1 := by
  simp [edreiEntirePart, Shields.canonicalProduct]

/-- `edreiEntirePart γ x` vanishes at each `-xᵢ`, the exponential factor being zero-free. -/
theorem edreiEntirePart_eq_zero {γ : ℝ} {x : ℕ → ℝ} (hx : ∀ i, 0 < x i) (i : ℕ) :
    edreiEntirePart γ x ((-(x i) : ℝ) : ℂ) = 0 := by
  have hne : ((-(x i) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, neg_eq_zero]
    exact (hx i).ne'
  rw [edreiEntirePart, Shields.canonicalProduct_eq_zero _ hne rfl, mul_zero]

/-- `∑ 2⁻ⁿ⁻¹` converges, which is the summability `isNegRayLimit_edreiEntirePart` asks of the zero
family `xᵢ = 2ⁱ⁺¹`. -/
theorem summable_inv_two_pow : Summable fun i : ℕ => ((2 : ℝ) ^ (i + 1))⁻¹ := by
  have h : Summable fun i : ℕ => ((2 : ℝ)⁻¹) ^ i :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (h.mul_left (2 : ℝ)⁻¹).congr fun i => ?_
  rw [← inv_pow, ← pow_succ']

/-- **The hypothesis set is non-empty, and its infinite case is inhabited.**  The canonical product
over `xᵢ = 2ⁱ⁺¹` is `IsNegRayLimit`, is `1` at the origin, and vanishes at every `-2ⁱ⁺¹`; so any
family covering its zeros carries infinitely many indices of nonzero order.  This is the case
`exists_zero_family_of_isNegRayLimit` shares with the discarded `hm0` form --- what the padding
convention adds is the finite case, not this one. -/
theorem exists_isNegRayLimit_infinite_zeros :
    ∃ f : ℂ → ℂ, IsNegRayLimit f ∧ f 0 = 1 ∧
      ∀ (x : ℕ → ℝ) (m : ℕ → ℕ),
        (∀ z : ℂ, f z = 0 → ∃ i, ((-(x i) : ℝ) : ℂ) = z ∧ m i ≠ 0) →
        {i | m i ≠ 0}.Infinite := by
  classical
  have hx : ∀ i : ℕ, (0 : ℝ) < (2 : ℝ) ^ (i + 1) := fun i => by positivity
  refine ⟨edreiEntirePart 0 fun i => (2 : ℝ) ^ (i + 1),
    isNegRayLimit_edreiEntirePart le_rfl hx summable_inv_two_pow, edreiEntirePart_zero _ _, ?_⟩
  intro x m hcov
  choose i hi hm0 using fun k : ℕ => hcov _ (edreiEntirePart_eq_zero (γ := 0) hx k)
  refine Set.infinite_of_injective_forall_mem (f := i) ?_ hm0
  intro p q hpq
  have h : ((-((2 : ℝ) ^ (p + 1)) : ℝ) : ℂ) = ((-((2 : ℝ) ^ (q + 1)) : ℝ) : ℂ) := by
    rw [← hi p, ← hi q, hpq]
  have hr : ((2 : ℝ) ^ (p + 1)) = ((2 : ℝ) ^ (q + 1)) := by
    have := Complex.ofReal_injective h
    linarith
  exact Nat.succ_injective (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) hr)

/-- **A produced family with infinitely many genuine zeros.**  Composing the enumeration with the
witness leaves nothing quantified away: the `f`, the `x` and the `m` are exhibited, every zero is
listed at an index of nonzero order, and infinitely many indices carry one.  Without this the
hypothesis of `exists_isNegRayLimit_infinite_zeros` could be met by no family at all. -/
theorem exists_zero_family_infinite_support :
    ∃ (f : ℂ → ℂ) (x : ℕ → ℝ) (m : ℕ → ℕ), IsNegRayLimit f ∧ f 0 = 1 ∧
      Function.Injective x ∧ (∀ i, 0 < x i) ∧
      (∀ i, HasZeroOfOrder f ((-(x i) : ℝ) : ℂ) (m i)) ∧
      (∀ z : ℂ, f z = 0 → ∃ i, ((-(x i) : ℝ) : ℂ) = z ∧ m i ≠ 0) ∧
      {i | m i ≠ 0}.Infinite ∧
      ∑' i, (m i : ℝ) / |x i| ≤ (deriv f 0).re := by
  obtain ⟨f, hf, hf0, hinf⟩ := exists_isNegRayLimit_infinite_zeros
  obtain ⟨x, m, hinj, hx, hm, hcov, -, -, hle⟩ := exists_zero_family_of_isNegRayLimit hf hf0
  exact ⟨f, x, m, hf, hf0, hinj, hx, hm, hcov, hinf x m hcov, hle⟩

/-- **The composite, with the zero family produced rather than assumed.**  Only `IsPF a` and
`IsNegRayLimit f` with `f 0 = 1` go in; `x`, `m`, `y`, `n` and both summability hypotheses of
`PickEdrei.split_edreiRInf` come out, and every zero of `f` is listed at an index of nonzero order.

The two bounds remain in different currencies --- the zeros under `(deriv f 0).re`, the poles under
`a₁/a₀` --- for the reason `hasSum_split_edreiRInf_of_isPF_of_isNegRayLimit` records: a shared
constant would need `f` and the symbol of `a` to be the same object, and `hj₀` gives the latter a
pole.  Using the derivative rather than a coefficient sequence removes `IsCoeffOf` from the zero
side, which is what `exists_isNegRayLimit_infinite_zeros` needs to inhabit it.

The Schoenberg--Edrei identity is not claimed; the two bounds are proved independently. -/
theorem exists_split_edreiRInf_of_isPF_of_isNegRayLimit {a : ℕ → ℝ} {f : ℂ → ℂ} (γ : ℝ)
    (hpf : IsPF a) (ha0 : 0 < a 0)
    (hnr : ¬ ∃ (c : ℕ → ℝ) (A B : ℕ), c 0 = 1 ∧
      ∀ μ : ℤ, (A : ℤ) < μ → ∑ r ∈ Finset.range (B + 1), c r * coeffExt a (μ - r) = 0)
    {j₀ : ℕ} (hj₀ : padeBetaLimit a j₀ ≠ 0)
    (hf : IsNegRayLimit f) (hf0 : f 0 = 1) :
    ∃ (x : ℕ → ℝ) (m : ℕ → ℕ) (y : ℕ → ℝ) (n : ℕ → ℕ),
      Function.Injective x ∧
      (∀ i, HasZeroOfOrder f ((-(x i) : ℝ) : ℂ) (m i)) ∧
      (∀ z : ℂ, f z = 0 → ∃ i, ((-(x i) : ℝ) : ℂ) = z ∧ m i ≠ 0) ∧
      (∀ j, ∃ i, n i ≠ 0 ∧ y j = y i) ∧
      ∑' i, (m i : ℝ) / |x i| ≤ (deriv f 0).re ∧ ∑' j, (n j : ℝ) / |y j| ≤ a 1 / a 0 ∧
      ∀ u : ℂ, (∀ k, ((PickEdrei.atomPointInf x y k : ℝ) : ℂ) ≠ u) →
        HasSum (fun k => ((PickEdrei.atomWeightInf x m y n k : ℝ) : ℂ)
          * (1 / (((PickEdrei.atomPointInf x y k : ℝ) : ℂ) - u)
            - 1 / ((PickEdrei.atomPointInf x y k : ℝ) : ℂ)))
          (PickEdrei.edreiRInf γ x m y n u - (γ : ℂ) * u) := by
  obtain ⟨x, m, hinj, hx, hm, hcov, -, hxs, hxb⟩ := exists_zero_family_of_isNegRayLimit hf hf0
  obtain ⟨y, n, hy, hreuse, -, hys, hyb⟩ := exists_pole_family_of_isPF hpf ha0 hnr hj₀
  exact ⟨x, m, y, n, hinj, hm, hcov, hreuse, hxb, hyb,
    fun u hu => PickEdrei.split_edreiRInf hx hy hxs hys u hu⟩


/-! ### Multiplier coordinates

The Padé table produces its zero data as *multipliers* `α_j ≥ 0`, a factor `1 + α_j z` carrying a
zero at `-1/α_j` and no zero at all when `α_j = 0`.  `edreiEntirePart` is written in the reciprocal
coordinate `x_i = 1/α_i`, which cannot express a vanishing multiplier, so a symbol with finitely
many zeros has no presentation there.  This section is the same construction in the multiplier
coordinate, where the only hypotheses are nonnegativity and summability.
-/

/-- The polynomial `∏_{i ∈ S}(1 + αᵢ z)`. -/
noncomputable def multiplierPoly (α : ℕ → ℝ) (S : Finset ℕ) : Polynomial ℂ :=
  ∏ i ∈ S, (Polynomial.C ((α i : ℝ) : ℂ) * Polynomial.X + 1)

theorem eval_multiplierPoly (α : ℕ → ℝ) (S : Finset ℕ) (z : ℂ) :
    (multiplierPoly α S).eval z = ∏ i ∈ S, (1 + ((α i : ℝ) : ℂ) * z) := by
  rw [multiplierPoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

/-- **A nonnegative multiplier puts its root on the closed negative ray**, and a vanishing one
contributes no root. -/
theorem rootsInNegRay_multiplierPoly {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i) (S : Finset ℕ) :
    RootsInNegRay (multiplierPoly α S) := by
  intro z hz
  rw [multiplierPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, -, hi⟩ := hz
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one] at hi
  have h1 : ((α i : ℝ) : ℂ) * z = -1 := by linear_combination hi
  have hne : α i ≠ 0 := by
    rintro h0
    rw [h0, Complex.ofReal_zero, zero_mul] at h1
    exact absurd h1.symm (by simp)
  have hc : ((α i : ℝ) : ℂ) ≠ 0 := by simpa using hne
  have hzval : z = -((((α i)⁻¹ : ℝ)) : ℂ) := by
    rw [Complex.ofReal_inv]
    field_simp
    linear_combination h1
  refine ⟨by rw [hzval]; simp, ?_⟩
  rw [hzval]
  simp only [Complex.neg_re, Complex.ofReal_re, neg_nonpos]
  exact inv_nonneg.2 (hα i)

/-- The canonical product in multiplier coordinates, `∏(1 + αᵢ z)`. -/
noncomputable def multiplierProd (α : ℕ → ℝ) (z : ℂ) : ℂ := ∏' i, (1 + ((α i : ℝ) : ℂ) * z)

/-- **The partial products converge to it locally uniformly**, from the summability of the
multipliers alone. -/
theorem tendstoLocallyUniformly_multiplierPartialProd {α : ℕ → ℝ} (hsum : Summable α) :
    TendstoLocallyUniformly
      (fun N z => (multiplierPoly α (Finset.range N)).eval z) (multiplierProd α) Filter.atTop := by
  refine tendstoLocallyUniformly_of_forall_ball fun R => ?_
  have hprod : HasProdLocallyUniformlyOn (fun i (z : ℂ) => 1 + ((α i : ℝ) : ℂ) * z)
      (fun z => ∏' i, (1 + ((α i : ℝ) : ℂ) * z)) (Metric.ball (0 : ℂ) R) := by
    refine Summable.hasProdLocallyUniformlyOn_nat_one_add Metric.isOpen_ball
      (hsum.abs.mul_right R) (.of_forall fun i z hz => ?_) fun i => by fun_prop
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have hre := tendstoLocallyUniformlyOn_comp_tendsto hprod Filter.tendsto_finset_range
  refine (hre.congr fun N z _ => ?_).congr_right fun z _ => rfl
  exact (eval_multiplierPoly α (Finset.range N) z).symm

/-- **The multiplier form of the Edrei entire factor is a member of the class.**  Nothing is assumed
beyond `γ ≥ 0`, `αᵢ ≥ 0` and `∑ αᵢ < ∞`; in particular finitely many zeros are allowed. -/
theorem isNegRayLimit_exp_mul_multiplierProd {γ : ℝ} (hγ : 0 ≤ γ) {α : ℕ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : Summable α) :
    IsNegRayLimit fun z => Complex.exp ((γ : ℂ) * z) * multiplierProd α z := by
  refine isNegRayLimit_of_tendstoLocallyUniformly
    (F := fun N z => Complex.exp ((γ : ℂ) * z) * (multiplierPoly α (Finset.range N)).eval z)
    (fun N => (isNegRayLimit_exp_mul hγ).mul_eval (rootsInNegRay_multiplierPoly hα _)) ?_
  exact tendstoLocallyUniformly_mul_left
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id))
    (tendstoLocallyUniformly_multiplierPartialProd hsum)

theorem isNegRayLimit_multiplierProd {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i) (hsum : Summable α) :
    IsNegRayLimit (multiplierProd α) :=
  (isNegRayLimit_exp_mul_multiplierProd (γ := 0) le_rfl hα hsum).congr fun z => by
    simp

/-! ### The Padé multipliers of the reflected reciprocal

`PadeTable` proves property (P) passes to the coefficient sequence of `1/f(-z)`
(`HasPropertyP.recip`), and bounds that sequence's multipliers by `a₁/a₀`
(`HasPropertyP.tsum_padeBetaLimit_recip_le`).  Those two facts supply every hypothesis of
`isNegRayLimit_exp_mul_multiplierProd` for the multipliers `recipMultiplier a`, with the leftover
`recipExpParam a` as the exponential parameter.  What they do not supply is the identity
`f = e^{γz}∏(1 + αⱼ z)`: that the multipliers of `1/f(-z)` *are* the zero data of `f` is the
representation theorem.  `isNegRayLimit_of_padeMultiplierRepr` is the reduction to exactly that one
identity.
-/

/-- The polynomial `∏_{j<n}(1 + βⱼ z)` of the Padé table, over `ℂ`. -/
theorem multiplierPoly_range_eq_padeSLimitPoly {a : ℕ → ℝ} (h : HasPropertyP a) (n : ℕ) :
    multiplierPoly (padeBetaLimit a) (Finset.range n)
      = (padeSLimitPoly a n).map (algebraMap ℝ ℂ) := by
  rw [h.padeSLimitPoly_eq_prod n, Polynomial.map_prod, multiplierPoly]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X]
  simp [add_comm]

/-- The multipliers Edrei's construction produces for `1/f(-z)`. -/
noncomputable def recipMultiplier (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  padeBetaLimit (fun k => (-1) ^ k * invCoeff a k) j

/-- The exponential parameter the Padé data leaves over: what `a₁/a₀` has left after the
multipliers are subtracted. -/
noncomputable def recipExpParam (a : ℕ → ℝ) : ℝ := a 1 / a 0 - ∑' j, recipMultiplier a j

theorem recipMultiplier_nonneg {a : ℕ → ℝ} (h : HasPropertyP a) (j : ℕ) :
    0 ≤ recipMultiplier a j :=
  h.recip.padeBetaLimit_nonneg j

theorem summable_recipMultiplier {a : ℕ → ℝ} (h : HasPropertyP a) :
    Summable (recipMultiplier a) :=
  h.recip.summable_padeBetaLimit

theorem recipExpParam_nonneg {a : ℕ → ℝ} (h : HasPropertyP a) : 0 ≤ recipExpParam a := by
  rw [recipExpParam, sub_nonneg]
  exact h.tsum_padeBetaLimit_recip_le

/-- **The Padé route to the entire case, with one identity left.**  Every hypothesis of the class
membership is discharged from `PadeTable`; the representation `f = e^{γz}∏(1 + αⱼz)` is the only
input, and it is the representation theorem itself. -/
theorem isNegRayLimit_of_padeMultiplierRepr {a : ℕ → ℝ} (h : HasPropertyP a) {f : ℂ → ℂ}
    (hrep : ∀ z, f z
      = Complex.exp ((recipExpParam a : ℂ) * z) * multiplierProd (recipMultiplier a) z) :
    IsNegRayLimit f :=
  (isNegRayLimit_exp_mul_multiplierProd (recipExpParam_nonneg h) (recipMultiplier_nonneg h)
    (summable_recipMultiplier h)).congr hrep

/-! ### The symbol's own Padé denominators degenerate in the entire case

Read off `a` itself rather than off the reflected reciprocal, the table says nothing: for an entire
symbol every multiplier vanishes and `S^{(∞,n)}` is the constant `1`, so the denominators converge
uniformly on the plane to `1` rather than to `f`.

The route needs one inequality the table does not yet carry, `padeBeta a m (n+1) ≤ padeBeta a m n`.
Dodgson turns it, for `m ≥ 1`, into the third-order statement that the ratios
`A_{m+1}^{(n+1)}/A_m^{(n+1)}` are log-convex --- one order past the log-concavity of
`m ↦ A_m^{(n+1)}` that `IsPF.toeplitzA_log_concave` supplies.
-/

/-- **The finite-`m` coefficient is a sum of `n` multipliers along an antidiagonal of the table.**
Iterating `HasPropertyP.padeBeta_eq_sub`, whose telescoping leaves `S^{(m+n+1,0)}_1 = 0`. -/
theorem padeSCoeff_one_eq_sum_padeBeta {a : ℕ → ℝ} (h : HasPropertyP a) (m n : ℕ) :
    padeSCoeff a m (n + 1) 1 = ∑ j ∈ Finset.range (n + 1), padeBeta a (m + j) (n - j) := by
  induction n generalizing m with
  | zero =>
    have hz : padeSCoeff a (m + 1) 0 1 = 0 := by
      rw [padeSCoeff, padeDCoeff_of_gt a (m + 1) 0 1 (by omega), zero_div]
    have := h.padeBeta_eq_sub m 0
    rw [hz, sub_zero] at this
    simp [← this]
  | succ n ih =>
    have hstep := h.padeBeta_eq_sub m (n + 1)
    have hsh : ∑ j ∈ Finset.range (n + 1), padeBeta a (m + (j + 1)) (n + 1 - (j + 1))
        = ∑ j ∈ Finset.range (n + 1), padeBeta a (m + 1 + j) (n - j) :=
      Finset.sum_congr rfl fun j _ => by
        rw [show m + (j + 1) = m + 1 + j by omega, show n + 1 - (j + 1) = n - j by omega]
    have hR : ∑ j ∈ Finset.range (n + 1 + 1), padeBeta a (m + j) (n + 1 - j)
        = padeSCoeff a (m + 1) (n + 1) 1 + padeBeta a m (n + 1) := by
      rw [Finset.sum_range_succ', hsh, ← ih (m + 1)]
      simp
    rw [hR]
    linarith [hstep]

/-- With the multipliers antitone in `n` from `m₀` on, the coefficient is at most `n` coefficient
ratios, and those ratios are antitone in `m`.  The antidiagonal at `m` uses only indices `≥ m`, so
the hypothesis is needed nowhere below `m₀`. -/
theorem padeSCoeff_one_le_of_antitone {a : ℕ → ℝ} (h : HasPropertyP a) {m₀ : ℕ}
    (hanti : ∀ m n, m₀ ≤ m → padeBeta a m (n + 1) ≤ padeBeta a m n) {m : ℕ} (hm : m₀ ≤ m) (n : ℕ) :
    padeSCoeff a m (n + 1) 1 ≤ (n + 1 : ℕ) * (a (m + 1) / a m) := by
  have hant : ∀ m' : ℕ, m₀ ≤ m' → Antitone fun n' => padeBeta a m' n' := fun m' hm' =>
    antitone_nat_of_succ_le fun n' => hanti m' n' hm'
  rw [padeSCoeff_one_eq_sum_padeBeta h m n]
  calc ∑ j ∈ Finset.range (n + 1), padeBeta a (m + j) (n - j)
      ≤ ∑ _j ∈ Finset.range (n + 1), a (m + 1) / a m := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine ((hant (m + j) (hm.trans (Nat.le_add_right m j))) (Nat.zero_le (n - j))).trans ?_
        simp only [padeBeta_zero]
        exact h.strictAnti_ratio.antitone (Nat.le_add_right m j)
    _ = (n + 1 : ℕ) * (a (m + 1) / a m) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **For an entire symbol the limit denominator is the constant `1`.**  So the Padé denominators
of `a` itself converge to `1`, uniformly on the whole plane, and carry none of `f`.

`hanti` is quantified from `m₀` on rather than everywhere, and that restriction is forced: the
unconditional form is false on genuine property-(P) entire symbols.  For
`e^{z/3}(1+z)(1+z/2)(1+z/4)`, `padeBeta a 2 n` is *increasing* in `n` from `n = 4`, and widening the
zero set pushes the bad region out --- `e^{z/100}` times five root factors violates it at `m = 4`.
No uniform `m₀` serves every symbol, which is why it is a parameter.  Only large `m` is ever used
here, the conclusion being read off a limit as `m → ∞`. -/
theorem padeSLimitPoly_eq_one_of_radius_eq_top {a : ℕ → ℝ} (h : HasPropertyP a)
    (hent : (FormalMultilinearSeries.ofScalars ℝ a).radius = ⊤) {m₀ : ℕ}
    (hanti : ∀ m n, m₀ ≤ m → padeBeta a m (n + 1) ≤ padeBeta a m n) (n : ℕ) :
    padeSLimitPoly a n = 1 := by
  have hβ0 : padeBetaLimit a 0 = 0 := h.radius_eq_top_iff.mp hent
  have hzero : ∀ j, padeBetaLimit a j = 0 := by
    intro j
    have hle : padeSLimit a (j + 1) 1 ≤ 0 := by
      have hbd : ∀ m : ℕ, m₀ ≤ m → padeSLimit a (j + 1) 1 ≤ (j + 1 : ℕ) * (a (m + 1) / a m) :=
        fun m hm =>
          (h.padeSLimit_le m (j + 1) 1).trans (padeSCoeff_one_le_of_antitone h hanti hm j)
      have hlim : Filter.Tendsto (fun m : ℕ => ((j + 1 : ℕ) : ℝ) * (a (m + 1) / a m))
          Filter.atTop (nhds 0) := by
        have := (h.tendsto_coeff_ratio).const_mul (((j + 1 : ℕ) : ℝ))
        rw [hβ0, mul_zero] at this
        exact this
      exact ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨m₀, hbd⟩)
    rw [h.padeSLimit_one (j + 1)] at hle
    have hsum : ∑ i ∈ Finset.range (j + 1), padeBetaLimit a i = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ => h.padeBetaLimit_nonneg i)
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => h.padeBetaLimit_nonneg i)).mp hsum j (Finset.self_mem_range_succ j)
  rw [h.padeSLimitPoly_eq_prod n]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [hzero j]
  simp

/-! ### A growth bound from one ratio inequality

Jensen's formula turns growth along the positive axis into the zeros' counting function, so what the
split consumes is `log f(R) = O(R^σ)` for some `σ < 3/2` --- a statement about `f` on a ray, saying
nothing about where the zeros are.  A single inequality on the coefficients delivers it, with the
whole factor-`3/2` margin to spare.

`NewtonRatio` is that inequality: `(n+1) a_0 a_{n+1} ≤ a_1 a_n`, the coefficient ratio decaying at
rate `1/n` with the Schoenberg--Edrei constant `a_1/a_0` in front.  It gives `n! a_n ≤
a_0(a_1/a_0)^n` and hence `f(R) ≤ a_0 exp((a_1/a_0)R)`, so `σ = 1`.

Two sufficient conditions are recorded, each a *finitary* statement about the coefficients where the
conclusion is asymptotic.  `newtonRatio_of_antidiagonal_antitone` reads it off
`sum_padeBeta_antidiagonal`, the exact partition of `a_1/a_0` into the `n+1` strictly positive Padé
ratios along the antidiagonal `m = 0`: a positive family summing to `a_1/a_0` whose last term is its
least has that term at most the average, and the last term is `a_{n+1}/a_n`.  For `exp` the
antidiagonal is constant, so the partition is where the constant `a_1/a_0` is sharp.
`newtonRatio_of_invRatio_convex` asks instead that `k ↦ a_{k-1}/a_k` be convex --- four consecutive
coefficients per instance, and at `k = 0` it is `a_1² ≥ 2 a_0 a_2`.

Neither is a consequence of `HasPropertyP`, and the obstruction is structural rather than a gap in
the argument.  A symbol `exp(γz)/∏(1-α_i z)` with some `α_i > 0` has every `A_m^{(n)}` strictly
positive and finite radius, so it satisfies property (P) while admitting no growth bound at any
exponent; total positivity gives the ratios' monotone convergence (`HasPropertyP.strictAnti_ratio`)
and entirety gives the limit `0` (`radius_eq_top_iff`), and the *rate* is what neither supplies.  So
the hypothesis below is where an entirety argument has to enter, and the results are exactly as
strong as what supplies it. -/

/-- **The Newton ratio bound**: the coefficient ratio decays at rate `1/n`, with the
Schoenberg--Edrei constant `a_1/a_0` in front.  Written multiplicatively so that no positivity is
needed to state it. -/
def NewtonRatio (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ((n : ℝ) + 1) * (a 0 * a (n + 1)) ≤ a 1 * a n

/-- **The antidiagonal `m = 0` of the Padé table partitions `a_1/a_0`.**  Its `n+1` entries are
strictly positive and sum to `a_1/a_0` whatever `n` is, the last of them being `a_{n+1}/a_n`. -/
theorem sum_padeBeta_antidiagonal {a : ℕ → ℝ} (h : HasPropertyP a) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), padeBeta a j (n - j) = a 1 / a 0 := by
  have hs := padeSCoeff_one_eq_sum_padeBeta h 0 n
  rw [h.padeSCoeff_zero_left_one n] at hs
  simpa using hs.symm

/-- **Newton from the antidiagonal.**  The last entry of a positive family summing to `a_1/a_0` is
at most the average as soon as it is the least entry. -/
theorem newtonRatio_of_antidiagonal_antitone {a : ℕ → ℝ} (h : HasPropertyP a)
    (hanti : ∀ n j : ℕ, j ≤ n → padeBeta a n 0 ≤ padeBeta a j (n - j)) : NewtonRatio a := by
  intro n
  have h0 : (0 : ℝ) < a 0 := h.coeff_pos 0
  have hn : (0 : ℝ) < a n := h.coeff_pos n
  have hcard : ((n : ℝ) + 1) * padeBeta a n 0
      ≤ ∑ j ∈ Finset.range (n + 1), padeBeta a j (n - j) := by
    calc ((n : ℝ) + 1) * padeBeta a n 0
        = ∑ _j ∈ Finset.range (n + 1), padeBeta a n 0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
          hanti n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [sum_padeBeta_antidiagonal h n, padeBeta_zero, ← mul_div_assoc,
    div_le_div_iff₀ hn h0] at hcard
  linarith [hcard]

/-- `a_{k-1}/a_k`, with the value `0` at `k = 0`.  That convention makes convexity at `k = 0` read
as Newton's inequality `a_1² ≥ 2 a_0 a_2`, and it is what turns convexity into a lower bound linear
in `k`. -/
noncomputable def invRatio (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | (k + 1) => a k / a (k + 1)

@[simp] theorem invRatio_zero (a : ℕ → ℝ) : invRatio a 0 = 0 := rfl

@[simp] theorem invRatio_succ (a : ℕ → ℝ) (k : ℕ) : invRatio a (k + 1) = a k / a (k + 1) := rfl

/-- **A convex `invRatio` grows at least linearly.**  Convexity makes the forward differences
nondecreasing, and `invRatio a 0 = 0` makes the telescoped sum at least `n` copies of the first. -/
theorem invRatio_ge_of_convex {a : ℕ → ℝ}
    (hconv : ∀ k : ℕ, 2 * invRatio a (k + 1) ≤ invRatio a k + invRatio a (k + 2)) (n : ℕ) :
    (n : ℝ) * invRatio a 1 ≤ invRatio a n := by
  have hmono : Monotone fun k => invRatio a (k + 1) - invRatio a k := by
    refine monotone_nat_of_le_succ fun k => ?_
    have := hconv k
    change invRatio a (k + 1) - invRatio a k ≤ invRatio a (k + 1 + 1) - invRatio a (k + 1)
    linarith
  have hsum : ∑ k ∈ Finset.range n, (invRatio a (k + 1) - invRatio a k) = invRatio a n := by
    rw [Finset.sum_range_sub fun k => invRatio a k, invRatio_zero, sub_zero]
  rw [← hsum]
  calc (n : ℝ) * invRatio a 1
      = ∑ _k ∈ Finset.range n, (invRatio a (0 + 1) - invRatio a 0) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, invRatio_zero, sub_zero]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hmono (Nat.zero_le k)

/-- **Newton from convexity of `a_{k-1}/a_k`.**  Each instance of the hypothesis involves four
consecutive coefficients. -/
theorem newtonRatio_of_invRatio_convex {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (hconv : ∀ k : ℕ, 2 * invRatio a (k + 1) ≤ invRatio a k + invRatio a (k + 2)) :
    NewtonRatio a := by
  intro n
  have h := invRatio_ge_of_convex hconv (n + 1)
  rw [invRatio_succ, invRatio_succ] at h
  push_cast at h
  rw [← mul_div_assoc, div_le_div_iff₀ (hpos 1) (hpos (n + 1))] at h
  linarith [h]

/-- **The factorial bound.**  `NewtonRatio` iterates to `n! a_n ≤ a_0 (a_1/a_0)^n`, which is the
coefficientwise comparison with `a_0 exp((a_1/a_0) z)`. -/
theorem factorial_mul_le_of_newtonRatio {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n) (h : NewtonRatio a)
    (n : ℕ) : (Nat.factorial n : ℝ) * a n ≤ a 0 * (a 1 / a 0) ^ n := by
  have h0 : (0 : ℝ) < a 0 := hpos 0
  have hq : (0 : ℝ) ≤ a 1 / a 0 := (div_pos (hpos 1) h0).le
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ((n : ℝ) + 1) * a (n + 1) ≤ a 1 / a 0 * a n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h0]
      linarith [h n]
    have hfac : (0 : ℝ) ≤ (Nat.factorial n : ℝ) := by positivity
    calc ((Nat.factorial (n + 1)) : ℝ) * a (n + 1)
        = ((n : ℝ) + 1) * a (n + 1) * (Nat.factorial n : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
      _ ≤ a 1 / a 0 * a n * (Nat.factorial n : ℝ) := mul_le_mul_of_nonneg_right hstep hfac
      _ = a 1 / a 0 * ((Nat.factorial n : ℝ) * a n) := by ring
      _ ≤ a 1 / a 0 * (a 0 * (a 1 / a 0) ^ n) := mul_le_mul_of_nonneg_left ih hq
      _ = a 0 * (a 1 / a 0) ^ (n + 1) := by ring

/-- **Order one along the positive axis.**  Every partial sum of `f(R)` is bounded by
`a_0 exp((a_1/a_0) R)`, so `log f(R) = O(R)` and the exponent is `1` against the ceiling `3/2`. -/
theorem sum_range_mul_pow_le_exp_of_newtonRatio {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (h : NewtonRatio a) {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    ∑ n ∈ Finset.range N, a n * R ^ n ≤ a 0 * Real.exp (a 1 / a 0 * R) := by
  have h0 : (0 : ℝ) < a 0 := hpos 0
  have hq : (0 : ℝ) ≤ a 1 / a 0 := (div_pos (hpos 1) h0).le
  have hterm : ∀ n : ℕ, a n * R ^ n ≤ a 0 * ((a 1 / a 0 * R) ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    have hfacpos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right (factorial_mul_le_of_newtonRatio hpos h n)
      (by positivity : (0 : ℝ) ≤ R ^ n / (Nat.factorial n : ℝ))
    have hleft : (Nat.factorial n : ℝ) * a n * (R ^ n / (Nat.factorial n : ℝ)) = a n * R ^ n := by
      field_simp
    rw [hleft] at hmul
    calc a n * R ^ n ≤ a 0 * (a 1 / a 0) ^ n * (R ^ n / (Nat.factorial n : ℝ)) := hmul
      _ = a 0 * ((a 1 / a 0 * R) ^ n / (Nat.factorial n : ℝ)) := by rw [mul_pow]; ring
  calc ∑ n ∈ Finset.range N, a n * R ^ n
      ≤ ∑ n ∈ Finset.range N, a 0 * ((a 1 / a 0 * R) ^ n / (Nat.factorial n : ℝ)) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = a 0 * ∑ n ∈ Finset.range N, (a 1 / a 0 * R) ^ n / (Nat.factorial n : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ a 0 * Real.exp (a 1 / a 0 * R) :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) N) h0.le

/-- The same bound on the full sum, which is the form Jensen's formula consumes. -/
theorem tsum_mul_pow_le_exp_of_newtonRatio {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n) (h : NewtonRatio a)
    {R : ℝ} (hR : 0 ≤ R) : ∑' n : ℕ, a n * R ^ n ≤ a 0 * Real.exp (a 1 / a 0 * R) :=
  Real.tsum_le_of_sum_range_le (fun n => mul_nonneg (hpos n).le (pow_nonneg hR n))
    fun N => sum_range_mul_pow_le_exp_of_newtonRatio hpos h hR N

/-! ### Axiom footprint

Each guard pins the actual axiom set of the result, so a later reproof that reaches for a stronger
principle fails the build rather than passing quietly. -/

/-- info: 'EdreiClass.summable_div_abs_pickCoord_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_div_abs_pickCoord_of_isNegRayLimit

/-- info: 'EdreiClass.summable_div_pickCoord_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_div_pickCoord_of_isNegRayLimit

/-- info: 'EdreiClass.HasZeroOfOrder.eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasZeroOfOrder.eq_zero

/-- info: 'EdreiClass.pos_pickCoord_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pos_pickCoord_of_isNegRayLimit

/-- info: 'EdreiClass.finite_setOf_le_of_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_setOf_le_of_summable

/-- info: 'EdreiClass.summable_nsmul_inv_of_fiberIndexing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_nsmul_inv_of_fiberIndexing

/-- info: 'EdreiClass.summable_div_abs_pole_of_hasPropertyP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_div_abs_pole_of_hasPropertyP

/-- info: 'EdreiClass.summable_div_abs_pole_of_padeBetaLimit_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_div_abs_pole_of_padeBetaLimit_pos

/-- info: 'EdreiClass.summable_div_abs_pole_of_padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_div_abs_pole_of_padded

/-- info: 'EdreiClass.exists_pole_family_of_hasPropertyP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_pole_family_of_hasPropertyP

/--
info: 'EdreiClass.summable_div_abs_pole_of_forall_padeBetaLimit_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_div_abs_pole_of_forall_padeBetaLimit_eq_zero

/-- info: 'EdreiClass.exists_pole_family_of_isPF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_pole_family_of_isPF

/-- info: 'EdreiClass.exists_pole_family_or_degenerate_of_isPF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_pole_family_or_degenerate_of_isPF

/--
info: 'EdreiClass.pos_and_summable_div_abs_pickCoord_of_isNegRayLimit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pos_and_summable_div_abs_pickCoord_of_isNegRayLimit

/-- info: 'EdreiClass.tsum_div_abs_pickCoord_le_coeff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tsum_div_abs_pickCoord_le_coeff_one

/-- info: 'EdreiClass.hasSum_split_edreiRInf_of_isPF_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasSum_split_edreiRInf_of_isPF_of_isNegRayLimit

/-- info: 'EdreiClass.countable_setOf_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms countable_setOf_eq_zero

/-- info: 'EdreiClass.exists_injective_pos_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_injective_pos_covering

/-- info: 'EdreiClass.HasZeroOfOrder.ne_zero_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasZeroOfOrder.ne_zero_of_eq_zero

/-- info: 'EdreiClass.tsum_div_abs_pickCoord_le_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tsum_div_abs_pickCoord_le_deriv

/-- info: 'EdreiClass.exists_zero_family_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_zero_family_of_isNegRayLimit

/-- info: 'EdreiClass.isNegRayLimit_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isNegRayLimit_one_add

/-- info: 'EdreiClass.not_exists_zero_enumeration_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_exists_zero_enumeration_one_add

/-- info: 'EdreiClass.edreiEntirePart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edreiEntirePart_zero

/-- info: 'EdreiClass.edreiEntirePart_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edreiEntirePart_eq_zero

/-- info: 'EdreiClass.summable_inv_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_inv_two_pow

/-- info: 'EdreiClass.exists_isNegRayLimit_infinite_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_isNegRayLimit_infinite_zeros

/-- info: 'EdreiClass.exists_split_edreiRInf_of_isPF_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_split_edreiRInf_of_isPF_of_isNegRayLimit

/-- info: 'EdreiClass.exists_zero_family_infinite_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_zero_family_infinite_support

/-- info: 'EdreiClass.rootsInNegRay_multiplierPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rootsInNegRay_multiplierPoly

/-- info: 'EdreiClass.tendstoLocallyUniformly_multiplierPartialProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendstoLocallyUniformly_multiplierPartialProd

/-- info: 'EdreiClass.isNegRayLimit_exp_mul_multiplierProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isNegRayLimit_exp_mul_multiplierProd

/-- info: 'EdreiClass.isNegRayLimit_multiplierProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isNegRayLimit_multiplierProd

/-- info: 'EdreiClass.multiplierPoly_range_eq_padeSLimitPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms multiplierPoly_range_eq_padeSLimitPoly

/-- info: 'EdreiClass.isNegRayLimit_of_padeMultiplierRepr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isNegRayLimit_of_padeMultiplierRepr

/-- info: 'EdreiClass.padeSCoeff_one_eq_sum_padeBeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeSCoeff_one_eq_sum_padeBeta

/-- info: 'EdreiClass.padeSLimitPoly_eq_one_of_radius_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeSLimitPoly_eq_one_of_radius_eq_top

/-- info: 'EdreiClass.sum_padeBeta_antidiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_padeBeta_antidiagonal

/-- info: 'EdreiClass.newtonRatio_of_antidiagonal_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms newtonRatio_of_antidiagonal_antitone

/-- info: 'EdreiClass.invRatio_ge_of_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms invRatio_ge_of_convex

/-- info: 'EdreiClass.newtonRatio_of_invRatio_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms newtonRatio_of_invRatio_convex

/-- info: 'EdreiClass.factorial_mul_le_of_newtonRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms factorial_mul_le_of_newtonRatio

/-- info: 'EdreiClass.sum_range_mul_pow_le_exp_of_newtonRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_range_mul_pow_le_exp_of_newtonRatio

/-- info: 'EdreiClass.tsum_mul_pow_le_exp_of_newtonRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tsum_mul_pow_le_exp_of_newtonRatio

end EdreiClass
