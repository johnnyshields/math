/-
# The `k`-fold residue decomposition of the staircase integral

Formalizes the contour deformation in the proof of `thm:exterior-cluster` (iii)
of `../shields-2026-exterior-sinc-hierarchies.tex`: each of the `k` variables of
`eq:andreief-staircase` is moved from `|t_a| = ρ` out to `|t_a| = R`, past the
selected pole cluster, so that the integral becomes a sum over the subsets of
variables that took a residue.

The coupling `Δ(t)^2` is a polynomial, so it is a finite sum of products of
one-variable functions, and the `k`-fold integral collapses to
\[
  \int\cdots\int\Delta(t)^2\prod_a G(t_a)t_a^{e}\,dt_a
  =\sum_{\sigma,\tau}\varepsilon_\sigma\varepsilon_\tau
    \prod_a\oint G(t)\,t^{\sigma(a)+\tau(a)+e}\,dt .
\]
Each factor is a *one-variable* contour integral, so the deformation is
`ResidueDeform.circleIntegral_deform_of_simplePoles` applied slot by slot, and
the subset sum is `∏_a(\text{outer}_a+\text{residue}_a)` expanded by
distributivity.

Resumming `σ, τ` against an assignment `φ` of poles to slots returns
`Δ(a∘φ)^2`, which vanishes when `φ` repeats a pole — the paper's remark that the
double zero of `Δ(t)^2` annihilates a repeated assignment — and the `k!`
injective assignments are equal, canceling the `1/k!` of
`eq:andreief-staircase`.  The resulting leading term is `eq:exterior-amplitude`,
sign included: `(-2\pi i)^k k!` against the Andréief prefactor
`(-1)^{k(k-1)/2}/(k!(2\pi i)^k)` gives `(-1)^{k(k+1)/2}`.

Specialized to the pencil symbol `G = (1-zh)^{-1}`, the residues are
`1/(zf'(t_i))` and the leading term is `eq:exterior-amplitude` times
`𝔯_k(z)^{-n}` with nothing left unidentified.

The tail is bounded two ways.  The per-slot route
(`norm_cluster_tail_geom_of_order`) is geometric but against the residue slot
scale `c_Y^k`, which carries `s₀^{ke}` where the leading term carries
`\prod_i|a_i|^e`; the two differ by `\prod_i(|a_i|/s₀)^{n+k}`, so that bound is
the paper's `1+O(q^n)` only when the selected moduli are equal.  The
**pole-resolved** route removes that gap.  A slot left on the
outer contour carries an integral rather than a monomial, so the `σ,τ` sum cannot
collapse; and pulling the `ℓ` integrals out means reindexing a subset of `Fin k`.
Both go away at once by writing a *residue* slot as a contour integral too, with
the dummy factor `-z^{-1}`: its integral over `|z| = R` is exactly the slot's
value, so every slot is a contour integral over the same circle,
`circleIntegralPow_prod` assembles all `k` with no reindexing, and at a fixed
point of the polycircle every slot is a finite superposition of monomials.
`tail_term_eq_mixed` is the resulting form: one `k`-fold integral whose integrand
is the Andréief sum over assignments with `Δ` at the *mixed* point set — the paper's
`Δ(S ∪ \{u\})^2`.  Two things follow: an assignment repeating a pole is annihilated
(`vandermondeProd_mixPoint_eq_zero`), which the per-slot bound had lost, and each surviving term is
compared with a residue at *its own* pole, giving `((s/R)^{-e})^{|T|}` against the leading term's
own power product (`prod_norm_mixPoint_zpow_le`, `norm_mixed_term_le_order`).
That is `(s/R)^{(n+k)|T|}` at `e = -n-k`, one factor per variable left outside.

Summing those bounds over the assignments and over the nonempty `T` gives
`relative_error_le_geom_fixed_z`, `eq:exterior-determinant-asymptotic` at the `z`
where the data is given: the relative error against the leading term is at most
an explicit constant times `(s/R)^{n+k}`, the power product `\prod_i|a_i|^{-n-k}`
canceling between the two sides.  The constant is crude but every factor is
named — `2^k` subsets, `k^k` assignments, `(2\pi R)^k` from the ML bound,
`(2R)^{k(k-1)}` from the mixed Vandermonde, `\max(M, B/R)^k` from the slot
weights, against `k!(2\pi)^k` and the leading term's own modulus.  It decays
geometrically exactly when `s < R`.

What is **not** here: uniformity over a compact `K ⊂ Ω_r` with a single `q_K`;
the derivative estimate; and the collision case of `lem:packet-regularization`,
where two selected roots coalesce and the poles stop being simple.  Everything
proved here is at one `z`, for a cluster of `k` distinct simple poles in the
annulus.

Sorry-free and axiom-clean.
-/
import ExtSinc.ContourFubini
import ExtSinc.ResidueDeform

open scoped Real BigOperators
open MeasureTheory Complex Metric Set Filter Topology

namespace ExtSinc

/-! ### The Leibniz exponents of `Δ(t)^2` -/

/-- The exponent carried by slot `j` in the Leibniz expansion of `Δ(t)^2`,
shifted by the common exponent `e` of `eq:andreief-staircase`. -/
def permPairExp {k : ℕ} (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) (e : ℤ) (j : Fin k) : ℤ :=
  ((p.1 j).val : ℤ) + ((p.2 j).val : ℤ) + e

/-- The Andréief double sum attached to one one-variable functional per slot.
Taking `L j m = \oint G(t)t^m\,dt` for every `j` gives the `k`-fold integral of
`Δ(t)^2\prod_aG(t_a)t_a^e`; taking different functionals in different slots is
what the subset decomposition produces. -/
noncomputable def permPairSum {k : ℕ} (e : ℤ) (L : Fin k → ℤ → ℂ) : ℂ :=
  ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
    ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
      * ∏ j, L j (permPairExp p e j)

/-- **The square of the Vandermonde product is a polynomial**, written out in the
monomial basis by expanding both Leibniz sums. -/
theorem vandermondeProd_sq_eq_sum {k : ℕ} (t : Fin k → ℂ) :
    vandermondeProd t ^ 2
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
            * ∏ j, t j ^ ((p.1 j).val + (p.2 j).val) := by
  rw [sq, ← sum_sign_prod_pow t, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (∏ j, t j ^ ((p.1 j).val + (p.2 j).val))
      = (∏ j, t j ^ ((p.1 j).val)) * ∏ j, t j ^ ((p.2 j).val) from by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => pow_add (t j) _ _]
  ring

/-- The same expansion with a slot weight `w` and the common exponent `e` folded
in, valid where every coordinate is nonzero so that the powers split. -/
theorem vandermondeProd_sq_mul_prod_zpow {k : ℕ} {t : Fin k → ℂ} (ht : ∀ j, t j ≠ 0)
    (w : Fin k → ℂ) (e : ℤ) :
    vandermondeProd t ^ 2 * ∏ j, w j * t j ^ e
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
            * ∏ j, w j * t j ^ permPairExp p e j := by
  rw [vandermondeProd_sq_eq_sum t, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  rw [permPairExp, show (((p.1 j).val : ℤ) + ((p.2 j).val : ℤ) + e)
      = (((p.1 j).val + (p.2 j).val : ℕ) : ℤ) + e by push_cast; ring,
    zpow_add₀ (ht j), zpow_natCast]
  ring

/-! ### The `k`-fold integral as a double sum of one-variable integrals -/

/-- **The coupling factors after expansion.**  `Δ(t)^2` is a polynomial, so the
`k`-fold contour integral of `Δ(t)^2\prod_aG(t_a)t_a^e` is a finite double sum
over pairs of permutations of *products of one-variable* contour integrals.
This is what makes the deformation of `thm:exterior-cluster` (iii) a slot-by-slot
application of the one-variable residue theorem. -/
theorem circleIntegralPow_vandermondeSq {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {G : ℂ → ℂ}
    (hG : ContinuousOn G (Metric.sphere 0 ρ)) (e : ℤ) :
    circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2 * ∏ a, G (t a) * t a ^ e)
      = permPairSum e fun _ : Fin k => fun m : ℤ => ∮ z in C(0, ρ), G z * z ^ m := by
  have hcong : circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2 * ∏ a, G (t a) * t a ^ e)
      = circleIntegralPow k ρ (fun t => ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
            * ∏ j, G (t j) * t j ^ permPairExp p e j) :=
    circleIntegralPow_congr fun t ht =>
      vandermondeProd_sq_mul_prod_zpow
        (fun j => ne_zero_of_mem_polyCircle hρ.ne' ht j) (fun j => G (t j)) e
  rw [hcong, circleIntegralPow_finset_sum Finset.univ _ fun p _ =>
    (CircleIntegrablePow.of_continuousOn
      (continuousOn_polyCircle_prod hρ hG (permPairExp p e))).const_mul _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [circleIntegralPow_const_mul,
    circleIntegralPow_prod ρ fun j z => G z * z ^ permPairExp p e j]

/-! ### Distributing the deformation over the slots -/

/-- **The subset decomposition.**  When each slot's functional splits into two
pieces — an outer contour integral and a residue sum — the double sum expands
over the subsets of slots that took the first piece.  This is the paper's sum
over `0 ≤ ℓ ≤ k` and `S ⊂ E_k(z)` with `|S| = k - ℓ`. -/
theorem permPairSum_add {k : ℕ} (e : ℤ) (X Y : Fin k → ℤ → ℂ) :
    permPairSum e (fun j m => X j m + Y j m)
      = ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
          permPairSum e fun j m => if j ∈ T then X j m else Y j m := by
  classical
  unfold permPairSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg _ ?_
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h1 : (Finset.univ.filter fun j : Fin k => j ∈ T) = T := by ext j; simp
  have h2 : (Finset.univ.filter fun j : Fin k => j ∉ T) = Finset.univ \ T := by ext j; simp
  rw [Finset.prod_ite, h1, h2]

/-! ### The term in which every slot takes a residue -/

/-- **The residue selection.**  With every slot on a residue, resumming the
Leibniz double sum against an assignment `φ` of poles to slots returns
`Δ(a∘φ)^2`.  An assignment repeating a pole gives a Vandermonde product with two
equal entries, hence zero — the paper's double zero of `Δ(t)^2` on `t_a = t_b` —
and the `k!` injective assignments are equal, which is what cancels the `1/k!`
of `eq:andreief-staircase`.  The value is `eq:exterior-amplitude` up to the
prefactor. -/
theorem permPairSum_residue {k : ℕ} (c : ℂ) (a b : Fin k → ℂ) (ha : ∀ i, a i ≠ 0) (e : ℤ) :
    permPairSum e (fun _ : Fin k => fun m : ℤ => c * ∑ i, b i * a i ^ m)
      = c ^ k * (Nat.factorial k : ℂ) * (vandermondeProd a ^ 2 * ∏ i, b i * a i ^ e) := by
  classical
  set f : (Fin k → Fin k) → ℂ :=
    fun φ => vandermondeProd (a ∘ φ) ^ 2 * ∏ j, b (φ j) * a (φ j) ^ e with hf
  -- expand each slot's residue sum into an assignment of poles to slots
  have hslot : ∀ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      (∏ j, c * ∑ i, b i * a i ^ permPairExp p e j)
        = c ^ k * ∑ φ : Fin k → Fin k, ∏ j, b (φ j) * a (φ j) ^ permPairExp p e j := by
    intro p
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine congrArg _ ?_
    rw [Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin k)))
      fun j i => b i * a i ^ permPairExp p e j, Fintype.piFinset_univ]
  -- for a fixed assignment the double sum reassembles the Vandermonde square
  have hresum : ∀ φ : Fin k → Fin k,
      (∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
            * ∏ j, b (φ j) * a (φ j) ^ permPairExp p e j) = f φ := by
    intro φ
    exact (vandermondeProd_sq_mul_prod_zpow (t := a ∘ φ) (fun j => ha (φ j))
      (fun j => b (φ j)) e).symm
  -- a repeated pole is annihilated by the double zero of the Vandermonde square
  have hzero : ∀ φ : Fin k → Fin k, ¬ Function.Bijective φ → f φ = 0 := by
    intro φ hφ
    have hnotinj : ¬ Function.Injective φ := fun h =>
      hφ ⟨h, (Finite.injective_iff_bijective.mp h).2⟩
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, φ i = φ j ∧ i ≠ j := by
      by_contra hcon
      refine hnotinj fun i j h => ?_
      by_contra hne
      exact hcon ⟨i, j, h, hne⟩
    have hvan : vandermondeProd (a ∘ φ) = 0 := by
      rw [vandermondeProd_eq_det]
      exact Matrix.det_vandermonde_eq_zero_iff.mpr ⟨i, j, congrArg a hij, hne⟩
    rw [hf]
    simp [hvan]
  -- the injective assignments are the permutations, and all give the same value
  have hperm : ∀ σ : Equiv.Perm (Fin k), f (⇑σ) = f id := by
    intro σ
    have hsgn : (((Equiv.Perm.sign σ : ℤ)) : ℂ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
    have hv : vandermondeProd (a ∘ ⇑σ) ^ 2 = vandermondeProd a ^ 2 := by
      rw [vandermondeProd_comp_perm a σ, mul_pow, hsgn, one_mul]
    rw [hf]
    simp only [hv]
    rw [Equiv.prod_comp σ fun i => b i * a i ^ e]
    simp
  have hsum : (∑ φ : Fin k → Fin k, f φ) = (Nat.factorial k : ℂ) * f id := by
    let emb : Equiv.Perm (Fin k) ↪ (Fin k → Fin k) :=
      ⟨fun σ => (⇑σ : Fin k → Fin k), fun σ σ' h => Equiv.ext fun x => congrFun h x⟩
    have himg : ∑ φ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).map emb, f φ
        = ∑ σ : Equiv.Perm (Fin k), f (emb σ) := Finset.sum_map _ _ _
    have hsub : ∑ φ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).map emb, f φ
        = ∑ φ : Fin k → Fin k, f φ := by
      refine Finset.sum_subset (Finset.subset_univ _) fun φ _ hφ => hzero φ ?_
      intro hbij
      exact hφ (Finset.mem_map.mpr ⟨Equiv.ofBijective φ hbij, Finset.mem_univ _, rfl⟩)
    rw [← hsub, himg]
    calc ∑ σ : Equiv.Perm (Fin k), f (emb σ) = ∑ _σ : Equiv.Perm (Fin k), f id :=
          Finset.sum_congr rfl fun σ _ => hperm σ
      _ = (Nat.factorial k : ℂ) * f id := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  -- assemble
  have hunfold : permPairSum e (fun _ : Fin k => fun m : ℤ => c * ∑ i, b i * a i ^ m)
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
            * ∏ j, c * ∑ i, b i * a i ^ permPairExp p e j := rfl
  calc permPairSum e (fun _ : Fin k => fun m : ℤ => c * ∑ i, b i * a i ^ m)
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k), ∑ φ : Fin k → Fin k,
          c ^ k * (((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
            * ∏ j, b (φ j) * a (φ j) ^ permPairExp p e j) := by
        rw [hunfold]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hslot p, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun φ _ => by ring
    _ = ∑ φ : Fin k → Fin k, ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          c ^ k * (((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
            * ∏ j, b (φ j) * a (φ j) ^ permPairExp p e j) := Finset.sum_comm
    _ = c ^ k * ∑ φ : Fin k → Fin k, f φ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [← Finset.mul_sum, hresum φ]
    _ = c ^ k * (Nat.factorial k : ℂ) * (vandermondeProd a ^ 2 * ∏ i, b i * a i ^ e) := by
        rw [hsum, hf]
        simp only [Function.comp_id, id_eq]
        ring


/-! ### Deforming one slot past the cluster -/

/-- **The one-variable deformation with a monomial weight.**  Moving the contour
of `\oint G(z)z^m\,dz` from `|z| = ρ` out to `|z| = R` past a finite set of
simple poles of `G` picks up `2\pi i\sum_i b_ia_i^m`: the weight `z^m` is regular
on the closed annulus, so it multiplies each residue by the pole's own power.
Every slot of the expanded staircase integral is of this shape. -/
theorem circleIntegral_zpow_deform {ι : Type*} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) {G : ℂ → ℂ} (S : Finset ι) (a b : ι → ℂ)
    (hinj : Set.InjOn a (S : Set ι))
    (hin : ∀ i ∈ S, ρ < ‖a i‖ ∧ ‖a i‖ < R)
    (hGcont : ContinuousOn G ((closedBall 0 R \ ball 0 ρ) \ a '' (S : Set ι)))
    (hGdiff : DifferentiableOn ℂ G ((ball 0 R \ closedBall 0 ρ) \ a '' (S : Set ι)))
    (hGres : ∀ i ∈ S, Tendsto (fun z => (z - a i) * G z) (𝓝[≠] (a i)) (𝓝 (b i)))
    (m : ℤ) :
    (∮ z in C(0, ρ), G z * z ^ m)
      = (∮ z in C(0, R), G z * z ^ m) - 2 * π * I * ∑ i ∈ S, b i * a i ^ m := by
  classical
  have hzero : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 ρ, z ≠ 0 := by
    intro z hz h0
    have hb := hz.2
    rw [mem_ball, dist_zero_right, h0, norm_zero] at hb
    exact hb hρ
  have hane : ∀ i ∈ S, a i ≠ 0 := by
    intro i hi h0
    have hlt := (hin i hi).1
    rw [h0, norm_zero] at hlt
    exact absurd hlt (not_lt.mpr hρ.le)
  have hcont : ContinuousOn (fun z : ℂ => G z * z ^ m)
      ((closedBall 0 R \ ball 0 ρ) \ a '' (S : Set ι)) :=
    hGcont.mul (ContinuousOn.zpow₀ continuousOn_id _ fun z hz => Or.inl (hzero z hz.1))
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => G z * z ^ m)
      ((ball 0 R \ closedBall 0 ρ) \ a '' (S : Set ι)) := by
    refine hGdiff.mul fun z hz => ?_
    have hzne : z ≠ 0 := hzero z ⟨ball_subset_closedBall hz.1.1,
      fun hb => hz.1.2 (ball_subset_closedBall hb)⟩
    exact (differentiableAt_id.zpow (Or.inl hzne)).differentiableWithinAt
  have hres : ∀ i ∈ S, Tendsto (fun z => (z - a i) * (G z * z ^ m)) (𝓝[≠] (a i))
      (𝓝 (b i * a i ^ m)) := by
    intro i hi
    have hzp : Tendsto (fun z : ℂ => z ^ m) (𝓝[≠] (a i)) (𝓝 (a i ^ m)) :=
      (ContinuousAt.zpow₀ continuousAt_id _ (Or.inl (hane i hi))).tendsto.mono_left
        nhdsWithin_le_nhds
    exact (((hGres i hi).mul hzp)).congr fun z => by ring
  rw [circleIntegral_deform_of_simplePoles (g := fun z => G z * z ^ m) hρ hρR S a
    (fun i => b i * a i ^ m) hinj hin hcont hdiff hres]
  ring

/-! ### The decomposition -/

/-- **The `k`-fold residue decomposition.**  Paper §6, the contour deformation in
the proof of `thm:exterior-cluster` (iii): each of the `k` variables of
`eq:andreief-staircase` moves from `|t_a| = ρ` out to `|t_a| = R`, past the
cluster `a` of `k` distinct simple poles of `G`.  The integral splits into the
term where every variable took a residue — `eq:exterior-amplitude` times the
prefactor, with the `k!` already canceled against the assignments — and one term
per nonempty set `T` of variables left on the outer contour. -/
theorem circleIntegralPow_cluster_split {k : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {G : ℂ → ℂ} (a b : Fin k → ℂ) (hinj : Function.Injective a)
    (hin : ∀ i, ρ < ‖a i‖ ∧ ‖a i‖ < R)
    (hGcont : ContinuousOn G ((closedBall 0 R \ ball 0 ρ) \ Set.range a))
    (hGdiff : DifferentiableOn ℂ G ((ball 0 R \ closedBall 0 ρ) \ Set.range a))
    (hGres : ∀ i, Tendsto (fun z => (z - a i) * G z) (𝓝[≠] (a i)) (𝓝 (b i)))
    (e : ℤ) :
    circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2 * ∏ j, G (t j) * t j ^ e)
      = (-(2 * π * I)) ^ k * (Nat.factorial k : ℂ)
          * (vandermondeProd a ^ 2 * ∏ i, b i * a i ^ e)
        + ∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
            permPairSum e fun j m => if j ∈ T then (∮ z in C(0, R), G z * z ^ m)
              else -(2 * π * I) * ∑ i, b i * a i ^ m := by
  classical
  have hrange : a '' ((Finset.univ : Finset (Fin k)) : Set (Fin k)) = Set.range a := by
    rw [Finset.coe_univ, Set.image_univ]
  have hane : ∀ i, a i ≠ 0 := by
    intro i h0
    have hlt := (hin i).1
    rw [h0, norm_zero] at hlt
    exact absurd hlt (not_lt.mpr hρ.le)
  -- the inner circle lies in the annulus and misses every pole
  have hsub : sphere (0 : ℂ) ρ ⊆ (closedBall 0 R \ ball 0 ρ) \ Set.range a := by
    intro z hz
    have hzn : ‖z‖ = ρ := by simpa [Complex.dist_eq] using hz
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [mem_closedBall, dist_zero_right, hzn]; exact hρR
    · simp only [mem_ball, dist_zero_right, hzn]; exact lt_irrefl ρ
    · rintro ⟨i, rfl⟩
      exact absurd hzn (ne_of_gt (hin i).1)
  have hGρ : ContinuousOn G (sphere 0 ρ) := hGcont.mono hsub
  -- each slot's coefficient integral splits into an outer integral and a residue sum
  have hsplit : ∀ m : ℤ, (∮ z in C(0, ρ), G z * z ^ m)
      = (∮ z in C(0, R), G z * z ^ m) + -(2 * π * I) * ∑ i, b i * a i ^ m := by
    intro m
    have h := circleIntegral_zpow_deform hρ hρR (Finset.univ : Finset (Fin k)) a b
      hinj.injOn (fun i _ => hin i)
      (by rw [hrange]; exact hGcont) (by rw [hrange]; exact hGdiff)
      (fun i _ => hGres i) m
    rw [h]; ring
  have hfun : (fun _ : Fin k => fun m : ℤ => ∮ z in C(0, ρ), G z * z ^ m)
      = fun j : Fin k => fun m : ℤ =>
          (fun _ : Fin k => fun m : ℤ => ∮ z in C(0, R), G z * z ^ m) j m
            + (fun _ : Fin k => fun m : ℤ => -(2 * π * I) * ∑ i, b i * a i ^ m) j m := by
    funext j m
    exact hsplit m
  rw [circleIntegralPow_vandermondeSq hρ hGρ e, hfun, permPairSum_add,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (Finset.univ : Finset (Fin k)))]
  refine congrArg₂ _ ?_ rfl
  have hempty : (fun j : Fin k => fun m : ℤ =>
        if j ∈ (∅ : Finset (Fin k)) then (∮ z in C(0, R), G z * z ^ m)
        else -(2 * π * I) * ∑ i, b i * a i ^ m)
      = fun _ : Fin k => fun m : ℤ => -(2 * π * I) * ∑ i, b i * a i ^ m := by
    funext j m
    simp
  rw [hempty, permPairSum_residue (-(2 * π * I)) a b hane e]


/-! ### The staircase minor -/

private theorem triangle_add (k : ℕ) : k * (k - 1) / 2 + k = k * (k + 1) / 2 := by
  have h1 : ∑ i ∈ Finset.range k, i = k * (k - 1) / 2 := Finset.sum_range_id k
  have h2 : ∑ i ∈ Finset.range (k + 1), i = (k + 1) * (k + 1 - 1) / 2 :=
    Finset.sum_range_id (k + 1)
  rw [Finset.sum_range_succ, h1, Nat.add_sub_cancel] at h2
  rw [h2, Nat.mul_comm (k + 1) k]

private theorem lead_coeff_simp (k : ℕ) (w F V s : ℂ) (hw : w ≠ 0) (hF : F ≠ 0) :
    s / (F * w ^ k) * ((-w) ^ k * F * V) = s * (-1 : ℂ) ^ k * V := by
  rw [neg_pow]
  field_simp

/-- **The staircase minor split at the selected cluster.**  Paper §6,
`thm:exterior-cluster` (iii): combining `eq:andreief-staircase` with the residue
decomposition, the leading term is `eq:exterior-amplitude` — sign included, since
`(-2\pi i)^kk!` against the Andréief prefactor `(-1)^{k(k-1)/2}/(k!(2\pi i)^k)`
leaves `(-1)^{k(k-1)/2+k}=(-1)^{k(k+1)/2}`.  With `e = -n-k`, `b_i` the residue of
`G` at `a_i` and `𝔯_k = \prod_ia_i`, the term is
`(-1)^{k(k+1)/2}\Delta(a)^2\prod_ib_ia_i^{-k}` times `𝔯_k^{-n}`. -/
theorem det_staircase_cluster_split {k : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {G : ℂ → ℂ} (a b : Fin k → ℂ) (hinj : Function.Injective a)
    (hin : ∀ i, ρ < ‖a i‖ ∧ ‖a i‖ < R)
    (hGcont : ContinuousOn G ((closedBall 0 R \ ball 0 ρ) \ Set.range a))
    (hGdiff : DifferentiableOn ℂ G ((ball 0 R \ closedBall 0 ρ) \ Set.range a))
    (hGres : ∀ i, Tendsto (fun z => (z - a i) * G z) (𝓝[≠] (a i)) (𝓝 (b i)))
    {B : ℤ → ℂ} (hB : ∀ m : ℤ, B m = (2 * π * I)⁻¹ * ∮ z in C(0, ρ), G z * z ^ (-m - 1))
    (n : ℤ) :
    (Matrix.of fun i j : Fin k => B (n - (i.val : ℤ) + (j.val : ℤ))).det
      = (-1) ^ (k * (k + 1) / 2) * (vandermondeProd a ^ 2 * ∏ i, b i * a i ^ (-n - (k : ℤ)))
        + (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
          * ∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
              permPairSum (-n - (k : ℤ)) fun j m =>
                if j ∈ T then (∮ z in C(0, R), G z * z ^ m)
                else -(2 * π * I) * ∑ i, b i * a i ^ m := by
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsub : sphere (0 : ℂ) ρ ⊆ (closedBall 0 R \ ball 0 ρ) \ Set.range a := by
    intro z hz
    have hzn : ‖z‖ = ρ := by simpa [Complex.dist_eq] using hz
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [mem_closedBall, dist_zero_right, hzn]; exact hρR
    · simp only [mem_ball, dist_zero_right, hzn]; exact lt_irrefl ρ
    · rintro ⟨i, rfl⟩
      exact absurd hzn (ne_of_gt (hin i).1)
  rw [det_staircase_eq_circleIntegralPow n hρ (hGcont.mono hsub) hB,
    circleIntegralPow_cluster_split hρ hρR a b hinj hin hGcont hGdiff hGres (-n - (k : ℤ)),
    mul_add]
  refine congrArg₂ _ ?_ rfl
  have hsign : ((-1 : ℂ)) ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k * (k + 1) / 2) := by
    rw [← pow_add, triangle_add]
  rw [← hsign]
  exact lead_coeff_simp k (2 * π * I) (Nat.factorial k)
    (vandermondeProd a ^ 2 * ∏ i, b i * a i ^ (-n - (k : ℤ)))
    ((-1) ^ (k * (k - 1) / 2)) hπ hfac

/-! ### The tail left on the outer contour -/

/-- Modulus of the Andréief double sum from a slot-wise bound.  There are
`(k!)^2` terms and each is a product of `k` bounded factors; the two signs have
modulus one. -/
theorem norm_permPairSum_le {k : ℕ} (e : ℤ) (L : Fin k → ℤ → ℂ) (c : Fin k → ℝ)
    (hc : ∀ (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) (j : Fin k),
      ‖L j (permPairExp p e j)‖ ≤ c j) :
    ‖permPairSum e L‖ ≤ (Nat.factorial k : ℝ) ^ 2 * ∏ j, c j := by
  have hsgn : ∀ σ : Equiv.Perm (Fin k), ‖(((Equiv.Perm.sign σ : ℤ)) : ℂ)‖ = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
  have hterm : ∀ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      ‖((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
        * ∏ j, L j (permPairExp p e j)‖ ≤ ∏ j, c j := by
    intro p
    rw [norm_mul, norm_mul, hsgn p.1, hsgn p.2, one_mul, one_mul, norm_prod]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hc p j
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => hterm p).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin]
  refine le_of_eq ?_
  push_cast
  ring

/-- **The tail bound.**  Every term of the decomposition other than the leading
one leaves at least one variable on the outer contour, and is bounded by the
product of the slot bounds.  Summing over the nonempty subsets gives
`(k!)^2\bigl((c_X+c_Y)^k-c_Y^k\bigr)`, which is `O(c_X)` relative to `c_Y^k` when
`c_X` is the small one — in the paper `c_X/c_Y` is `(s_k/R)^n`. -/
theorem norm_permPairSum_outer_sum_le {k : ℕ} (e : ℤ) (X Y : ℤ → ℂ) (cX cY : ℝ)
    (hX : ∀ (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) (j : Fin k),
      ‖X (permPairExp p e j)‖ ≤ cX)
    (hY : ∀ (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) (j : Fin k),
      ‖Y (permPairExp p e j)‖ ≤ cY) :
    ‖∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
        permPairSum e fun j m => if j ∈ T then X m else Y m‖
      ≤ (Nat.factorial k : ℝ) ^ 2 * ((cX + cY) ^ k - cY ^ k) := by
  classical
  have hpow : (∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
      ∏ j, (if j ∈ T then cX else cY)) = (cX + cY) ^ k := by
    have h0 : ∏ _j : Fin k, (cX + cY) = (cX + cY) ^ k := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← h0, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    have h1 : (Finset.univ.filter fun j : Fin k => j ∈ T) = T := by ext j; simp
    have h2 : (Finset.univ.filter fun j : Fin k => j ∉ T) = Finset.univ \ T := by ext j; simp
    rw [Finset.prod_ite, h1, h2]
  have herase : (∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
      ∏ j, (if j ∈ T then cX else cY)) = (cX + cY) ^ k - cY ^ k := by
    have hsum := Finset.add_sum_erase _ (fun T : Finset (Fin k) => ∏ j, (if j ∈ T then cX else cY))
      (Finset.empty_mem_powerset (Finset.univ : Finset (Fin k)))
    rw [hpow] at hsum
    have hnil : (∏ _j : Fin k, (if (_j : Fin k) ∈ (∅ : Finset (Fin k)) then cX else cY))
        = cY ^ k := by
      simp [Finset.prod_const, Finset.card_univ]
    rw [hnil] at hsum
    linarith
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
      ‖permPairSum e fun j m => if j ∈ T then X m else Y m‖
        ≤ (Nat.factorial k : ℝ) ^ 2 * ∏ j, (if j ∈ T then cX else cY) := by
    intro T _
    refine norm_permPairSum_le e _ (fun j => if j ∈ T then cX else cY) fun p j => ?_
    by_cases h : j ∈ T
    · simpa [h] using hX p j
    · simpa [h] using hY p j
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum, herase]


/-! ### The amplitude `eq:exterior-amplitude` -/

/-- **The residue of the pencil symbol at a selected root.**  `G = (1-zh)^{-1}`
has a simple pole at every simple solution `w` of `h(t) = 1/z`, and its residue
there is `1/(zf'(w))` with `f = 1-h`: writing `1-zh(t) = -z(h(t)-h(w))` turns the
residue into the reciprocal of the slope of `h` at `w`. -/
theorem tendsto_sub_mul_pencilSymbol {h : ℂ → ℂ} {z w d : ℂ} (hz : z ≠ 0) (hd : d ≠ 0)
    (hroot : h w = z⁻¹) (hderiv : HasDerivAt h d w) :
    Tendsto (fun t => (t - w) * (1 - z * h t)⁻¹) (𝓝[≠] w) (𝓝 (z * -d)⁻¹) := by
  have hslope : Tendsto (slope h w) (𝓝[≠] w) (𝓝 d) := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hinv : Tendsto (fun t => (slope h w t)⁻¹) (𝓝[≠] w) (𝓝 d⁻¹) := hslope.inv₀ hd
  have hlim : Tendsto (fun t => (-z)⁻¹ * (slope h w t)⁻¹) (𝓝[≠] w) (𝓝 ((-z)⁻¹ * d⁻¹)) :=
    hinv.const_mul _
  have hval : ((-z)⁻¹ * d⁻¹ : ℂ) = (z * -d)⁻¹ := by
    rw [← mul_inv]; ring_nf
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htw : t - w ≠ 0 := sub_ne_zero.mpr ht
  have hzh : 1 - z * h t = -z * (h t - h w) := by
    rw [hroot]
    field_simp
    ring
  rw [slope_def_field, hzh, mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- **`eq:exterior-amplitude`.**  The exterior residue amplitude `𝒜_k` at a
cluster `a` of distinct selected roots, `fd i` standing for `f'(a_i)`:
\[
  \mathcal A_k(z)=(-1)^{k(k+1)/2}z^{-k}
    \frac{\prod_{i<j}(a_j-a_i)^2}{\prod_i f'(a_i)a_i^k}.
\] -/
noncomputable def exteriorAmplitude {k : ℕ} (z : ℂ) (a fd : Fin k → ℂ) : ℂ :=
  (-1) ^ (k * (k + 1) / 2) * z ^ (-(k : ℤ)) * vandermondeProd a ^ 2
    / ∏ i, fd i * a i ^ (k : ℤ)

/-- `eq:exterior-amplitude` at `k = 1` is `𝒜_1 = -1/(zf'(w)w)`, the value
`RankOneExterior` reads off directly: the Vandermonde product is empty and the
sign is `(-1)^1`. -/
theorem exteriorAmplitude_one (z : ℂ) (a fd : Fin 1 → ℂ) :
    exteriorAmplitude z a fd = -(z * fd 0 * a 0)⁻¹ := by
  have hvan : vandermondeProd a = 1 := by simp [vandermondeProd]
  rw [exteriorAmplitude, hvan]
  simp
  ring

/-- The leading term of the decomposition, rewritten: with the residues at their
values `b_i = 1/(zf'(a_i))`, it is `eq:exterior-amplitude` times
`𝔯_k^{-n} = (\prod_ia_i)^{-n}`. -/
theorem leading_eq_amplitude {k : ℕ} {z : ℂ} (hz : z ≠ 0) (a fd : Fin k → ℂ)
    (ha : ∀ i, a i ≠ 0) (hfd : ∀ i, fd i ≠ 0) (n : ℤ) :
    (-1 : ℂ) ^ (k * (k + 1) / 2)
        * (vandermondeProd a ^ 2 * ∏ i, (z * fd i)⁻¹ * a i ^ (-n - (k : ℤ)))
      = exteriorAmplitude z a fd * (∏ i, a i) ^ (-n) := by
  have hsplit : ∀ i, a i ^ (-n - (k : ℤ)) = a i ^ (-n) * a i ^ (-(k : ℤ)) := fun i => by
    rw [← zpow_add₀ (ha i)]; ring_nf
  have hprod : (∏ i, (z * fd i)⁻¹ * a i ^ (-n - (k : ℤ)))
      = (∏ i, (z * fd i)⁻¹ * a i ^ (-(k : ℤ))) * (∏ i, a i) ^ (-n) := by
    rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hsplit i]; ring
  have hden : (∏ i, (z * fd i)⁻¹ * a i ^ (-(k : ℤ)))
      = z ^ (-(k : ℤ)) / ∏ i, fd i * a i ^ (k : ℤ) := by
    rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero (hfd i) (zpow_ne_zero _ (ha i))), ← Finset.prod_mul_distrib]
    have hz' : z ^ (-(k : ℤ)) = ∏ _i : Fin k, z⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← zpow_natCast z⁻¹,
        zpow_neg, inv_zpow]
    rw [hz']
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_inv, zpow_neg]
    field_simp
    exact div_self (mul_ne_zero (hfd i) (zpow_ne_zero _ (ha i)))
  rw [hprod, hden, exteriorAmplitude]
  ring

/-- **`thm:exterior-cluster` (iii) at one `z`, with the paper's amplitude.**
Specializing the decomposition to the pencil symbol `G = (1-zh)^{-1}` and a
cluster `a` of `k` distinct simple solutions of `h(t) = 1/z` in the annulus, the
`ℓ = 0` term is `eq:exterior-amplitude` times `𝔯_k(z)^{-n} = (\prod_ia_i)^{-n}`,
with no unidentified factor: the residues are `1/(zf'(a_i))` and `f' = -h'`.
What remains is the sum over the nonempty sets of variables left on `|t| = R`,
bounded by `norm_permPairSum_outer_sum_le`. -/
theorem det_staircase_cluster_amplitude {k : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {h : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (a d : Fin k → ℂ) (hinj : Function.Injective a)
    (hin : ∀ i, ρ < ‖a i‖ ∧ ‖a i‖ < R)
    (hroot : ∀ i, h (a i) = z⁻¹) (hderiv : ∀ i, HasDerivAt h (d i) (a i))
    (hdne : ∀ i, d i ≠ 0)
    (hGcont : ContinuousOn (fun t => (1 - z * h t)⁻¹)
      ((closedBall 0 R \ ball 0 ρ) \ Set.range a))
    (hGdiff : DifferentiableOn ℂ (fun t => (1 - z * h t)⁻¹)
      ((ball 0 R \ closedBall 0 ρ) \ Set.range a))
    {B : ℤ → ℂ}
    (hB : ∀ m : ℤ, B m = (2 * π * I)⁻¹ * ∮ t in C(0, ρ), (1 - z * h t)⁻¹ * t ^ (-m - 1))
    (n : ℤ) :
    (Matrix.of fun i j : Fin k => B (n - (i.val : ℤ) + (j.val : ℤ))).det
      = exteriorAmplitude z a (fun i => -d i) * (∏ i, a i) ^ (-n)
        + (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
          * ∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
              permPairSum (-n - (k : ℤ)) fun j m =>
                if j ∈ T then (∮ t in C(0, R), (1 - z * h t)⁻¹ * t ^ m)
                else -(2 * π * I) * ∑ i, (z * -d i)⁻¹ * a i ^ m := by
  have hane : ∀ i, a i ≠ 0 := by
    intro i h0
    have hlt := (hin i).1
    rw [h0, norm_zero] at hlt
    exact absurd hlt (not_lt.mpr hρ.le)
  rw [det_staircase_cluster_split hρ hρR a (fun i => (z * -d i)⁻¹) hinj hin hGcont hGdiff
    (fun i => tendsto_sub_mul_pencilSymbol hz (hdne i) (hroot i) (hderiv i)) hB n]
  refine congrArg₂ _ ?_ rfl
  exact leading_eq_amplitude hz a (fun i => -d i) hane (fun i => neg_ne_zero.mpr (hdne i)) n

/-! ### Slot bounds for the tail -/

/-- The exponents met in the decomposition lie in `[e, e + 2(k-1)]`: each of the
two permutation values is at most `k - 1`.  A caller bounding a slot uniformly
needs only this window. -/
theorem permPairExp_mem_Icc {k : ℕ} (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) (e : ℤ)
    (j : Fin k) : e ≤ permPairExp p e j ∧ permPairExp p e j ≤ e + 2 * ((k : ℤ) - 1) := by
  have h1 : ((p.1 j).val : ℤ) ≤ (k : ℤ) - 1 := by
    have := (p.1 j).isLt
    omega
  have h2 : ((p.2 j).val : ℤ) ≤ (k : ℤ) - 1 := by
    have := (p.2 j).isLt
    omega
  have h3 : (0 : ℤ) ≤ ((p.1 j).val : ℤ) := Int.natCast_nonneg _
  have h4 : (0 : ℤ) ≤ ((p.2 j).val : ℤ) := Int.natCast_nonneg _
  simp only [permPairExp]
  omega

/-- **The ML bound on an outer slot.**  A slot left on `|z| = R` contributes
`\oint G(z)z^m\,dz`, of modulus at most `2\pi R\,MR^m` when `‖G‖ ≤ M` there.
This is the factor that carries the paper's `R^{-n-k}` and makes the tail
geometrically small against a residue slot's `|a_i|^{-n-k}`. -/
theorem norm_circleIntegral_zpow_le {R M : ℝ} (hR : 0 ≤ R) {G : ℂ → ℂ} (m : ℤ)
    (hM : ∀ z ∈ sphere (0 : ℂ) R, ‖G z‖ ≤ M) :
    ‖∮ z in C(0, R), G z * z ^ m‖ ≤ 2 * π * R * (M * R ^ m) := by
  refine circleIntegral.norm_integral_le_of_norm_le_const hR fun z hz => ?_
  have hzn : ‖z‖ = R := by simpa [Complex.dist_eq] using hz
  rw [norm_mul, norm_zpow, hzn]
  exact mul_le_mul_of_nonneg_right (hM z hz) (zpow_nonneg hR _)

/-! ### Assembling the tail's constants -/

/-- **The window bound.**  Over an exponent window `[e, e+N]` the largest value of
`r^m` is `r^e(\max(1,r))^N`: the maximum sits at the right endpoint when `r ≥ 1`
and at the left when `r < 1`, which is what the `\max(1,r)` factor records. -/
theorem zpow_le_window {r : ℝ} (hr : 0 < r) {e m N : ℤ}
    (hlo : e ≤ m) (hhi : m ≤ e + N) :
    r ^ m ≤ r ^ e * max 1 r ^ N := by
  have hsplit : r ^ m = r ^ e * r ^ (m - e) := by
    rw [← zpow_add₀ hr.ne']
    ring_nf
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hr.le e)
  calc r ^ (m - e) ≤ max 1 r ^ (m - e) :=
        zpow_le_zpow_left₀ (sub_nonneg.mpr hlo) hr.le (le_max_right 1 r)
    _ ≤ max 1 r ^ N := zpow_le_zpow_right₀ (le_max_left 1 r) (by omega)

/-- The window bound for a base known only through two-sided bounds `s₀ ≤ x ≤ s`,
with the base exponent nonpositive: the `r^e` factor is then largest at the *least*
modulus and the window factor at the greatest. -/
private theorem zpow_window_le_of_bounds {x s s₀ : ℝ} (hs₀ : 0 < s₀) (h0 : s₀ ≤ x) (h1 : x ≤ s)
    {e m N : ℤ} (he : e ≤ 0) (hlo : e ≤ m) (hhi : m ≤ e + N) :
    x ^ m ≤ s₀ ^ e * max 1 s ^ N := by
  have hx : 0 < x := lt_of_lt_of_le hs₀ h0
  have hxe : x ^ e ≤ s₀ ^ e := by
    have hmono := zpow_le_zpow_left₀ (n := -e) (by omega) hs₀.le h0
    have hx' : x ^ e = (x ^ (-e))⁻¹ := by rw [← zpow_neg, neg_neg]
    have hs' : s₀ ^ e = (s₀ ^ (-e))⁻¹ := by rw [← zpow_neg, neg_neg]
    rw [hx', hs']
    exact inv_anti₀ (zpow_pos hs₀ _) hmono
  have hxj : x ^ (m - e) ≤ max 1 s ^ N :=
    (zpow_le_zpow_left₀ (sub_nonneg.mpr hlo) hx.le (h1.trans (le_max_right 1 s))).trans
      (zpow_le_zpow_right₀ (le_max_left 1 s) (by omega))
  calc x ^ m = x ^ e * x ^ (m - e) := by rw [← zpow_add₀ hx.ne']; ring_nf
    _ ≤ s₀ ^ e * max 1 s ^ N :=
        mul_le_mul hxe hxj (zpow_nonneg hx.le _) (zpow_nonneg hs₀.le _)

/-- The bound on a slot left on the outer contour `|t| = R`, with `M` a bound for
the symbol there.  The `R^e` factor is the paper's `R^{-n-k}`. -/
noncomputable def outerSlotBound (k : ℕ) (R M : ℝ) (e : ℤ) : ℝ :=
  2 * π * R * (M * (R ^ e * max 1 R ^ (2 * ((k : ℤ) - 1))))

/-- The bound on a slot taking a residue in the cluster: `s₀` and `s` the least
and greatest selected moduli, `B` a bound for the total residue mass
`∑_i‖b_i‖`. -/
noncomputable def residueSlotBound (k : ℕ) (s s₀ B : ℝ) (e : ℤ) : ℝ :=
  2 * π * (B * (s₀ ^ e * max 1 s ^ (2 * ((k : ℤ) - 1))))

/-- Every outer slot of the decomposition is bounded by `outerSlotBound`. -/
theorem norm_outer_slot_le {k : ℕ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) {G : ℂ → ℂ}
    (hGM : ∀ z ∈ sphere (0 : ℂ) R, ‖G z‖ ≤ M) (e : ℤ)
    (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) (j : Fin k) :
    ‖∮ z in C(0, R), G z * z ^ permPairExp p e j‖ ≤ outerSlotBound k R M e := by
  obtain ⟨hlo, hhi⟩ := permPairExp_mem_Icc p e j
  refine (norm_circleIntegral_zpow_le hR.le _ hGM).trans ?_
  rw [outerSlotBound]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (zpow_le_window hR hlo hhi) hM)
    (by positivity)

/-- Every residue slot of the decomposition is bounded by `residueSlotBound`. -/
theorem norm_residue_slot_le {k : ℕ} {s s₀ B : ℝ} {a b : Fin k → ℂ}
    (hs₀ : 0 < s₀) (hlo : ∀ i, s₀ ≤ ‖a i‖) (hhi : ∀ i, ‖a i‖ ≤ s)
    (hB : ∑ i, ‖b i‖ ≤ B) {e : ℤ} (he : e ≤ 0)
    (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) (j : Fin k) :
    ‖-(2 * π * I) * ∑ i, b i * a i ^ permPairExp p e j‖ ≤ residueSlotBound k s s₀ B e := by
  obtain ⟨hwlo, hwhi⟩ := permPairExp_mem_Icc p e j
  set W : ℝ := s₀ ^ e * max 1 s ^ (2 * ((k : ℤ) - 1)) with hW
  have hW0 : 0 ≤ W := by
    refine mul_nonneg (zpow_nonneg hs₀.le _) (zpow_nonneg ?_ _)
    exact le_trans zero_le_one (le_max_left 1 s)
  have hterm : ∀ i, ‖b i * a i ^ permPairExp p e j‖ ≤ ‖b i‖ * W := by
    intro i
    rw [norm_mul, norm_zpow]
    exact mul_le_mul_of_nonneg_left
      (zpow_window_le_of_bounds hs₀ (hlo i) (hhi i) he hwlo hwhi)
      (norm_nonneg _)
  have hsum : ‖∑ i, b i * a i ^ permPairExp p e j‖ ≤ B * W := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hB hW0
  have hconst : ‖-(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [norm_mul, hconst, residueSlotBound, ← hW]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **The tail of the decomposition, with explicit constants.**  Everything but
the `ℓ = 0` term is bounded by `(k!)^2((c_X+c_Y)^k-c_Y^k)`, where `c_X` is the
outer slot bound and `c_Y` the residue slot bound. -/
theorem norm_cluster_tail_le {k : ℕ} {R s s₀ M B : ℝ} {G : ℂ → ℂ} {a b : Fin k → ℂ}
    (hR : 0 < R) (hM : 0 ≤ M) (hGM : ∀ z ∈ sphere (0 : ℂ) R, ‖G z‖ ≤ M)
    (hs₀ : 0 < s₀) (hlo : ∀ i, s₀ ≤ ‖a i‖) (hhi : ∀ i, ‖a i‖ ≤ s)
    (hB : ∑ i, ‖b i‖ ≤ B) {e : ℤ} (he : e ≤ 0) :
    ‖∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
        permPairSum e fun j m => if j ∈ T then (∮ z in C(0, R), G z * z ^ m)
          else -(2 * π * I) * ∑ i, b i * a i ^ m‖
      ≤ (Nat.factorial k : ℝ) ^ 2
        * ((outerSlotBound k R M e + residueSlotBound k s s₀ B e) ^ k
            - residueSlotBound k s s₀ B e ^ k) :=
  norm_permPairSum_outer_sum_le e _ _ _ _
    (fun p j => norm_outer_slot_le hR hM hGM e p j)
    (fun p j => norm_residue_slot_le hs₀ hlo hhi hB he p j)

/-- **The two slot bounds differ by a geometric factor.**  At `e = -n-k` the outer
slot is smaller than the residue slot by `(s₀/R)^{n+k}` times a constant free of
`n`.  With `s₀ < R` this is the geometric ratio of `thm:exterior-cluster` (iii). -/
theorem outerSlotBound_eq_geom {k : ℕ} {R M s s₀ B : ℝ} (hR : 0 < R) (hs₀ : 0 < s₀)
    (hB : B ≠ 0) (n : ℕ) :
    outerSlotBound k R M (-(n : ℤ) - k)
      = R * M * max 1 R ^ (2 * ((k : ℤ) - 1)) / (B * max 1 s ^ (2 * ((k : ℤ) - 1)))
        * (s₀ / R) ^ (n + k) * residueSlotBound k s s₀ B (-(n : ℤ) - k) := by
  have hmax : (0 : ℝ) < max 1 s := lt_of_lt_of_le zero_lt_one (le_max_left 1 s)
  have hmaxz : max 1 s ^ (2 * ((k : ℤ) - 1)) ≠ 0 := (zpow_pos hmax _).ne'
  have hkey : (s₀ / R) ^ (n + k) * s₀ ^ (-(n : ℤ) - k) = R ^ (-(n : ℤ) - k) := by
    have hnk : (-(n : ℤ) - k) = -((n + k : ℕ) : ℤ) := by push_cast; ring
    rw [hnk, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
    field_simp
  rw [outerSlotBound, residueSlotBound, ← hkey]
  field_simp

/-- At `k = 1` the exponent window is a single point and the outer slot bound is
the bare ML bound `2πR·MR^e`, which is what `RankOneExterior` uses. -/
theorem outerSlotBound_one (R M : ℝ) (e : ℤ) :
    outerSlotBound 1 R M e = 2 * π * R * (M * R ^ e) := by
  simp [outerSlotBound]

/-- **The tail against the residue scale.**  Writing the outer slot bound as `q`
times the residue slot bound turns the tail into
`(k!)^2c_Y^k((1+q)^k-1)`, which is `O(q)` — and `q` is geometric in `n` by
`outerSlotBound_eq_geom`.

The scale here is `c_Y^k`, the residue *slot* bound raised to `k`, not the
leading term itself.  The two agree only when the selected moduli are equal:
`c_Y^k` carries `s₀^{ke}` where the leading term carries `\prod_i|a_i|^e`, so
their ratio is `\prod_i(|a_i|/s₀)^{n+k}`, which is bounded in `n` exactly when
every `|a_i|` equals `s₀`. -/
theorem norm_cluster_tail_le_geom {k : ℕ} {R s s₀ M B q : ℝ} {G : ℂ → ℂ} {a b : Fin k → ℂ}
    (hR : 0 < R) (hM : 0 ≤ M) (hGM : ∀ z ∈ sphere (0 : ℂ) R, ‖G z‖ ≤ M)
    (hs₀ : 0 < s₀) (hlo : ∀ i, s₀ ≤ ‖a i‖) (hhi : ∀ i, ‖a i‖ ≤ s)
    (hB : ∑ i, ‖b i‖ ≤ B) {e : ℤ} (he : e ≤ 0)
    (hq : outerSlotBound k R M e = q * residueSlotBound k s s₀ B e) :
    ‖∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
        permPairSum e fun j m => if j ∈ T then (∮ z in C(0, R), G z * z ^ m)
          else -(2 * π * I) * ∑ i, b i * a i ^ m‖
      ≤ (Nat.factorial k : ℝ) ^ 2 * residueSlotBound k s s₀ B e ^ k * ((1 + q) ^ k - 1) := by
  refine (norm_cluster_tail_le hR hM hGM hs₀ hlo hhi hB he).trans (le_of_eq ?_)
  rw [hq, show q * residueSlotBound k s s₀ B e + residueSlotBound k s s₀ B e
      = (1 + q) * residueSlotBound k s s₀ B e by ring, mul_pow]
  ring

/-- **`thm:exterior-cluster` (iii)'s error, geometric with an explicit ratio.**
At order `n` the tail is bounded by the residue scale times
`(1+q_n)^k-1` with `q_n = C(s₀/R)^{n+k}` and `C` free of `n`; since `s₀ < R` this
decays geometrically. -/
theorem norm_cluster_tail_geom_of_order {k : ℕ} {R s s₀ M B : ℝ} {G : ℂ → ℂ}
    {a b : Fin k → ℂ} (hR : 0 < R) (hM : 0 ≤ M)
    (hGM : ∀ z ∈ sphere (0 : ℂ) R, ‖G z‖ ≤ M)
    (hs₀ : 0 < s₀) (hlo : ∀ i, s₀ ≤ ‖a i‖) (hhi : ∀ i, ‖a i‖ ≤ s)
    (hB : ∑ i, ‖b i‖ ≤ B) (hB0 : B ≠ 0) (n : ℕ) :
    ‖∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
        permPairSum (-(n : ℤ) - k) fun j m => if j ∈ T then (∮ z in C(0, R), G z * z ^ m)
          else -(2 * π * I) * ∑ i, b i * a i ^ m‖
      ≤ (Nat.factorial k : ℝ) ^ 2 * residueSlotBound k s s₀ B (-(n : ℤ) - k) ^ k
        * ((1 + R * M * max 1 R ^ (2 * ((k : ℤ) - 1))
              / (B * max 1 s ^ (2 * ((k : ℤ) - 1))) * (s₀ / R) ^ (n + k)) ^ k - 1) := by
  refine norm_cluster_tail_le_geom hR hM hGM hs₀ hlo hhi hB (by omega) ?_
  rw [outerSlotBound_eq_geom hR hs₀ hB0 n]

/-! ### The pole-resolved form of a tail term -/

/-- A Vandermonde product with two equal entries vanishes. -/
theorem vandermondeProd_eq_zero_of_eq {k : ℕ} {t : Fin k → ℂ} {i j : Fin k} (hij : i ≠ j)
    (h : t i = t j) : vandermondeProd t = 0 := by
  rw [vandermondeProd_eq_det]
  exact Matrix.det_vandermonde_eq_zero_iff.mpr ⟨i, j, h, hij⟩

/-- **Resummation against per-slot atom families.**  When every slot's functional
is a finite superposition of monomials — slot `j` carrying the points `pt j i`
with weights `w j i` — the Andréief double sum collapses to a sum over
assignments `φ` of one atom to each slot, with `Δ` evaluated at the assigned
points.  `permPairSum_residue` is the special case where every slot carries the
same cluster; allowing the families to differ per slot is what lets some slots
carry a contour variable while others carry a pole. -/
theorem permPairSum_atoms {k : ℕ} (e : ℤ) (pt w : Fin k → Fin k → ℂ)
    (hpt : ∀ j i, pt j i ≠ 0) :
    permPairSum e (fun j m => ∑ i, w j i * pt j i ^ m)
      = ∑ φ : Fin k → Fin k,
          vandermondeProd (fun j => pt j (φ j)) ^ 2 * ∏ j, w j (φ j) * pt j (φ j) ^ e := by
  classical
  have hslot : ∀ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      (∏ j, ∑ i, w j i * pt j i ^ permPairExp p e j)
        = ∑ φ : Fin k → Fin k, ∏ j, w j (φ j) * pt j (φ j) ^ permPairExp p e j := by
    intro p
    rw [Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin k)))
      fun j i => w j i * pt j i ^ permPairExp p e j, Fintype.piFinset_univ]
  have hresum : ∀ φ : Fin k → Fin k,
      (∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
            * ∏ j, w j (φ j) * pt j (φ j) ^ permPairExp p e j)
        = vandermondeProd (fun j => pt j (φ j)) ^ 2 * ∏ j, w j (φ j) * pt j (φ j) ^ e :=
    fun φ => (vandermondeProd_sq_mul_prod_zpow (t := fun j => pt j (φ j))
      (fun j => hpt j (φ j)) (fun j => w j (φ j)) e).symm
  have hunfold : permPairSum e (fun j m => ∑ i, w j i * pt j i ^ m)
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
            * ∏ j, ∑ i, w j i * pt j i ^ permPairExp p e j := rfl
  calc permPairSum e (fun j m => ∑ i, w j i * pt j i ^ m)
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k), ∑ φ : Fin k → Fin k,
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
            * ∏ j, w j (φ j) * pt j (φ j) ^ permPairExp p e j := by
        rw [hunfold]
        exact Finset.sum_congr rfl fun p _ => by rw [hslot p, Finset.mul_sum]
    _ = ∑ φ : Fin k → Fin k, ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
            * ∏ j, w j (φ j) * pt j (φ j) ^ permPairExp p e j := Finset.sum_comm
    _ = ∑ φ : Fin k → Fin k,
          vandermondeProd (fun j => pt j (φ j)) ^ 2 * ∏ j, w j (φ j) * pt j (φ j) ^ e :=
        Finset.sum_congr rfl fun φ _ => hresum φ

/-- The point carried by slot `j` under the assignment `φ`: the contour variable
when the slot was left on `|t| = R`, the assigned pole otherwise. -/
noncomputable def mixPoint {k : ℕ} (T : Finset (Fin k)) (u a : Fin k → ℂ)
    (φ : Fin k → Fin k) (j : Fin k) : ℂ :=
  if j ∈ T then u j else a (φ j)

/-- The weight carried by slot `j` under the assignment `φ`.  An outer slot picks
up the symbol at its contour point and only for the one assignment value that
represents it; a residue slot picks up its pole's residue against the dummy
factor `u_j^{-1}` that turns it into a contour integral. -/
noncomputable def mixWeight {k : ℕ} (T : Finset (Fin k)) (u : Fin k → ℂ) (G : ℂ → ℂ)
    (b : Fin k → ℂ) (φ : Fin k → Fin k) (j : Fin k) : ℂ :=
  if j ∈ T then (if φ j = j then G (u j) else 0) else -(b (φ j)) * (u j)⁻¹

/-- **A tail term, pole-resolved.**  Every slot of the decomposition is a contour
integral over `|z| = R` once a residue slot is written with the dummy factor
`z^{-1}`, so the whole term is one `k`-fold integral whose integrand is the
Andréief sum over assignments — `Δ` evaluated at the *mixed* point set, contour
variables on `T` and poles off it.  This is the paper's
`Δ(S ∪ \{u_1,…,u_ℓ\})^2` form, and it restores the vanishing that the per-slot
bound loses: an assignment sending two residue slots to the same pole gives two
equal entries of `Δ`. -/
theorem tail_term_eq_mixed {k : ℕ} {R : ℝ} (hR : 0 < R) (T : Finset (Fin k))
    {G : ℂ → ℂ} (hG : ContinuousOn G (Metric.sphere 0 R)) (a b : Fin k → ℂ)
    (ha : ∀ i, a i ≠ 0) (e : ℤ) :
    permPairSum e (fun j m => if j ∈ T then (∮ z in C(0, R), G z * z ^ m)
        else -(2 * π * I) * ∑ i, b i * a i ^ m)
      = circleIntegralPow k R (fun u => ∑ φ : Fin k → Fin k,
          vandermondeProd (mixPoint T u a φ) ^ 2
            * ∏ j, mixWeight T u G b φ j * mixPoint T u a φ j ^ e) := by
  classical
  -- the one-variable integrand attached to slot `j` at exponent `m`
  set f : Fin k → ℤ → ℂ → ℂ := fun j m z =>
    if j ∈ T then G z * z ^ m else -z⁻¹ * ∑ i, b i * a i ^ m with hf
  have hslotint : ∀ (j : Fin k) (m : ℤ), (∮ z in C(0, R), f j m z)
      = if j ∈ T then (∮ z in C(0, R), G z * z ^ m)
        else -(2 * π * I) * ∑ i, b i * a i ^ m := by
    intro j m
    by_cases hj : j ∈ T
    · simp [hf, hj]
    · have hdum : (∮ z in C(0, R), -z⁻¹ * ∑ i, b i * a i ^ m)
          = -(2 * π * I) * ∑ i, b i * a i ^ m := by
        have h1 : (∮ z in C(0, R), (z - 0)⁻¹) = 2 * π * I :=
          circleIntegral_sub_inv_of_gt (by simpa using hR)
        rw [show (fun z : ℂ => -z⁻¹ * ∑ i, b i * a i ^ m)
            = fun z : ℂ => (-(∑ i, b i * a i ^ m)) * (z - 0)⁻¹ from by
          funext z; rw [sub_zero]; ring, circleIntegral.integral_const_mul, h1]
        ring
      simp only [hf, hj, ite_false]
      exact hdum
  -- every slot is a superposition of monomials once the contour point is fixed
  have hatom : ∀ (u : Fin k → ℂ), (∀ j, u j ≠ 0) → ∀ (j : Fin k) (m : ℤ),
      f j m (u j) = ∑ i, mixWeight T u G b (fun _ => i) j * mixPoint T u a (fun _ => i) j ^ m := by
    intro u hu j m
    by_cases hj : j ∈ T
    · simp only [hf, hj, ite_true, mixWeight, mixPoint]
      rw [← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ j fun _ => G (u j)]
      simp
    · simp only [hf, hj, ite_false, mixWeight, mixPoint]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  -- each slot's integrand is continuous on the polycircle
  have hcont : ∀ m : Fin k → ℤ,
      ContinuousOn (fun u : Fin k → ℂ => ∏ j, f j (m j) (u j)) (polyCircle k R) := by
    intro m
    refine continuousOn_finsetProd _ fun j _ => ?_
    have hmap : Set.MapsTo (fun u : Fin k → ℂ => u j) (polyCircle k R) (Metric.sphere 0 R) := by
      intro u hu
      rw [mem_sphere_zero_iff_norm, mem_polyCircle.mp hu j, abs_of_pos hR]
    have hne : ∀ u ∈ polyCircle k R, u j ≠ 0 := fun u hu =>
      ne_zero_of_mem_polyCircle hR.ne' hu j
    by_cases hj : j ∈ T
    · simp only [hf, hj, ite_true]
      exact (hG.comp (continuous_apply j).continuousOn hmap).mul
        ((continuous_apply j).continuousOn.zpow₀ _ fun u hu => Or.inl (hne u hu))
    · simp only [hf, hj, ite_false]
      exact (((continuous_apply j).continuousOn.inv₀ hne).neg).mul continuousOn_const
  -- assemble the `k` slots into one `k`-fold integral
  have hstep : permPairSum e (fun j m => if j ∈ T then (∮ z in C(0, R), G z * z ^ m)
        else -(2 * π * I) * ∑ i, b i * a i ^ m)
      = circleIntegralPow k R (fun u => ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
            * ∏ j, f j (permPairExp p e j) (u j)) := by
    rw [circleIntegralPow_finset_sum Finset.univ _ fun p _ =>
      (CircleIntegrablePow.of_continuousOn (hcont (permPairExp p e))).const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [circleIntegralPow_const_mul,
      circleIntegralPow_prod R fun j z => f j (permPairExp p e j) z]
    exact congrArg _ (Finset.prod_congr rfl fun j _ => (hslotint j _).symm)
  rw [hstep]
  refine circleIntegralPow_congr fun u hu => ?_
  have hune : ∀ j, u j ≠ 0 := fun j => ne_zero_of_mem_polyCircle hR.ne' hu j
  have hP : ∀ j i : Fin k, mixPoint T u a (fun _ => i) j ≠ 0 := by
    intro j i
    by_cases hj : j ∈ T <;> simp [mixPoint, hj, hune j, ha i]
  have hkey := permPairSum_atoms (k := k) e (fun j i => mixPoint T u a (fun _ => i) j)
    (fun j i => mixWeight T u G b (fun _ => i) j) hP
  have hleft : permPairSum e
      (fun j m => ∑ i, mixWeight T u G b (fun _ => i) j * mixPoint T u a (fun _ => i) j ^ m)
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
            * ∏ j, f j (permPairExp p e j) (u j) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    exact congrArg _ (Finset.prod_congr rfl fun j _ => (hatom u hune j _).symm)
  rw [← hleft, hkey]
  exact Finset.sum_congr rfl fun φ _ => rfl

/-! ### The pole-resolved comparison -/

private theorem zpow_le_zpow_of_le_of_nonpos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {e : ℤ}
    (he : e ≤ 0) : y ^ e ≤ x ^ e := by
  have hmono := zpow_le_zpow_left₀ (n := -e) (by omega) hx.le hxy
  have hx' : x ^ e = (x ^ (-e))⁻¹ := by rw [← zpow_neg, neg_neg]
  have hy' : y ^ e = (y ^ (-e))⁻¹ := by rw [← zpow_neg, neg_neg]
  rw [hx', hy']
  exact inv_anti₀ (zpow_pos hx _) hmono

/-- **An assignment repeating a pole contributes nothing.**  Two residue slots
sent to the same pole give two equal entries of the mixed point set, so `Δ`
vanishes there.  This is the cancellation the per-slot bound loses, and it is the
same repeated-column identity that makes the `ℓ = 0` term work. -/
theorem vandermondeProd_mixPoint_eq_zero {k : ℕ} (T : Finset (Fin k)) (u a : Fin k → ℂ)
    (φ : Fin k → Fin k) {i j : Fin k} (hi : i ∉ T) (hj : j ∉ T) (hij : i ≠ j)
    (heq : a (φ i) = a (φ j)) : vandermondeProd (mixPoint T u a φ) = 0 :=
  vandermondeProd_eq_zero_of_eq hij (by simp [mixPoint, hi, hj, heq])

/-- **The pole-resolved comparison.**  For an assignment injective on the residue
slots, the mixed point set's `e`-th power product beats the leading term's by
`((s/R)^{-e})^{|T|}` — one factor of `(s/R)^{n+k}` for each variable left on the
outer contour, at `e = -n-k`.  This is the comparison the paper makes: a slot
moved outward is measured against a residue at *its own* pole, and the `ℓ` poles
that go unused are the only ones whose factors are replaced by `R^e`. -/
theorem prod_norm_mixPoint_zpow_le {k : ℕ} {R s : ℝ} (T : Finset (Fin k))
    {u a : Fin k → ℂ} (hR : 0 < R) (hs0 : 0 < s) (hu : ∀ j, ‖u j‖ = R)
    (hapos : ∀ i, 0 < ‖a i‖) (hs : ∀ i, ‖a i‖ ≤ s)
    {φ : Fin k → Fin k} (hinj : ∀ x ∈ Tᶜ, ∀ y ∈ Tᶜ, φ x = φ y → x = y)
    {e : ℤ} (he : e ≤ 0) :
    ∏ j, ‖mixPoint T u a φ j‖ ^ e
      ≤ ((s / R) ^ (-e)) ^ T.card * ∏ i, ‖a i‖ ^ e := by
  classical
  set S : Finset (Fin k) := Tᶜ.image φ with hS
  have hsz : s ^ e ≠ 0 := (zpow_pos hs0 _).ne'
  have hRz : R ^ e ≠ 0 := (zpow_pos hR _).ne'
  -- the mixed product splits into the outer slots and the assigned poles
  have hsplitL : (∏ j, ‖mixPoint T u a φ j‖ ^ e)
      = (R ^ e) ^ T.card * ∏ i ∈ S, ‖a i‖ ^ e := by
    rw [← Finset.prod_mul_prod_compl T fun j => ‖mixPoint T u a φ j‖ ^ e]
    refine congrArg₂ _ ?_ ?_
    · rw [Finset.prod_congr rfl fun j hj => by
        rw [show mixPoint T u a φ j = u j from ite_eq_left hj, hu j], Finset.prod_const]
    · rw [hS, Finset.prod_image hinj]
      exact Finset.prod_congr rfl fun j hj => by
        rw [show mixPoint T u a φ j = a (φ j) from ite_eq_right (Finset.mem_compl.mp hj)]
  have hsplitR : (∏ i, ‖a i‖ ^ e) = (∏ i ∈ S, ‖a i‖ ^ e) * ∏ i ∈ Sᶜ, ‖a i‖ ^ e :=
    (Finset.prod_mul_prod_compl S _).symm
  -- exactly `|T|` poles go unused
  have hcard : Sᶜ.card = T.card := by
    have h1 : S.card = Tᶜ.card := Finset.card_image_of_injOn fun x hx y hy hxy => hinj x hx y hy hxy
    have h2 : Tᶜ.card = Fintype.card (Fin k) - T.card := Finset.card_compl T
    have h3 : Sᶜ.card = Fintype.card (Fin k) - S.card := Finset.card_compl S
    have h4 : T.card ≤ Fintype.card (Fin k) := Finset.card_le_univ T
    omega
  -- each unused pole's factor is at least `s^e`
  have hlow : (s ^ e) ^ T.card ≤ ∏ i ∈ Sᶜ, ‖a i‖ ^ e := by
    calc (s ^ e) ^ T.card = ∏ _i ∈ Sᶜ, s ^ e := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ i ∈ Sᶜ, ‖a i‖ ^ e :=
          Finset.prod_le_prod₀ (fun i _ => zpow_nonneg hs0.le _)
            fun i _ => zpow_le_zpow_of_le_of_nonpos (hapos i) (hs i) he
  have hkey : (R ^ e) ^ T.card = ((s / R) ^ (-e)) ^ T.card * (s ^ e) ^ T.card := by
    rw [← mul_pow]
    congr 1
    rw [div_zpow, zpow_neg, zpow_neg]
    field_simp
  have hSnn : (0 : ℝ) ≤ ∏ i ∈ S, ‖a i‖ ^ e :=
    Finset.prod_nonneg fun i _ => zpow_nonneg (hapos i).le _
  have hgnn : (0 : ℝ) ≤ ((s / R) ^ (-e)) ^ T.card :=
    pow_nonneg (zpow_nonneg (by positivity) _) _
  rw [hsplitL, hsplitR, hkey]
  calc ((s / R) ^ (-e)) ^ T.card * (s ^ e) ^ T.card * ∏ i ∈ S, ‖a i‖ ^ e
      ≤ ((s / R) ^ (-e)) ^ T.card * (∏ i ∈ Sᶜ, ‖a i‖ ^ e) * ∏ i ∈ S, ‖a i‖ ^ e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hgnn) hSnn
    _ = ((s / R) ^ (-e)) ^ T.card * ((∏ i ∈ S, ‖a i‖ ^ e) * ∏ i ∈ Sᶜ, ‖a i‖ ^ e) := by ring

/-- Instantiation at `T = ∅`.  With every slot on a residue and the assignment a
bijection, the mixed point set is the cluster itself, so the comparison is an
equality and its geometric factor is `1` — the leading term is measured against
itself, with no spurious constant. -/
theorem prod_norm_mixPoint_empty {k : ℕ} {u a : Fin k → ℂ} (σ : Equiv.Perm (Fin k)) (e : ℤ) :
    ∏ j, ‖mixPoint ∅ u a ⇑σ j‖ ^ e = ∏ i, ‖a i‖ ^ e := by
  rw [Finset.prod_congr rfl fun j (_ : j ∈ Finset.univ) => by
    rw [show mixPoint ∅ u a ⇑σ j = a (σ j) from ite_eq_right (by simp)]]
  exact Equiv.prod_comp σ fun i => ‖a i‖ ^ e

/-- **A single assignment's term, measured against the leading term.**  Its
modulus is at most the mixed Vandermonde squared, times a weight constant free of
the order, times `((s/R)^{-e})^{|T|}` and the leading term's own power product.
At `e = -n-k` the geometric factor is `(s/R)^{|T|(n+k)}` — one factor per variable
left on the outer contour, and `T` is nonempty for every term but the leading
one. -/
theorem norm_mixed_term_le {k : ℕ} {R s M Bb : ℝ} (T : Finset (Fin k)) {G : ℂ → ℂ}
    {u a b : Fin k → ℂ} (hR : 0 < R) (hs0 : 0 < s)
    (hu : ∀ j, ‖u j‖ = R) (hGM : ∀ j, ‖G (u j)‖ ≤ M) (hM : 0 ≤ M)
    (hapos : ∀ i, 0 < ‖a i‖) (hs : ∀ i, ‖a i‖ ≤ s) (hb : ∀ i, ‖b i‖ ≤ Bb)
    {φ : Fin k → Fin k} (hinj : ∀ x ∈ Tᶜ, ∀ y ∈ Tᶜ, φ x = φ y → x = y)
    {e : ℤ} (he : e ≤ 0) :
    ‖vandermondeProd (mixPoint T u a φ) ^ 2
        * ∏ j, mixWeight T u G b φ j * mixPoint T u a φ j ^ e‖
      ≤ ‖vandermondeProd (mixPoint T u a φ)‖ ^ 2 * max M (Bb / R) ^ k
        * (((s / R) ^ (-e)) ^ T.card * ∏ i, ‖a i‖ ^ e) := by
  classical
  have hW0 : (0 : ℝ) ≤ max M (Bb / R) := le_max_of_le_left hM
  -- each slot's weight
  have hwt : ∀ j, ‖mixWeight T u G b φ j‖ ≤ max M (Bb / R) := by
    intro j
    by_cases hj : j ∈ T
    · by_cases hφ : φ j = j
      · simpa [mixWeight, hj, hφ] using le_max_of_le_left (hGM j)
      · simpa [mixWeight, hj, hφ] using hW0
    · have hnorm : ‖mixWeight T u G b φ j‖ = ‖b (φ j)‖ * R⁻¹ := by
        rw [mixWeight, ite_eq_right hj, norm_mul, norm_neg, norm_inv, hu j]
      rw [hnorm]
      refine le_max_of_le_right ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hb (φ j)) (inv_nonneg.mpr hR.le)
  -- the product of the weights and the product of the powers separate
  have hsplit : ‖∏ j, mixWeight T u G b φ j * mixPoint T u a φ j ^ e‖
      = (∏ j, ‖mixWeight T u G b φ j‖) * ∏ j, ‖mixPoint T u a φ j‖ ^ e := by
    rw [norm_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [norm_mul, norm_zpow]
  have hwprod : (∏ j, ‖mixWeight T u G b φ j‖) ≤ max M (Bb / R) ^ k := by
    calc (∏ j, ‖mixWeight T u G b φ j‖) ≤ ∏ _j : Fin k, max M (Bb / R) :=
          Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hwt j
      _ = max M (Bb / R) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpprod : (∏ j, ‖mixPoint T u a φ j‖ ^ e)
      ≤ ((s / R) ^ (-e)) ^ T.card * ∏ i, ‖a i‖ ^ e :=
    prod_norm_mixPoint_zpow_le T hR hs0 hu hapos hs hinj he
  have hpnn : (0 : ℝ) ≤ ∏ j, ‖mixPoint T u a φ j‖ ^ e :=
    Finset.prod_nonneg fun j _ => zpow_nonneg (norm_nonneg _) _
  rw [norm_mul, norm_pow, hsplit]
  calc ‖vandermondeProd (mixPoint T u a φ)‖ ^ 2
        * ((∏ j, ‖mixWeight T u G b φ j‖) * ∏ j, ‖mixPoint T u a φ j‖ ^ e)
      ≤ ‖vandermondeProd (mixPoint T u a φ)‖ ^ 2
        * (max M (Bb / R) ^ k * (((s / R) ^ (-e)) ^ T.card * ∏ i, ‖a i‖ ^ e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hwprod hpprod hpnn (pow_nonneg hW0 k))
          (pow_nonneg (norm_nonneg _) 2)
    _ = ‖vandermondeProd (mixPoint T u a φ)‖ ^ 2 * max M (Bb / R) ^ k
        * (((s / R) ^ (-e)) ^ T.card * ∏ i, ‖a i‖ ^ e) := by ring

/-- The same at `e = -n-k`, where the geometric factor is `(s/R)^{(n+k)|T|}` and
the remaining power product is the leading term's `𝔯_k^{-n}` scale. -/
theorem norm_mixed_term_le_order {k : ℕ} {R s M Bb : ℝ} (T : Finset (Fin k)) {G : ℂ → ℂ}
    {u a b : Fin k → ℂ} (hR : 0 < R) (hs0 : 0 < s)
    (hu : ∀ j, ‖u j‖ = R) (hGM : ∀ j, ‖G (u j)‖ ≤ M) (hM : 0 ≤ M)
    (hapos : ∀ i, 0 < ‖a i‖) (hs : ∀ i, ‖a i‖ ≤ s) (hb : ∀ i, ‖b i‖ ≤ Bb)
    {φ : Fin k → Fin k} (hinj : ∀ x ∈ Tᶜ, ∀ y ∈ Tᶜ, φ x = φ y → x = y) (n : ℕ) :
    ‖vandermondeProd (mixPoint T u a φ) ^ 2
        * ∏ j, mixWeight T u G b φ j * mixPoint T u a φ j ^ (-(n : ℤ) - k)‖
      ≤ ‖vandermondeProd (mixPoint T u a φ)‖ ^ 2 * max M (Bb / R) ^ k
        * (((s / R) ^ (n + k)) ^ T.card * ∏ i, ‖a i‖ ^ (-(n : ℤ) - k)) := by
  have hcast : ((s / R) ^ (-(-(n : ℤ) - k))) = (s / R) ^ (n + k) := by
    rw [show (-(-(n : ℤ) - k)) = ((n + k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have h := norm_mixed_term_le T hR hs0 hu hGM hM hapos hs hb hinj
    (e := -(n : ℤ) - k) (by omega)
  rwa [hcast] at h

/-! ### Summing the resolved terms -/

/-- A uniform bound on the Vandermonde product from a bound on the pairwise
differences: there are `k(k-1)/2` factors. -/
theorem norm_vandermondeProd_le {k : ℕ} {t : Fin k → ℂ} {D : ℝ}
    (hD : ∀ x y : Fin k, ‖t y - t x‖ ≤ D) :
    ‖vandermondeProd t‖ ≤ D ^ (k * (k - 1) / 2) := by
  rw [vandermondeProd, norm_prod]
  calc (∏ x : Fin k, ‖∏ y ∈ Finset.Ioi x, (t y - t x)‖)
      ≤ ∏ x : Fin k, D ^ (Finset.Ioi x).card := by
        refine Finset.prod_le_prod₀ (fun x _ => norm_nonneg _) fun x _ => ?_
        rw [norm_prod]
        calc (∏ y ∈ Finset.Ioi x, ‖t y - t x‖) ≤ ∏ _y ∈ Finset.Ioi x, D :=
              Finset.prod_le_prod₀ (fun y _ => norm_nonneg _) fun y _ => hD x y
          _ = D ^ (Finset.Ioi x).card := Finset.prod_const D
    _ = D ^ (k * (k - 1) / 2) := by rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi]

/-- Doubling the exponent of `norm_vandermondeProd_le`: `k(k-1)` is even. -/
private theorem two_mul_choose_two (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  rcases k with _ | m
  · simp
  · have hm : (m + 1) * (m + 1 - 1) = m * (m + 1) := by
      rw [Nat.add_sub_cancel, Nat.mul_comm]
    rw [hm]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)

/-- **The assignments summed.**  Every assignment that repeats a pole on the
residue slots contributes nothing, and every other one is bounded by
`norm_mixed_term_le_order` with the mixed Vandermonde replaced by `(2R)^{k(k-1)}`
— all points of the mixed set lie in `|w| ≤ R`.  There are `k^k` assignments. -/
theorem norm_sum_mixed_le {k : ℕ} {R s M Bb : ℝ} (T : Finset (Fin k)) {G : ℂ → ℂ}
    {u a b : Fin k → ℂ} (hR : 0 < R) (hs0 : 0 < s)
    (hu : ∀ j, ‖u j‖ = R) (hGM : ∀ j, ‖G (u j)‖ ≤ M) (hM : 0 ≤ M)
    (hapos : ∀ i, 0 < ‖a i‖) (hs : ∀ i, ‖a i‖ ≤ s) (hsR : s ≤ R)
    (hb : ∀ i, ‖b i‖ ≤ Bb) (n : ℕ) :
    ‖∑ φ : Fin k → Fin k, vandermondeProd (mixPoint T u a φ) ^ 2
        * ∏ j, mixWeight T u G b φ j * mixPoint T u a φ j ^ (-(n : ℤ) - k)‖
      ≤ (k : ℝ) ^ k * ((2 * R) ^ (k * (k - 1)) * max M (Bb / R) ^ k
        * (((s / R) ^ (n + k)) ^ T.card * ∏ i, ‖a i‖ ^ (-(n : ℤ) - k))) := by
  classical
  set Bd : ℝ := (2 * R) ^ (k * (k - 1)) * max M (Bb / R) ^ k
    * (((s / R) ^ (n + k)) ^ T.card * ∏ i, ‖a i‖ ^ (-(n : ℤ) - k)) with hBdef
  have hBd0 : 0 ≤ Bd := by
    have h1 : (0 : ℝ) ≤ ∏ i, ‖a i‖ ^ (-(n : ℤ) - k) :=
      Finset.prod_nonneg fun i _ => zpow_nonneg (norm_nonneg _) _
    have h2 : (0 : ℝ) ≤ max M (Bb / R) := le_max_of_le_left hM
    have h3 : (0 : ℝ) ≤ s / R := by positivity
    rw [hBdef]
    positivity
  have hpt : ∀ (φ : Fin k → Fin k) (j : Fin k), ‖mixPoint T u a φ j‖ ≤ R := by
    intro φ j
    by_cases hj : j ∈ T
    · rw [show mixPoint T u a φ j = u j from ite_eq_left hj, hu j]
    · rw [show mixPoint T u a φ j = a (φ j) from ite_eq_right hj]
      exact (hs (φ j)).trans hsR
  have hper : ∀ φ : Fin k → Fin k,
      ‖vandermondeProd (mixPoint T u a φ) ^ 2
        * ∏ j, mixWeight T u G b φ j * mixPoint T u a φ j ^ (-(n : ℤ) - k)‖ ≤ Bd := by
    intro φ
    by_cases hcol : ∃ x ∈ Tᶜ, ∃ y ∈ Tᶜ, x ≠ y ∧ φ x = φ y
    · obtain ⟨x, hx, y, hy, hne, hxy⟩ := hcol
      rw [vandermondeProd_mixPoint_eq_zero T u a φ (Finset.mem_compl.mp hx)
        (Finset.mem_compl.mp hy) hne (by rw [hxy])]
      simpa using hBd0
    · have hinj : ∀ x ∈ Tᶜ, ∀ y ∈ Tᶜ, φ x = φ y → x = y := by
        intro x hx y hy hxy
        by_contra hne
        exact hcol ⟨x, hx, y, hy, hne, hxy⟩
      have hV : ‖vandermondeProd (mixPoint T u a φ)‖ ≤ (2 * R) ^ (k * (k - 1) / 2) := by
        refine norm_vandermondeProd_le fun x y => ?_
        calc ‖mixPoint T u a φ y - mixPoint T u a φ x‖
            ≤ ‖mixPoint T u a φ y‖ + ‖mixPoint T u a φ x‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add (hpt φ y) (hpt φ x)
          _ = 2 * R := by ring
      have hV2 : ‖vandermondeProd (mixPoint T u a φ)‖ ^ 2 ≤ (2 * R) ^ (k * (k - 1)) := by
        calc ‖vandermondeProd (mixPoint T u a φ)‖ ^ 2
            ≤ ((2 * R) ^ (k * (k - 1) / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
          _ = (2 * R) ^ (k * (k - 1)) := by
              rw [← pow_mul, Nat.mul_comm (k * (k - 1) / 2) 2, two_mul_choose_two]
      refine (norm_mixed_term_le_order T hR hs0 hu hGM hM hapos hs hb hinj n).trans ?_
      rw [hBdef]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV2 (by positivity)) ?_
      have h1 : (0 : ℝ) ≤ ∏ i, ‖a i‖ ^ (-(n : ℤ) - k) :=
        Finset.prod_nonneg fun i _ => zpow_nonneg (norm_nonneg _) _
      have h3 : (0 : ℝ) ≤ s / R := by positivity
      positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun φ _ => hper φ).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
  exact le_of_eq (by push_cast; ring)

/-- One tail term, lifted from the pointwise bound to the `k`-fold integral. -/
theorem norm_tail_term_le {k : ℕ} {R s M Bb : ℝ} (T : Finset (Fin k)) {G : ℂ → ℂ}
    {a b : Fin k → ℂ} (hR : 0 < R) (hs0 : 0 < s) (hsR : s ≤ R) (ha : ∀ i, a i ≠ 0)
    (hGc : ContinuousOn G (Metric.sphere 0 R)) (hGM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G z‖ ≤ M)
    (hM : 0 ≤ M) (hapos : ∀ i, 0 < ‖a i‖) (hs : ∀ i, ‖a i‖ ≤ s) (hb : ∀ i, ‖b i‖ ≤ Bb)
    (n : ℕ) :
    ‖permPairSum (-(n : ℤ) - k) fun j m => if j ∈ T then (∮ z in C(0, R), G z * z ^ m)
        else -(2 * π * I) * ∑ i, b i * a i ^ m‖
      ≤ (2 * π * R) ^ k * ((k : ℝ) ^ k * ((2 * R) ^ (k * (k - 1)) * max M (Bb / R) ^ k
          * (((s / R) ^ (n + k)) ^ T.card * ∏ i, ‖a i‖ ^ (-(n : ℤ) - k)))) := by
  rw [tail_term_eq_mixed hR T hGc a b ha]
  refine norm_circleIntegralPow_le_of_nonneg hR.le fun u hu => ?_
  have hu' : ∀ j, ‖u j‖ = R := fun j => by
    rw [mem_polyCircle.mp hu j, abs_of_pos hR]
  exact norm_sum_mixed_le T hR hs0 hu'
    (fun j => hGM (u j) (mem_sphere_zero_iff_norm.mpr (hu' j))) hM hapos hs hsR hb n

/-- **The whole tail.**  Summing over the nonempty sets of variables left on the
outer contour: each carries at least one factor `(s/R)^{n+k}`, and there are
fewer than `2^k` of them. -/
theorem norm_tail_sum_le {k : ℕ} {R s M Bb : ℝ} {G : ℂ → ℂ} {a b : Fin k → ℂ}
    (hR : 0 < R) (hs0 : 0 < s) (hsR : s ≤ R) (ha : ∀ i, a i ≠ 0)
    (hGc : ContinuousOn G (Metric.sphere 0 R)) (hGM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G z‖ ≤ M)
    (hM : 0 ≤ M) (hapos : ∀ i, 0 < ‖a i‖) (hs : ∀ i, ‖a i‖ ≤ s) (hb : ∀ i, ‖b i‖ ≤ Bb)
    (n : ℕ) :
    ‖∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
        permPairSum (-(n : ℤ) - k) fun j m => if j ∈ T then (∮ z in C(0, R), G z * z ^ m)
          else -(2 * π * I) * ∑ i, b i * a i ^ m‖
      ≤ (2 : ℝ) ^ k * ((2 * π * R) ^ k * ((k : ℝ) ^ k * ((2 * R) ^ (k * (k - 1))
            * max M (Bb / R) ^ k)))
        * ((s / R) ^ (n + k) * ∏ i, ‖a i‖ ^ (-(n : ℤ) - k)) := by
  classical
  set W : ℝ := max M (Bb / R) with hW
  set P : ℝ := ∏ i, ‖a i‖ ^ (-(n : ℤ) - k) with hP
  set q : ℝ := (s / R) ^ (n + k) with hq
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => zpow_nonneg (norm_nonneg _) _
  have hW0 : 0 ≤ W := le_max_of_le_left hM
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by
    rw [hq]
    exact pow_le_one₀ (by positivity) ((div_le_one hR).mpr hsR)
  set K : ℝ := (2 * π * R) ^ k * ((k : ℝ) ^ k * ((2 * R) ^ (k * (k - 1)) * W ^ k)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hterm : ∀ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
      ‖permPairSum (-(n : ℤ) - k) fun j m => if j ∈ T then (∮ z in C(0, R), G z * z ^ m)
        else -(2 * π * I) * ∑ i, b i * a i ^ m‖ ≤ K * (q * P) := by
    intro T hT
    have hTne : T ≠ ∅ := (Finset.mem_erase.mp hT).1
    have hcard : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTne)
    refine (norm_tail_term_le T hR hs0 hsR ha hGc hGM hM hapos hs hb n).trans ?_
    have hpow : q ^ T.card ≤ q := by
      calc q ^ T.card ≤ q ^ 1 := pow_le_pow_of_le_one hq0 hq1 hcard
        _ = q := pow_one q
    rw [hK]
    calc (2 * π * R) ^ k * ((k : ℝ) ^ k * ((2 * R) ^ (k * (k - 1)) * W ^ k * (q ^ T.card * P)))
        ≤ (2 * π * R) ^ k * ((k : ℝ) ^ k * ((2 * R) ^ (k * (k - 1)) * W ^ k * (q * P))) := by
          gcongr
      _ = (2 * π * R) ^ k * ((k : ℝ) ^ k * ((2 * R) ^ (k * (k - 1)) * W ^ k)) * (q * P) := by
          ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Finset.univ : Finset (Fin k)).powerset.erase ∅).card : ℝ) ≤ 2 ^ k := by
    have h1 := Finset.card_erase_le (a := (∅ : Finset (Fin k)))
      (s := (Finset.univ : Finset (Fin k)).powerset)
    have h2 : ((Finset.univ : Finset (Fin k)).powerset).card = 2 ^ k := by
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    have h3 : (((Finset.univ : Finset (Fin k)).powerset.erase ∅).card) ≤ 2 ^ k := by omega
    exact_mod_cast h3
  calc (((Finset.univ : Finset (Fin k)).powerset.erase ∅).card : ℝ) * (K * (q * P))
      ≤ (2 : ℝ) ^ k * (K * (q * P)) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hK0 (mul_nonneg hq0 hP0))
    _ = (2 : ℝ) ^ k * K * (q * P) := by ring

/-- **`eq:exterior-determinant-asymptotic` at a fixed `z`.**  Paper §6,
`thm:exterior-cluster` (iii), with the compact `K` collapsed to the single point
at which the data is given.  For a symbol `G` regular on the closed annulus apart
from a cluster `a` of `k` distinct simple poles with residues `b`, the staircase
minor's relative error against its leading term is at most an explicit constant
times `q^{n+k}`, `q = s/R < 1` with `s` the largest selected modulus and `R` the
outer radius.  Everything in the constant is free of `n`.

By `leading_eq_amplitude` the denominator is `𝒜_k(z)𝔯_k(z)^{-n}` whenever the
residues are the pencil symbol's, so this is `D_{n,k} = 𝒜_k𝔯_k^{-n}(1+O(q^n))`
at that `z`.  The name records the scope: uniformity over a compact `K ⊂ Ω_r`
with a single `q_K` is the next step, not this one. -/
theorem relative_error_le_geom_fixed_z {k : ℕ} {ρ R s M Bb : ℝ} {G : ℂ → ℂ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (a b : Fin k → ℂ) (hinj : Function.Injective a)
    (hin : ∀ i, ρ < ‖a i‖ ∧ ‖a i‖ < R)
    (hGcont : ContinuousOn G ((closedBall 0 R \ ball 0 ρ) \ Set.range a))
    (hGdiff : DifferentiableOn ℂ G ((ball 0 R \ closedBall 0 ρ) \ Set.range a))
    (hGres : ∀ i, Tendsto (fun z => (z - a i) * G z) (𝓝[≠] (a i)) (𝓝 (b i)))
    {B : ℤ → ℂ} (hB : ∀ m : ℤ, B m = (2 * π * I)⁻¹ * ∮ z in C(0, ρ), G z * z ^ (-m - 1))
    (hs0 : 0 < s) (hs : ∀ i, ‖a i‖ ≤ s) (hsR : s ≤ R)
    (hGM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G z‖ ≤ M) (hM : 0 ≤ M)
    (hbne : ∀ i, b i ≠ 0) (hb : ∀ i, ‖b i‖ ≤ Bb) (n : ℕ) :
    ‖(Matrix.of fun i j : Fin k => B ((n : ℤ) - (i.val : ℤ) + (j.val : ℤ))).det
        / ((-1) ^ (k * (k + 1) / 2)
          * (vandermondeProd a ^ 2 * ∏ i, b i * a i ^ (-(n : ℤ) - (k : ℤ)))) - 1‖
      ≤ (2 : ℝ) ^ k * ((2 * π * R) ^ k * ((k : ℝ) ^ k * ((2 * R) ^ (k * (k - 1))
            * max M (Bb / R) ^ k)))
          / ((Nat.factorial k : ℝ) * (2 * π) ^ k
              * (‖vandermondeProd a‖ ^ 2 * ∏ i, ‖b i‖))
        * (s / R) ^ (n + k) := by
  classical
  have hR : 0 < R := lt_of_lt_of_le hρ hρR
  have hane : ∀ i, a i ≠ 0 := by
    intro i h0
    have hlt := (hin i).1
    rw [h0, norm_zero] at hlt
    exact absurd hlt (not_lt.mpr hρ.le)
  have hapos : ∀ i, 0 < ‖a i‖ := fun i => norm_pos_iff.mpr (hane i)
  have hVne : vandermondeProd a ≠ 0 := by
    rw [vandermondeProd_eq_det]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hVpos : (0 : ℝ) < ‖vandermondeProd a‖ ^ 2 := by positivity
  have hBpos : (0 : ℝ) < ∏ i, ‖b i‖ :=
    Finset.prod_pos fun i _ => norm_pos_iff.mpr (hbne i)
  set P : ℝ := ∏ i, ‖a i‖ ^ (-(n : ℤ) - (k : ℤ)) with hPdef
  have hP0 : 0 < P := Finset.prod_pos fun i _ => zpow_pos (hapos i) _
  -- the outer circle lies in the annulus and misses every pole
  have hsubR : Metric.sphere (0 : ℂ) R ⊆ (closedBall 0 R \ ball 0 ρ) \ Set.range a := by
    intro z hz
    have hzn : ‖z‖ = R := by simpa [Complex.dist_eq] using hz
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [mem_closedBall, dist_zero_right, hzn]
    · simp only [mem_ball, dist_zero_right, hzn]
      exact not_lt.mpr hρR
    · rintro ⟨i, rfl⟩
      exact absurd hzn (ne_of_lt (hin i).2)
  -- the split, and the two moduli it involves
  have hdet := det_staircase_cluster_split hρ hρR a b hinj hin hGcont hGdiff hGres hB (n : ℤ)
  have hSbound := norm_tail_sum_le hR hs0 hsR hane (hGcont.mono hsubR) hGM hM hapos hs hb n
  have hprodnorm : ‖∏ i, b i * a i ^ (-(n : ℤ) - (k : ℤ))‖ = (∏ i, ‖b i‖) * P := by
    rw [norm_prod, hPdef, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [norm_mul, norm_zpow]
  have hLnorm : ‖((-1 : ℂ)) ^ (k * (k + 1) / 2)
      * (vandermondeProd a ^ 2 * ∏ i, b i * a i ^ (-(n : ℤ) - (k : ℤ)))‖
      = ‖vandermondeProd a‖ ^ 2 * (∏ i, ‖b i‖) * P := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hprodnorm]
    simp only [norm_neg, norm_one, one_pow, one_mul]
    ring
  have hLne : ((-1 : ℂ)) ^ (k * (k + 1) / 2)
      * (vandermondeProd a ^ 2 * ∏ i, b i * a i ^ (-(n : ℤ) - (k : ℤ))) ≠ 0 := by
    refine norm_ne_zero_iff.mp ?_
    rw [hLnorm]
    positivity
  have hPrenorm : ‖((-1 : ℂ)) ^ (k * (k - 1) / 2)
      / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)‖
      = 1 / ((Nat.factorial k : ℝ) * (2 * π) ^ k) := by
    rw [norm_div, norm_pow, norm_mul, norm_pow]
    simp [abs_of_pos Real.pi_pos]
  -- the relative error is the tail over the leading term
  rw [hdet, div_sub_one hLne, add_sub_cancel_left, norm_div, norm_mul, hLnorm, hPrenorm]
  rw [div_le_iff₀ (by positivity)]
  calc 1 / ((Nat.factorial k : ℝ) * (2 * π) ^ k)
        * ‖∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
            permPairSum (-(n : ℤ) - (k : ℤ)) fun j m =>
              if j ∈ T then (∮ z in C(0, R), G z * z ^ m)
              else -(2 * π * I) * ∑ i, b i * a i ^ m‖
      ≤ 1 / ((Nat.factorial k : ℝ) * (2 * π) ^ k)
        * ((2 : ℝ) ^ k * ((2 * π * R) ^ k * ((k : ℝ) ^ k * ((2 * R) ^ (k * (k - 1))
              * max M (Bb / R) ^ k)))
          * ((s / R) ^ (n + k) * P)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hSbound
    _ = (2 : ℝ) ^ k * ((2 * π * R) ^ k * ((k : ℝ) ^ k * ((2 * R) ^ (k * (k - 1))
            * max M (Bb / R) ^ k)))
          / ((Nat.factorial k : ℝ) * (2 * π) ^ k
              * (‖vandermondeProd a‖ ^ 2 * ∏ i, ‖b i‖))
        * (s / R) ^ (n + k) * (‖vandermondeProd a‖ ^ 2 * (∏ i, ‖b i‖) * P) := by
        have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have h2pi : ((2 : ℝ) * π) ^ k ≠ 0 := by positivity
        field_simp

/-- **`eq:exterior-determinant-asymptotic` at a fixed `z`, in the paper's own
notation.**  The same bound with the denominator written as
`𝒜_k(z)𝔯_k(z)^{-n}`: the symbol is the pencil's `(1-zh)^{-1}`, the cluster is `k`
distinct simple solutions of `h(t) = 1/z`, and the residues are `1/(zf'(a_i))`
with `f = 1-h`, so `leading_eq_amplitude` identifies the leading term with
`eq:exterior-amplitude` times `𝔯_k^{-n}`. -/
theorem relative_error_amplitude_le_geom_fixed_z {k : ℕ} {ρ R s M Bb : ℝ}
    {h : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (a d : Fin k → ℂ) (hinj : Function.Injective a)
    (hin : ∀ i, ρ < ‖a i‖ ∧ ‖a i‖ < R)
    (hroot : ∀ i, h (a i) = z⁻¹) (hderiv : ∀ i, HasDerivAt h (d i) (a i))
    (hdne : ∀ i, d i ≠ 0)
    (hGcont : ContinuousOn (fun t => (1 - z * h t)⁻¹)
      ((closedBall 0 R \ ball 0 ρ) \ Set.range a))
    (hGdiff : DifferentiableOn ℂ (fun t => (1 - z * h t)⁻¹)
      ((ball 0 R \ closedBall 0 ρ) \ Set.range a))
    {B : ℤ → ℂ}
    (hB : ∀ m : ℤ, B m = (2 * π * I)⁻¹ * ∮ t in C(0, ρ), (1 - z * h t)⁻¹ * t ^ (-m - 1))
    (hs0 : 0 < s) (hs : ∀ i, ‖a i‖ ≤ s) (hsR : s ≤ R)
    (hGM : ∀ t ∈ Metric.sphere (0 : ℂ) R, ‖(1 - z * h t)⁻¹‖ ≤ M) (hM : 0 ≤ M)
    (hb : ∀ i, ‖(z * -d i)⁻¹‖ ≤ Bb) (n : ℕ) :
    ‖(Matrix.of fun i j : Fin k => B ((n : ℤ) - (i.val : ℤ) + (j.val : ℤ))).det
        / (exteriorAmplitude z a (fun i => -d i) * (∏ i, a i) ^ (-(n : ℤ))) - 1‖
      ≤ (2 : ℝ) ^ k * ((2 * π * R) ^ k * ((k : ℝ) ^ k * ((2 * R) ^ (k * (k - 1))
            * max M (Bb / R) ^ k)))
          / ((Nat.factorial k : ℝ) * (2 * π) ^ k
              * (‖vandermondeProd a‖ ^ 2 * ∏ i, ‖(z * -d i)⁻¹‖))
        * (s / R) ^ (n + k) := by
  have hane : ∀ i, a i ≠ 0 := by
    intro i h0
    have hlt := (hin i).1
    rw [h0, norm_zero] at hlt
    exact absurd hlt (not_lt.mpr hρ.le)
  have hfd : ∀ i, -d i ≠ 0 := fun i => neg_ne_zero.mpr (hdne i)
  rw [← leading_eq_amplitude hz a (fun i => -d i) hane hfd (n : ℤ)]
  exact relative_error_le_geom_fixed_z hρ hρR a (fun i => (z * -d i)⁻¹) hinj hin hGcont hGdiff
    (fun i => tendsto_sub_mul_pencilSymbol hz (hdne i) (hroot i) (hderiv i)) hB
    hs0 hs hsR hGM hM (fun i => inv_ne_zero (mul_ne_zero hz (hfd i))) hb n

/-! ### Cross-check at rank one -/

/-- The Andréief double sum at `k = 1` is the slot's own functional: there is a
single pair of permutations, both trivial, and its exponent is `e`. -/
theorem permPairSum_one (e : ℤ) (L : Fin 1 → ℤ → ℂ) : permPairSum e L = L 0 e := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1) × Equiv.Perm (Fin 1))) = {(1, 1)} := by
    decide
  rw [permPairSum, huniv, Finset.sum_singleton]
  simp [permPairExp]

/-- **Cross-check at rank one.**  Run through the general decomposition, `k = 1`
returns the identity that `rankOne_residue_bound` obtains directly from
`ResidueDeform`: the coefficient read on the small circle and the one read on the
large circle differ by exactly the residue term.  Sign, prefactor and the
cancellation of `k!` are all pinned by this agreement, and the two derivations
share nothing past `circleIntegral_deform_of_simplePoles`. -/
theorem cluster_split_rankOne {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) {G : ℂ → ℂ}
    {w b₀ : ℂ} (hw : ρ < ‖w‖) (hwR : ‖w‖ < R)
    (hGcont : ContinuousOn G ((closedBall 0 R \ ball 0 ρ) \ {w}))
    (hGdiff : DifferentiableOn ℂ G ((ball 0 R \ closedBall 0 ρ) \ {w}))
    (hGres : Tendsto (fun z => (z - w) * G z) (𝓝[≠] w) (𝓝 b₀)) (n : ℤ) :
    (2 * π * I : ℂ)⁻¹ * (∮ z in C(0, ρ), G z * z ^ (-n - 1)) + b₀ * w ^ (-n - 1)
      = (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, R), G z * z ^ (-n - 1) := by
  classical
  set a : Fin 1 → ℂ := fun _ => w with ha
  set bb : Fin 1 → ℂ := fun _ => b₀ with hbb
  set B : ℤ → ℂ := fun m => (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ), G z * z ^ (-m - 1) with hBdef
  have hrange : Set.range a = {w} := by ext z; simp [ha, eq_comm]
  have hmain := det_staircase_cluster_split (k := 1) hρ hρR a bb
    (fun i j _ => Subsingleton.elim i j) (fun _ => ⟨hw, hwR⟩)
    (by rw [hrange]; exact hGcont) (by rw [hrange]; exact hGdiff)
    (fun _ => hGres) (B := B) (fun m => rfl) n
  have hset : ((Finset.univ : Finset (Fin 1)).powerset).erase ∅ = {Finset.univ} := by decide
  rw [Matrix.det_fin_one, hset, Finset.sum_singleton, permPairSum_one] at hmain
  simp only [Matrix.of_apply, Fin.isValue, Fin.val_zero, Nat.cast_zero, sub_zero, add_zero,
    Finset.mem_univ, ite_true, Fin.prod_univ_one, Nat.factorial_one, Nat.cast_one, one_mul,
    pow_one, ha, hbb] at hmain
  have hvan : vandermondeProd a = 1 := by simp [vandermondeProd, ha]
  rw [hvan, hBdef] at hmain
  norm_num at hmain ⊢
  linear_combination hmain

end ExtSinc
