/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.OsgoodBidisc

/-!
# The monomial expansion in `d` parameters

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`),
`eq:appNF-W`, in the several-parameter case the Newton polyhedron of `thm:Newton-face` reads its
coefficients off:

> `W(x, \mathbf u) = x^r + \sum_{j<r}\sum_{\boldsymbol\kappa\ne 0}
>   a_{j,\boldsymbol\kappa}\,x^j\mathbf u^{\boldsymbol\kappa}`

`OsgoodBidisc` does two parameters; this file does `d` by the same induction, and the induction is
the whole content.  `PolyHyp` is the hypothesis package in the form that **propagates**: global
continuity, holomorphy in each coordinate separately on an open `V ⊇ \overline{B}(0,R)`, and a
bound on the torus of radius `R`.  Peeling the first coordinate replaces `f` by its Cauchy
coefficients `c_j`, and `polyHyp_cauchyCoeff` is the statement that those satisfy the same package
with `M` replaced by `M/R^j` — which is exactly why the induction closes and why the double family
is summable.

Three facts do the work, and none of them is Osgood, Hartogs, or a polydisc theory:

* `Shields.continuous_circleIntegral_param` is already stated over an arbitrary topological
  parameter space, so `c_j` is continuous in the remaining `d` coordinates jointly.
* `Shields.differentiableOn_circleIntegral_param` gives holomorphy of `c_j` in each remaining
  coordinate separately, one coordinate at a time, which is all the induction needs.
* `norm_cauchyCoeff_le` chains: stage `i`'s bound is stage `i+1`'s `M`, so
  `‖a_{\boldsymbol\kappa}‖ ≤ M/R^{|\boldsymbol\kappa|}` and the family is dominated by a `d`-fold
  product of geometric series, `summable_pi_geometric`.

Global continuity in the parameters is a genuine hypothesis rather than a consequence of separate
holomorphy — that would be Hartogs — and it is the same one `PacketConstruction.PacketFamily`
already carries in its `hlog` field at one parameter.  `polyHyp_prod` is the non-vacuity witness.

`OsgoodBidisc.exists_biPowerSeries` is not superseded: it asks nothing global of the first
variable, only `DifferentiableOn` on the closed disc, where `PolyHyp` asks for joint continuity in
every variable.

Sorry-free.
-/

open Complex Metric Filter Topology Set

namespace NewtonBoundary

/-! ### A `d`-fold product of geometric series -/

/-- Peeling the first index of a multi-index. -/
def peelEquiv (d : ℕ) : ℕ × (Fin d → ℕ) ≃ (Fin (d + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun κ := (κ 0, Fin.tail κ)
  left_inv p := by simp [Fin.tail_cons]
  right_inv κ := by simp [Fin.cons_self_tail]

@[simp] theorem peelEquiv_apply {d : ℕ} (p : ℕ × (Fin d → ℕ)) :
    peelEquiv d p = Fin.cons p.1 p.2 := rfl

/-- The monomials of a `d`-fold geometric series are summable over multi-indices. -/
theorem summable_pi_geometric : ∀ (d : ℕ) (t : Fin d → ℝ), (∀ i, 0 ≤ t i) → (∀ i, t i < 1) →
    Summable fun κ : Fin d → ℕ => ∏ i, t i ^ κ i := by
  intro d
  induction d with
  | zero => intro t _ _; exact Summable.of_finite
  | succ d ih =>
    intro t ht0 ht1
    have hIH : Summable fun κ : Fin d → ℕ => ∏ i : Fin d, t i.succ ^ κ i :=
      ih (fun i => t i.succ) (fun i => ht0 _) fun i => ht1 _
    have hgeo : Summable fun j : ℕ => t 0 ^ j :=
      summable_geometric_of_lt_one (ht0 0) (ht1 0)
    have hnf : Summable fun j : ℕ => ‖t 0 ^ j‖ :=
      hgeo.congr fun j => by rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (ht0 0) j)]
    have hng : Summable fun κ : Fin d → ℕ => ‖∏ i : Fin d, t i.succ ^ κ i‖ :=
      hIH.congr fun κ => by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (ht0 i.succ) (κ i))]
    have hmul : Summable fun p : ℕ × (Fin d → ℕ) =>
        t 0 ^ p.1 * ∏ i : Fin d, t i.succ ^ p.2 i :=
      summable_mul_of_summable_norm (R := ℝ) (ι := ℕ) (ι' := Fin d → ℕ)
        (f := fun j : ℕ => t 0 ^ j)
        (g := fun κ : Fin d → ℕ => ∏ i : Fin d, t i.succ ^ κ i) hnf hng
    refine (Equiv.summable_iff (peelEquiv d)).mp (hmul.congr fun p => ?_)
    simp only [Function.comp_apply, peelEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]

/-! ### The hypothesis package -/

/-- The hypotheses of the expansion, in the form the induction propagates.  `V` carries the
holomorphy and must contain the closed disc of radius `R`; the bound is on the torus. -/
structure PolyHyp (d : ℕ) (R M : ℝ) (V : Set ℂ) (f : (Fin d → ℂ) → ℂ) : Prop where
  /-- Joint continuity in the parameters.  Not a consequence of separate holomorphy. -/
  cont : Continuous f
  /-- Holomorphy in each coordinate separately. -/
  hol : ∀ (i : Fin d) (u : Fin d → ℂ), DifferentiableOn ℂ (fun z => f (Function.update u i z)) V
  /-- The bound on the torus of radius `R`. -/
  bdd : ∀ u : Fin d → ℂ, (∀ i, ‖u i‖ = R) → ‖f u‖ ≤ M

/-- `Function.update` of a `Fin.cons` at a successor index is a `Fin.cons` of the update. -/
theorem update_cons_succ {d : ℕ} (z : ℂ) (u : Fin d → ℂ) (i : Fin d) (w : ℂ) :
    Function.update (Fin.cons z u : Fin (d + 1) → ℂ) i.succ w
      = (Fin.cons z (Function.update u i w) : Fin (d + 1) → ℂ) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero, Fin.cons_zero]
  · rw [Fin.cons_succ]
    by_cases hk : k = i
    · subst hk; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (by simpa using hk), Fin.cons_succ,
        Function.update_of_ne hk]

/-- `Function.update` at the first index rebuilds the tuple as a `Fin.cons` on the tail. -/
theorem update_zero_eq_cons {d : ℕ} (u : Fin (d + 1) → ℂ) (z : ℂ) :
    Function.update u 0 z = (Fin.cons z (Fin.tail u) : Fin (d + 1) → ℂ) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [Function.update_self, Fin.cons_zero]
  · rw [Function.update_of_ne (Fin.succ_ne_zero k), Fin.cons_succ]
    rfl

/-- **Non-vacuity.**  The `d`-fold product of the coordinates satisfies the package, with
`M = R^d`: the hypotheses are not empty, and the expansion of this witness is the single monomial
`\mathbf u^{(1,\dots,1)}`. -/
theorem polyHyp_prod {d : ℕ} {R : ℝ} (_hR : 0 < R) :
    PolyHyp d R (R ^ d) univ fun u : Fin d → ℂ => ∏ i, u i := by
  classical
  refine ⟨continuous_finsetProd _ fun i _ => continuous_apply i, fun i u => ?_, fun u hu => ?_⟩
  · have heq : ∀ z : ℂ, ∏ k, Function.update u i z k
        = z * ∏ k ∈ Finset.univ \ {i}, u k :=
      fun z => Finset.prod_update_of_mem (Finset.mem_univ i) u z
    have hdiff : DifferentiableOn ℂ
        (fun z : ℂ => z * ∏ k ∈ Finset.univ \ {i}, u k) univ :=
      (differentiable_id.mul_const _).differentiableOn
    exact hdiff.congr fun z _ => heq z
  · rw [norm_prod, Finset.prod_congr rfl fun i _ => hu i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-! ### The inductive step -/

/-- **The package propagates.**  The Cauchy coefficients of the first variable satisfy the same
hypotheses in the remaining `d`, with `M` replaced by `M/R^j`.  Continuity comes from
`Shields.continuous_circleIntegral_param` over the arbitrary parameter space `Fin d → ℂ`,
holomorphy from `differentiableOn_cauchyCoeff_param` one coordinate at a time, and the bound from
`norm_cauchyCoeff_le`. -/
theorem polyHyp_cauchyCoeff {d : ℕ} {R M : ℝ} (hR : 0 < R) {V : Set ℂ} (hV : IsOpen V)
    {f : (Fin (d + 1) → ℂ) → ℂ} (hf : PolyHyp (d + 1) R M V f) (j : ℕ) :
    PolyHyp d R (M / R ^ j) V fun u' => cauchyCoeff (fun z => f (Fin.cons z u')) R j := by
  have hker : ∀ θ : ℝ, circleMap (0 : ℂ) R θ ≠ 0 := fun θ =>
    circleMap_ne_center (c := (0 : ℂ)) (R := R) hR.ne' (θ := θ)
  have hcons : Continuous fun p : (Fin d → ℂ) × ℝ =>
      (Fin.cons (circleMap (0 : ℂ) R p.2) p.1 : Fin (d + 1) → ℂ) :=
    Continuous.finCons ((continuous_circleMap (0 : ℂ) R).comp continuous_snd) continuous_fst
  have hconsCont : Continuous fun p : (Fin d → ℂ) × ℝ =>
      f (Fin.cons (circleMap (0 : ℂ) R p.2) p.1) := hf.cont.comp hcons
  refine ⟨?_, ?_, ?_⟩
  · -- continuity in the remaining parameters
    have hinv : Continuous fun p : (Fin d → ℂ) × ℝ => (circleMap (0 : ℂ) R p.2)⁻¹ :=
      (((continuous_circleMap (0 : ℂ) R).comp continuous_snd)).inv₀ fun p => hker p.2
    have hF : Continuous fun p : (Fin d → ℂ) × ℝ =>
        (circleMap (0 : ℂ) R p.2)⁻¹ ^ j * (circleMap (0 : ℂ) R p.2)⁻¹ *
          f (Fin.cons (circleMap (0 : ℂ) R p.2) p.1) :=
      ((hinv.pow j).mul hinv).mul hconsCont
    have hint := Shields.continuous_circleIntegral_param
      (fun (u' : Fin d → ℂ) (z : ℂ) => z⁻¹ ^ j * z⁻¹ * f (Fin.cons z u')) hF
    have heq : (fun u' : Fin d → ℂ => cauchyCoeff (fun z => f (Fin.cons z u')) R j)
        = fun u' => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∮ z in C((0 : ℂ), R), z⁻¹ ^ j * z⁻¹ * f (Fin.cons z u') := by
      funext u'; rw [cauchyCoeff, smul_eq_mul]
    rw [heq]
    exact continuous_const.mul hint
  · -- holomorphy in each remaining coordinate
    intro i u'
    have hjoint : Continuous fun p : ℂ × ℝ =>
        f (Fin.cons (circleMap (0 : ℂ) R p.2) (Function.update u' i p.1)) := by
      have hup : Continuous fun p : ℂ × ℝ => (Function.update u' i p.1 : Fin d → ℂ) :=
        Continuous.update continuous_const i continuous_fst
      exact hconsCont.comp (hup.prodMk continuous_snd)
    have hwhol : ∀ ζ : ℂ, DifferentiableOn ℂ
        (fun w => f (Fin.cons ζ (Function.update u' i w))) V := by
      intro ζ
      have := hf.hol i.succ (Fin.cons ζ u')
      refine this.congr fun w _ => ?_
      rw [update_cons_succ]
    have hpar := differentiableOn_cauchyCoeff_param hV hR
      (f := fun z w => f (Fin.cons z (Function.update u' i w))) hjoint hwhol j
    exact hpar
  · -- the bound
    intro u' hu'
    refine norm_cauchyCoeff_le hR j fun z hz => hf.bdd (Fin.cons z u') fun k => ?_
    refine Fin.cases ?_ (fun k => ?_) k
    · rwa [Fin.cons_zero]
    · rw [Fin.cons_succ]; exact hu' k

/-! ### The expansion -/

/-- **`eq:appNF-W` in `d` parameters.**  Under `PolyHyp` the function has an absolutely summable
monomial expansion on the open polydisc of radius `R`, with `‖a_κ‖ ≤ M/R^{|κ|}`.

The proof is induction on `d` with `polyHyp_cauchyCoeff` as the step; nothing several-variable is
assumed beyond joint continuity, and no polydisc Cauchy theory is used. -/
theorem exists_pi_expansion : ∀ (d : ℕ) {R M : ℝ}, 0 < R → ∀ {V : Set ℂ}, IsOpen V →
    closedBall (0 : ℂ) R ⊆ V → ∀ {f : (Fin d → ℂ) → ℂ}, PolyHyp d R M V f →
      ∃ a : (Fin d → ℕ) → ℂ,
        (∀ κ : Fin d → ℕ, ‖a κ‖ ≤ M / R ^ (∑ i, κ i)) ∧
          ∀ u : Fin d → ℂ, (∀ i, ‖u i‖ < R) →
            HasSum (fun κ : Fin d → ℕ => a κ * ∏ i, u i ^ κ i) (f u) := by
  intro d
  induction d with
  | zero =>
    intro R M hR V _ _ f hf
    refine ⟨fun _ => f (fun i => i.elim0), fun κ => ?_, fun u _ => ?_⟩
    · have hsum : ∑ i : Fin 0, κ i = 0 := by simp
      rw [hsum, pow_zero, div_one]
      exact hf.bdd _ fun i => i.elim0
    · rw [(Subsingleton.elim (fun i : Fin 0 => i.elim0) u : (fun i : Fin 0 => i.elim0) = u)]
      simp
  | succ d ih =>
    intro R M hR V hV hRV f hf
    classical
    set c : ℕ → (Fin d → ℂ) → ℂ :=
      fun j u' => cauchyCoeff (fun z => f (Fin.cons z u')) R j with hcdef
    have hstep : ∀ j, PolyHyp d R (M / R ^ j) V (c j) := fun j =>
      polyHyp_cauchyCoeff hR hV hf j
    choose a ha hasum using fun j => ih hR hV hRV (hstep j)
    refine ⟨fun κ => a (κ 0) (Fin.tail κ), fun κ => ?_, fun u hu => ?_⟩
    · have hb := ha (κ 0) (Fin.tail κ)
      have hsum : ∑ i : Fin (d + 1), κ i = κ 0 + ∑ i : Fin d, Fin.tail κ i :=
        Fin.sum_univ_succ κ
      rw [hsum, pow_add, ← div_div]
      exact hb
    -- the double family
    · have hM0 : 0 ≤ M := by
        have hcirc : ∀ i : Fin (d + 1), ‖(fun _ : Fin (d + 1) => (R : ℂ)) i‖ = R := by
          intro i; simp [abs_of_pos hR]
        exact le_trans (norm_nonneg _) (hf.bdd _ hcirc)
      have hutail : ∀ i : Fin d, ‖Fin.tail u i‖ < R := fun i => hu i.succ
      have hrow : ∀ j, HasSum
          (fun κ' : Fin d → ℕ => a j κ' * ∏ i, Fin.tail u i ^ κ' i) (c j (Fin.tail u)) :=
        fun j => hasum j (Fin.tail u) hutail
      have hcol : HasSum (fun j => c j (Fin.tail u) * u 0 ^ j) (f u) := by
        have hd0 : DifferentiableOn ℂ (fun z => f (Fin.cons z (Fin.tail u)))
            (closedBall 0 R) := by
          have := (hf.hol 0 u).mono hRV
          refine this.congr fun z _ => ?_
          rw [update_zero_eq_cons]
        have := hasSum_cauchyCoeff hR hd0 (hu 0)
        rw [Fin.cons_self_tail] at this
        exact this
      -- domination
      have hquot : ∀ i : Fin (d + 1), 0 ≤ ‖u i‖ / R := fun i => by positivity
      have hquot1 : ∀ i : Fin (d + 1), ‖u i‖ / R < 1 := fun i => by
        rw [div_lt_one hR]; exact hu i
      have hgeo : Summable fun κ : Fin (d + 1) → ℕ => M * ∏ i, (‖u i‖ / R) ^ κ i :=
        (summable_pi_geometric (d + 1) (fun i => ‖u i‖ / R) hquot hquot1).mul_left M
      have hdom : ∀ κ : Fin (d + 1) → ℕ,
          ‖a (κ 0) (Fin.tail κ) * ∏ i, u i ^ κ i‖ ≤ M * ∏ i, (‖u i‖ / R) ^ κ i := by
        intro κ
        have hb : ‖a (κ 0) (Fin.tail κ)‖ ≤ M / R ^ (∑ i, κ i) := by
          have hb0 := ha (κ 0) (Fin.tail κ)
          rw [Fin.sum_univ_succ κ, pow_add, ← div_div]
          exact hb0
        have hprod : ‖∏ i, u i ^ κ i‖ = ∏ i, ‖u i‖ ^ κ i := by
          rw [norm_prod]
          exact Finset.prod_congr rfl fun i _ => norm_pow _ _
        have hstep1 : ‖a (κ 0) (Fin.tail κ) * ∏ i, u i ^ κ i‖
            ≤ (M / R ^ (∑ i, κ i)) * ∏ i, ‖u i‖ ^ κ i := by
          rw [norm_mul, hprod]
          exact mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg fun i _ => by positivity)
        refine hstep1.trans (le_of_eq ?_)
        have hRne : (R : ℝ) ≠ 0 := hR.ne'
        have hsplit : ∏ i, (‖u i‖ / R) ^ κ i
            = (∏ i, ‖u i‖ ^ κ i) / R ^ (∑ i, κ i) := by
          have h1 : ∀ i : Fin (d + 1), (‖u i‖ / R) ^ κ i = ‖u i‖ ^ κ i / R ^ κ i :=
            fun i => div_pow _ _ _
          rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_div_distrib,
            Finset.prod_pow_eq_pow_sum]
        rw [hsplit]
        field_simp
      have hsummable : Summable fun κ : Fin (d + 1) → ℕ =>
          a (κ 0) (Fin.tail κ) * ∏ i, u i ^ κ i :=
        Summable.of_norm_bounded hgeo hdom
      -- the sum, via the peeling equivalence
      set e : ℕ × (Fin d → ℕ) ≃ (Fin (d + 1) → ℕ) := peelEquiv d with hedef
      have hcomp : ∀ p : ℕ × (Fin d → ℕ),
          (fun κ : Fin (d + 1) → ℕ => a (κ 0) (Fin.tail κ) * ∏ i, u i ^ κ i) (e p)
            = u 0 ^ p.1 * (a p.1 p.2 * ∏ i, Fin.tail u i ^ p.2 i) := by
        intro p
        simp only [hedef, peelEquiv_apply, Fin.cons_zero, Fin.tail_cons,
          Fin.prod_univ_succ, Fin.cons_succ, Fin.tail]
        ring
      have hsumP : Summable fun p : ℕ × (Fin d → ℕ) =>
          u 0 ^ p.1 * (a p.1 p.2 * ∏ i, Fin.tail u i ^ p.2 i) := by
        refine ((Equiv.summable_iff e).mpr hsummable).congr fun p => ?_
        exact hcomp p
      have hinner : ∀ j : ℕ,
          ∑' κ' : Fin d → ℕ, u 0 ^ j * (a j κ' * ∏ i, Fin.tail u i ^ κ' i)
            = c j (Fin.tail u) * u 0 ^ j := by
        intro j
        rw [tsum_mul_left, (hrow j).tsum_eq]
        ring
      have hval : ∑' p : ℕ × (Fin d → ℕ),
          u 0 ^ p.1 * (a p.1 p.2 * ∏ i, Fin.tail u i ^ p.2 i) = f u := by
        rw [hsumP.tsum_prod' (fun b => hsumP.prod_factor b), tsum_congr hinner, hcol.tsum_eq]
      have hfinal : ∑' κ : Fin (d + 1) → ℕ, a (κ 0) (Fin.tail κ) * ∏ i, u i ^ κ i = f u := by
        rw [← hval]
        exact (e.tsum_eq _).symm.trans (tsum_congr hcomp)
      exact hfinal ▸ hsummable.hasSum

end NewtonBoundary
