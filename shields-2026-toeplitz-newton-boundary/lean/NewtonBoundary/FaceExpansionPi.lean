/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.OsgoodPolydisc
import NewtonBoundary.NewtonFace

/-!
# The face expansion for a family in `d` parameters

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`),
`lem:appNF-face-expansion` in the several-parameter case.

`NewtonFace.mono_face_expansion` proves the expansion for an *abstract* monomial family: its
hypotheses are absolute summability of `a_{j,\boldsymbol\kappa}z^j\boldsymbol\lambda^{\boldsymbol
\kappa}` on a polydisc, local finiteness of the weighted support, and the balance
`eq:appNF-balance`.  `FaceExpansionAnalytic` discharges the first two at one parameter; with
`OsgoodPolydisc.exists_pi_expansion` available they are discharged for `d`.

Two facts do it, and neither needs the balance:

* **Local finiteness.**  `NewtonFace`'s own header records this as the deduction it does not make:
  every `μ_ℓ` positive means a bounded weight bounds `j` and each `κ_ℓ`.
  `monoWeight_support_finite` makes it, and it makes it one coordinate at a time —
  `μ_ℓκ_ℓ ≤ ⟨μ,κ⟩ < r+1` gives `κ_ℓ < (r+1)/μ_ℓ` with no minimum over the coordinates, so `d = 0`
  is not a special case.
* **Summability.**  Cauchy's estimate `‖a_{j,κ}‖ ≤ M/R^{|κ|}` and a bounded `x`-degree dominate the
  family by a finite `x`-sum times a `d`-fold geometric series in the parameters —
  `summable_monoValue_pi`, resting on `OsgoodPolydisc.summable_pi_geometric`.

`exists_pi_face_expansion` feeds them to `NewtonFace.exists_weight_gap` and
`NewtonFace.mono_face_expansion`, and states the result on `scaledMonoValue`, the scaled point
`x = z/n`, `\mathbf u = \boldsymbol\lambda n^{-\boldsymbol\mu}` the lemma is about.

`exists_face_of_support` then removes the balance too.  With positive weights and a bounded
`x`-degree the support below any level is finite, so the weight **attains** its minimum on the
support — `exists_min_monoWeight` — and the balance holds at that value rather than at an assumed
one.  The exposed face `eq:appNF-face-D` comes out nonempty and finite, with `r ≤ r_0` from the
monic term `x^{r_0}`.  So for a fixed weight vector nothing about the expansion is assumed; what a
Newton *polyhedron* would add is the faces across all `\boldsymbol\mu` at once.

Sorry-free.
-/

open Complex Metric Filter Topology Set

namespace NewtonBoundary

variable {d : ℕ}

/-! ### Local finiteness of the weighted support -/

/-- **The weighted support below `r + 1` is finite.**  A bounded `x`-degree caps `j`, and each
`μ_ℓκ_ℓ` is at most the whole weight, so `κ_ℓ < (r+1)/μ_ℓ`.  The bound is per coordinate, so no
minimum over the coordinates enters and `d = 0` is not a special case. -/
theorem monoWeight_support_finite {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {r : ℝ} {r₀ : ℕ}
    {a : ℕ × (Fin d → ℕ) → ℂ} (ha0 : ∀ i : ℕ × (Fin d → ℕ), r₀ < i.1 → a i = 0) :
    {i : ℕ × (Fin d → ℕ) | a i ≠ 0 ∧ monoWeight μ i < r + 1}.Finite := by
  classical
  refine Set.Finite.subset (Finset.finite_toSet
    ((Finset.range (r₀ + 1)) ×ˢ (Fintype.piFinset fun ℓ => Finset.range ⌈(r + 1) / μ ℓ⌉₊))) ?_
  rintro ⟨j, κ⟩ ⟨hne, hw⟩
  have hjle : j ≤ r₀ := by
    by_contra hcon
    exact hne (ha0 (j, κ) (by omega))
  have hnn : ∀ ℓ : Fin d, 0 ≤ μ ℓ * (κ ℓ : ℝ) := fun ℓ =>
    mul_nonneg (hμ ℓ).le (Nat.cast_nonneg _)
  have hjr : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hsum : ∑ ℓ, μ ℓ * (κ ℓ : ℝ) < r + 1 := by
    rw [monoWeight] at hw
    linarith
  refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
  refine Fintype.mem_piFinset.mpr fun ℓ => Finset.mem_range.mpr ?_
  have hterm : μ ℓ * (κ ℓ : ℝ) ≤ ∑ ℓ', μ ℓ' * (κ ℓ' : ℝ) :=
    Finset.single_le_sum (fun ℓ' _ => hnn ℓ') (Finset.mem_univ ℓ)
  have hlt : (κ ℓ : ℝ) < (r + 1) / μ ℓ := by
    rw [lt_div_iff₀ (hμ ℓ)]
    nlinarith
  exact_mod_cast lt_of_lt_of_le hlt (Nat.le_ceil _)

/-! ### Summability of the monomial family -/

/-- **The monomial family is absolutely summable on the polydisc.**  The `x`-degree is bounded, so
the family splits as a finite sum in `j` against a `d`-fold geometric series in the parameters, the
Cauchy estimate `‖a_{j,κ}‖ ≤ M/R^{|κ|}` supplying the geometric ratio. -/
theorem summable_monoValue_pi {R M : ℝ} (hR : 0 < R) {r₀ : ℕ} {a : ℕ × (Fin d → ℕ) → ℂ}
    (ha : ∀ i : ℕ × (Fin d → ℕ), ‖a i‖ ≤ M / R ^ (∑ ℓ, i.2 ℓ))
    (ha0 : ∀ i : ℕ × (Fin d → ℕ), r₀ < i.1 → a i = 0)
    {z : ℂ} {lam : Fin d → ℂ} (hlam : ∀ ℓ, ‖lam ℓ‖ < R) :
    Summable fun i : ℕ × (Fin d → ℕ) => ‖a i * monoValue z lam i‖ := by
  classical
  have hM0 : 0 ≤ M := by
    have h := ha (0, fun _ => 0)
    have hz : (∑ ℓ : Fin d, (0 : ℕ)) = 0 := by simp
    rw [hz, pow_zero, div_one] at h
    exact le_trans (norm_nonneg _) h
  have hq0 : ∀ ℓ, 0 ≤ ‖lam ℓ‖ / R := fun ℓ => by positivity
  have hq1 : ∀ ℓ, ‖lam ℓ‖ / R < 1 := fun ℓ => by rw [div_lt_one hR]; exact hlam ℓ
  set F : ℕ → ℝ := fun j => if j ≤ r₀ then M * ‖z‖ ^ j else 0 with hFdef
  set G : (Fin d → ℕ) → ℝ := fun κ => ∏ ℓ, (‖lam ℓ‖ / R) ^ κ ℓ with hGdef
  have hFnn : ∀ j, 0 ≤ F j := by
    intro j
    simp only [hFdef]
    split_ifs with h
    · positivity
    · exact le_refl 0
  have hGnn : ∀ κ, 0 ≤ G κ := fun κ =>
    Finset.prod_nonneg fun ℓ _ => pow_nonneg (hq0 ℓ) _
  have hFs : Summable F := by
    refine summable_of_hasFiniteSupport
      (Set.Finite.subset (Finset.range (r₀ + 1)).finite_toSet fun j hj => ?_)
    by_contra hc
    have hjr : ¬ j ≤ r₀ := fun h =>
      hc (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
    exact hj (by simp only [hFdef, ite_eq_right hjr])
  have hGs : Summable G := summable_pi_geometric d (fun ℓ => ‖lam ℓ‖ / R) hq0 hq1
  have hFn : Summable fun j => ‖F j‖ :=
    hFs.congr fun j => by rw [Real.norm_eq_abs, abs_of_nonneg (hFnn j)]
  have hGn : Summable fun κ => ‖G κ‖ :=
    hGs.congr fun κ => by rw [Real.norm_eq_abs, abs_of_nonneg (hGnn κ)]
  have hprod : Summable fun p : ℕ × (Fin d → ℕ) => F p.1 * G p.2 :=
    summable_mul_of_summable_norm (R := ℝ) (ι := ℕ) (ι' := Fin d → ℕ) (f := F) (g := G) hFn hGn
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) hprod
  obtain ⟨j, κ⟩ := i
  by_cases hj : j ≤ r₀
  · have hbnd : ‖a (j, κ)‖ ≤ M / R ^ (∑ ℓ, κ ℓ) := ha (j, κ)
    have hval : ‖monoValue z lam (j, κ)‖ = ‖z‖ ^ j * ∏ ℓ, ‖lam ℓ‖ ^ κ ℓ := by
      rw [monoValue, norm_mul, norm_pow, norm_prod]
      exact congrArg _ (Finset.prod_congr rfl fun ℓ _ => norm_pow _ _)
    have hsplit : G κ = (∏ ℓ, ‖lam ℓ‖ ^ κ ℓ) / R ^ (∑ ℓ, κ ℓ) := by
      simp only [hGdef]
      have h1 : ∀ ℓ : Fin d, (‖lam ℓ‖ / R) ^ κ ℓ = ‖lam ℓ‖ ^ κ ℓ / R ^ κ ℓ :=
        fun ℓ => div_pow _ _ _
      rw [Finset.prod_congr rfl fun ℓ _ => h1 ℓ, Finset.prod_div_distrib,
        Finset.prod_pow_eq_pow_sum]
    have hFj : F j = M * ‖z‖ ^ j := by simp only [hFdef, ite_eq_left hj]
    rw [norm_mul, hval, hFj, hsplit]
    have hstep : ‖a (j, κ)‖ * (‖z‖ ^ j * ∏ ℓ, ‖lam ℓ‖ ^ κ ℓ)
        ≤ (M / R ^ (∑ ℓ, κ ℓ)) * (‖z‖ ^ j * ∏ ℓ, ‖lam ℓ‖ ^ κ ℓ) := by
      refine mul_le_mul_of_nonneg_right hbnd ?_
      exact mul_nonneg (pow_nonneg (norm_nonneg z) j)
        (Finset.prod_nonneg fun ℓ _ => pow_nonneg (norm_nonneg _) _)
    refine hstep.trans (le_of_eq ?_)
    have hRne : (R : ℝ) ≠ 0 := hR.ne'
    field_simp
  · have hz0 : a (j, κ) = 0 := ha0 (j, κ) (by omega)
    rw [hz0, zero_mul, norm_zero]
    exact mul_nonneg (hFnn j) (hGnn κ)

/-! ### The expansion -/

/-- **`lem:appNF-face-expansion` for a `d`-parameter family.**  Under the Cauchy estimate on the
coefficients, a bounded `x`-degree, positive weights and the balance `eq:appNF-balance`, the scaled
series is the exposed face up to `O(n^{-δ})` with an explicit constant and an explicit `δ ∈ (0,1]`.

Everything but the balance is discharged here rather than assumed: `monoWeight_support_finite` gives
`eq:appNF-delta-D`'s local finiteness and `summable_monoValue_pi` the absolute convergence on the
polydisc. -/
theorem exists_pi_face_expansion {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {R M : ℝ} (hR : 0 < R)
    {r₀ : ℕ} {a : ℕ × (Fin d → ℕ) → ℂ}
    (ha : ∀ i : ℕ × (Fin d → ℕ), ‖a i‖ ≤ M / R ^ (∑ ℓ, i.2 ℓ))
    (ha0 : ∀ i : ℕ × (Fin d → ℕ), r₀ < i.1 → a i = 0)
    {r : ℝ} (hbal : ∀ i, a i ≠ 0 → r ≤ monoWeight μ i)
    {z : ℂ} {lam : Fin d → ℂ} (hlam : ∀ ℓ, ‖lam ℓ‖ < R) :
    ∃ (δ : ℝ) (F : Finset (ℕ × (Fin d → ℕ))), 0 < δ ∧ δ ≤ 1 ∧
      (∀ i ∈ F, monoWeight μ i = r) ∧
        ∀ n : ℝ, 1 ≤ n →
          ‖((n ^ r : ℝ) : ℂ) * (∑' i, a i * scaledMonoValue μ z lam n i)
              - ∑ i ∈ F, a i * monoValue z lam i‖
            ≤ n ^ (-δ) * ∑' i, ‖a i * monoValue z lam i‖ := by
  classical
  have hlf : {i : ℕ × (Fin d → ℕ) | a i ≠ 0 ∧ monoWeight μ i < r + 1}.Finite :=
    monoWeight_support_finite hμ ha0
  have hsum : Summable fun i : ℕ × (Fin d → ℕ) => ‖a i * monoValue z lam i‖ :=
    summable_monoValue_pi hR ha ha0 hlam
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_weight_gap (a := a) (wt := monoWeight μ) (r := r) hlf hbal
  refine ⟨δ, (face_finite (a := a) (wt := monoWeight μ) (r := r) hlf).toFinset, hδ0, hδ1,
    fun i hi => ((face_finite hlf).mem_toFinset.mp hi).2, fun n hn => ?_⟩
  refine mono_face_expansion hsum hδ0.le hn
    (fun i hi => ((face_finite hlf).mem_toFinset.mp hi).2) fun i hai hiF => ?_
  exact hδ i hai fun hw => hiF ((face_finite hlf).mem_toFinset.mpr ⟨hai, hw⟩)

/-! ### The exposed face exists -/

/-- **The weight attains its minimum on the support.**  A bounded `x`-degree and positive weights
make the support below any level finite, so the infimum of `eq:appNF-balance` is a minimum: the
balance holds at an attained value rather than being assumed at a given one.  This is
`eq:appNF-face-D` being nonempty. -/
theorem exists_min_monoWeight {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {r₀ : ℕ}
    {a : ℕ × (Fin d → ℕ) → ℂ} (ha0 : ∀ i : ℕ × (Fin d → ℕ), r₀ < i.1 → a i = 0)
    {i₁ : ℕ × (Fin d → ℕ)} (hi₁ : a i₁ ≠ 0) :
    ∃ i₀ : ℕ × (Fin d → ℕ), a i₀ ≠ 0 ∧
      ∀ i : ℕ × (Fin d → ℕ), a i ≠ 0 → monoWeight μ i₀ ≤ monoWeight μ i := by
  classical
  set K : ℝ := monoWeight μ i₁ with hK
  have hfin : {i : ℕ × (Fin d → ℕ) | a i ≠ 0 ∧ monoWeight μ i < K + 1}.Finite :=
    monoWeight_support_finite hμ ha0
  have hmem₁ : i₁ ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hi₁, by rw [hK]; linarith⟩
  obtain ⟨i₀, hi₀, hmin⟩ := hfin.toFinset.exists_min_image (monoWeight μ) ⟨i₁, hmem₁⟩
  obtain ⟨ha₀, hlt₀⟩ := hfin.mem_toFinset.mp hi₀
  refine ⟨i₀, ha₀, fun i hai => ?_⟩
  by_cases hi : monoWeight μ i < K + 1
  · exact hmin i (hfin.mem_toFinset.mpr ⟨hai, hi⟩)
  · have hKi₁ : monoWeight μ i₀ ≤ K := le_trans (hmin i₁ hmem₁) (le_of_eq hK.symm)
    linarith [not_lt.mp hi]

/-- **`lem:appNF-face-expansion` with the exposed face produced rather than assumed.**  The
balance `eq:appNF-balance` is no longer a hypothesis: `r` is the minimum of the weight on the
support, the face is nonempty, and if the family is monic of degree `r₀` in `x` then `r ≤ r₀`. -/
theorem exists_face_of_support {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) {R M : ℝ} (hR : 0 < R)
    {r₀ : ℕ} {a : ℕ × (Fin d → ℕ) → ℂ}
    (ha : ∀ i : ℕ × (Fin d → ℕ), ‖a i‖ ≤ M / R ^ (∑ ℓ, i.2 ℓ))
    (ha0 : ∀ i : ℕ × (Fin d → ℕ), r₀ < i.1 → a i = 0)
    (hmonic : a (r₀, (0 : Fin d → ℕ)) ≠ 0)
    {z : ℂ} {lam : Fin d → ℂ} (hlam : ∀ ℓ, ‖lam ℓ‖ < R) :
    ∃ (r δ : ℝ) (F : Finset (ℕ × (Fin d → ℕ))), 0 < δ ∧ δ ≤ 1 ∧ F.Nonempty ∧ r ≤ (r₀ : ℝ) ∧
      (∀ i ∈ F, monoWeight μ i = r) ∧ (∀ i, a i ≠ 0 → r ≤ monoWeight μ i) ∧
        ∀ n : ℝ, 1 ≤ n →
          ‖((n ^ r : ℝ) : ℂ) * (∑' i, a i * scaledMonoValue μ z lam n i)
              - ∑ i ∈ F, a i * monoValue z lam i‖
            ≤ n ^ (-δ) * ∑' i, ‖a i * monoValue z lam i‖ := by
  classical
  obtain ⟨i₀, ha₀, hmin⟩ := exists_min_monoWeight hμ ha0 hmonic
  set r : ℝ := monoWeight μ i₀ with hrdef
  have hbal : ∀ i, a i ≠ 0 → r ≤ monoWeight μ i := hmin
  have hrr₀ : r ≤ (r₀ : ℝ) := by
    have := hmin (r₀, (0 : Fin d → ℕ)) hmonic
    rwa [monoWeight_monic] at this
  have hlf : {i : ℕ × (Fin d → ℕ) | a i ≠ 0 ∧ monoWeight μ i < r + 1}.Finite :=
    monoWeight_support_finite hμ ha0
  have hsum : Summable fun i : ℕ × (Fin d → ℕ) => ‖a i * monoValue z lam i‖ :=
    summable_monoValue_pi hR ha ha0 hlam
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_weight_gap (a := a) (wt := monoWeight μ) (r := r) hlf hbal
  have hface := face_finite (a := a) (wt := monoWeight μ) (r := r) hlf
  refine ⟨r, δ, hface.toFinset, hδ0, hδ1, ⟨i₀, hface.mem_toFinset.mpr ⟨ha₀, rfl⟩⟩, hrr₀,
    fun i hi => (hface.mem_toFinset.mp hi).2, hbal, fun n hn => ?_⟩
  refine mono_face_expansion hsum hδ0.le hn
    (fun i hi => (hface.mem_toFinset.mp hi).2) fun i hai hiF => ?_
  exact hδ i hai fun hw => hiF (hface.mem_toFinset.mpr ⟨hai, hw⟩)

end NewtonBoundary
