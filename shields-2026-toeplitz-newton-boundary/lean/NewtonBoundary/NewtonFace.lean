import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Common

/-!
# The weighted Newton-face expansion

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A «Finite Newton-face
classification» (`app:Newton-proof`), `lem:appNF-face-expansion` (`eq:appNF-W-expand`,
`eq:appNF-B-expand`) with the weight data `eq:appNF-balance`, `eq:appNF-delta-D`,
`eq:appNF-delta-N`, `eq:appNF-delta`.

The lemma is formalized as an estimate on an abstract summable weighted family, because
that is its content.  A monomial `x^j u^κ` of `eq:appNF-W` evaluated at the scaled point
`x = z/n`, `u = λ n^{-μ}` and multiplied by `n^r` contributes
`n^{r - j - ⟨μ,κ⟩} z^j λ^κ`; the terms of weight exactly `r` assemble `P_λ` of
`eq:appNF-P`, and the balance `eq:appNF-balance` together with the gap
`eq:appNF-delta-D` damps every other term by `n^{-δ_D}`.  That argument uses only the
weight function, the balance inequality and absolute convergence on the polydisc, so
those are the hypotheses here.  The several-variable Weierstrass preparation
`eq:appNF-Weierstrass` that produces `W` and `B` in the first place is **not**
formalized.  At revision `8e45b0548034eeda677a64e1e0b07837390835b6` Mathlib carries
Weierstrass division and preparation only for formal power series in one variable over
an adically complete ring (`Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean`,
`IsWeierstrassFactorization`), which asserts nothing about convergence; the analytic
several-variable statement — a unit `U` holomorphic and non-vanishing on a polydisc — has
no counterpart there, and `Mathlib/Analysis/Analytic/` has none either.

Proved here:

* `face_expansion`, `face_expansion_scaled` — the estimate itself, for a summable family
  `a i * m i` graded by a real weight `wt i`.  The `O_{K,M}(n^{-δ_D})` of
  `eq:appNF-W-expand` is explicit: the constant is `∑' i, ‖a i * m i‖`, and the
  uniformity in `|z| ≤ M`, `λ ∈ K` of the paper is the statement that this constant does
  not depend on `n`.  Reading the same theorem with `r` replaced by `ν` and `a` by the
  numerator coefficients gives `eq:appNF-B-expand`.
* `face_expansion_scaled_of_le` — `eq:appNF-delta`: passing from `δ_D` to the smaller
  `min{1, δ_D, δ_N}` only weakens the estimate; `delta_pos` is its positivity.
* `exists_weight_gap` — `eq:appNF-delta-D`, `eq:appNF-delta-N`: the first positive gap
  exists, is at most `1`, and is positive, under the local finiteness of the weighted
  set.  `face_finite` is the finiteness of the exposed face `eq:appNF-face-D`, and
  `exists_face_expansion` combines the two: local finiteness and the balance alone
  produce a positive `δ` and the estimate at every `n ≥ 1`.
* `monoWeight`, `monoValue`, `scaledMonoValue`, `scaledMonoValue_eq`,
  `mono_face_expansion` — the same estimate in the concrete indexing of the paper,
  `(j, κ) ∈ ℕ × (Fin d → ℕ)`, with `wt (j, κ) = j + ⟨μ, κ⟩` and
  `m (j, κ) = z^j λ^κ`.  `monoWeight_monic` and `monoValue_monic` record that the monic
  term `x^r` of `eq:appNF-W` is the index `(r, 0)`, whose weight is exactly `r`: it lies
  on the face, which is why `P_λ` of `eq:appNF-P` is monic.
* `norm_div_sub_div_le`, `ratio_expansion` — the division step of
  `lem:appNF-localization`, `eq:appNF-F-expand`, with explicit constants: from
  `‖A - P‖ ≤ ε`, `‖B - H‖ ≤ ε`, `c ≤ ‖P‖` and `ε ≤ c/2` follows
  `‖B/A - H/P‖ ≤ 2(c + ‖H‖)c^{-2} ε`.

**Scope.** Only the estimate is here.  The analytic input is assumed, not derived: that
`Q` factors as `U · W` with `W` a Weierstrass polynomial `eq:appNF-Weierstrass`, that
the resulting series converge absolutely on a polydisc, and that a weight vector `μ`
satisfying `eq:appNF-balance` exists at all.  The local finiteness behind
`eq:appNF-delta-D` enters as the hypothesis that only finitely many indices with a
nonzero coefficient have weight below `r + 1`; in the paper it holds because every
`μ_ℓ` is positive, so a bounded weight bounds `j` and each `κ_ℓ`, and that deduction is
`FaceExpansionPi.monoWeight_support_finite`, which also discharges the absolute
convergence for a `d`-parameter family.  Nothing downstream of
`lem:appNF-face-expansion` is here: the profile integrals `eq:appNF-Jk`, the contour
argument of `lem:appNF-localization`, and the classification itself are all outside this
file.

Sorry-free.
-/

namespace NewtonBoundary

/-! ### The abstract weighted family -/

section WeightedFamily

variable {ι : Type*}

/-- The index-`i` term of the rescaled family.  At `x = z/n` and `u = λ n^{-μ}` the
monomial of weight `wt i` carries the factor `n^{r - wt i}` once the whole series is
multiplied by `n^r`, `eq:appNF-W-expand`. -/
noncomputable def faceTerm (a m : ι → ℂ) (wt : ι → ℝ) (r n : ℝ) (i : ι) : ℂ :=
  ((n ^ (r - wt i) : ℝ) : ℂ) * (a i * m i)

variable {a m : ι → ℂ} {wt : ι → ℝ} {r δ n : ℝ} {F : Finset ι}

/-- On the exposed face `eq:appNF-face-D` the scaling factor is `1`, so the term is
unchanged: these are the terms that assemble `P_λ` of `eq:appNF-P`. -/
theorem faceTerm_of_weight_eq (a m : ι → ℂ) (wt : ι → ℝ) (r n : ℝ) {i : ι}
    (hi : wt i = r) : faceTerm a m wt r n i = a i * m i := by
  simp [faceTerm, hi]

/-- Off the face the scaling factor is at most `n^{-δ}`, by the gap
`eq:appNF-delta-D`. -/
theorem norm_faceTerm_sub_le (hn : 1 ≤ n) (hF : ∀ i ∈ F, wt i = r)
    (hgap : ∀ i, a i ≠ 0 → i ∉ F → r + δ ≤ wt i) (i : ι) :
    ‖faceTerm a m wt r n i - Set.indicator (↑F : Set ι) (fun i => a i * m i) i‖
      ≤ n ^ (-δ) * ‖a i * m i‖ := by
  have hn0 : (0 : ℝ) ≤ n := le_trans zero_le_one hn
  by_cases hiF : i ∈ F
  · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hiF),
      faceTerm_of_weight_eq a m wt r n (hF i hiF), sub_self, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg hn0 _) (norm_nonneg _)
  · rw [Set.indicator_of_notMem (fun h => hiF (Finset.mem_coe.mp h)), sub_zero]
    by_cases ha : a i = 0
    · simp [faceTerm, ha]
    · rw [faceTerm, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hn0 _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith [hgap i ha hiF]))
        (norm_nonneg _)

/-- Every term of the rescaled family is dominated by the corresponding term of the
original family, which is what makes the rescaled series summable uniformly in `n`. -/
theorem norm_faceTerm_le (hn : 1 ≤ n) (hδ : 0 ≤ δ) (hF : ∀ i ∈ F, wt i = r)
    (hgap : ∀ i, a i ≠ 0 → i ∉ F → r + δ ≤ wt i) (i : ι) :
    ‖faceTerm a m wt r n i‖ ≤ ‖a i * m i‖ := by
  have hn0 : (0 : ℝ) ≤ n := le_trans zero_le_one hn
  rw [faceTerm, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hn0 _)]
  by_cases hiF : i ∈ F
  · rw [hF i hiF, sub_self, Real.rpow_zero, one_mul]
  · by_cases ha : a i = 0
    · simp [ha]
    · have h : n ^ (r - wt i) ≤ n ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn (by linarith [hgap i ha hiF])
      rw [Real.rpow_zero] at h
      simpa using mul_le_mul_of_nonneg_right h (norm_nonneg (a i * m i))

/-- `eq:appNF-W-expand` and `eq:appNF-B-expand`, in the weighted-family form: the
rescaled series is the face sum up to `n^{-δ}` times the total mass.

`hF` places `F` on the face `eq:appNF-face-D`, `hgap` is the gap `eq:appNF-delta-D`, and
`hsum` is absolute convergence on the polydisc.  When `δ > 0` the two together already
force `F` to contain every face index with a nonzero coefficient, since an omitted one
would give `r + δ ≤ r`. -/
theorem face_expansion (hsum : Summable fun i => ‖a i * m i‖) (hδ : 0 ≤ δ) (hn : 1 ≤ n)
    (hF : ∀ i ∈ F, wt i = r) (hgap : ∀ i, a i ≠ 0 → i ∉ F → r + δ ≤ wt i) :
    ‖(∑' i, faceTerm a m wt r n i) - ∑ i ∈ F, a i * m i‖
      ≤ n ^ (-δ) * ∑' i, ‖a i * m i‖ := by
  have hsummable : Summable (faceTerm a m wt r n) :=
    hsum.of_norm_bounded (norm_faceTerm_le hn hδ hF hgap)
  have hzero : ∀ b ∉ F, Set.indicator (↑F : Set ι) (fun i => a i * m i) b = 0 :=
    fun b hb => Set.indicator_of_notMem (fun h => hb (Finset.mem_coe.mp h)) _
  have hind : Summable (Set.indicator (↑F : Set ι) fun i => a i * m i) :=
    summable_of_ne_finset_zero (s := F) hzero
  have hindsum : ∑' i, Set.indicator (↑F : Set ι) (fun i => a i * m i) i
      = ∑ i ∈ F, a i * m i := by
    rw [tsum_eq_sum (s := F) hzero]
    exact Finset.sum_congr rfl fun b hb =>
      Set.indicator_of_mem (Finset.mem_coe.mpr hb) _
  rw [← hindsum, ← hsummable.tsum_sub hind]
  exact tsum_of_norm_bounded (hsum.hasSum.mul_left _)
    (norm_faceTerm_sub_le hn hF hgap)

/-- `eq:appNF-W-expand` as the paper writes it: `n^r` times the series evaluated at the
scaled point, where the index-`i` monomial has picked up `n^{-wt i}`. -/
theorem face_expansion_scaled (hsum : Summable fun i => ‖a i * m i‖) (hδ : 0 ≤ δ)
    (hn : 1 ≤ n) (hF : ∀ i ∈ F, wt i = r)
    (hgap : ∀ i, a i ≠ 0 → i ∉ F → r + δ ≤ wt i) :
    ‖((n ^ r : ℝ) : ℂ) * (∑' i, a i * m i * ((n ^ (-wt i) : ℝ) : ℂ))
        - ∑ i ∈ F, a i * m i‖
      ≤ n ^ (-δ) * ∑' i, ‖a i * m i‖ := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn
  have key : ((n ^ r : ℝ) : ℂ) * (∑' i, a i * m i * ((n ^ (-wt i) : ℝ) : ℂ))
      = ∑' i, faceTerm a m wt r n i := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    have h : (n : ℝ) ^ r * n ^ (-wt i) = n ^ (r - wt i) := by
      rw [← Real.rpow_add hn0, sub_eq_add_neg]
    calc ((n ^ r : ℝ) : ℂ) * (a i * m i * ((n ^ (-wt i) : ℝ) : ℂ))
        = ((n ^ r * n ^ (-wt i) : ℝ) : ℂ) * (a i * m i) := by push_cast; ring
      _ = faceTerm a m wt r n i := by rw [h, faceTerm]
  rw [key]
  exact face_expansion hsum hδ hn hF hgap

/-- `eq:appNF-delta`: a gap may always be replaced by a smaller nonnegative one, so the
estimate stated with `δ_D` holds with `δ = min{1, δ_D, δ_N}`. -/
theorem face_expansion_scaled_of_le {δ' : ℝ} (hsum : Summable fun i => ‖a i * m i‖)
    (hδ' : 0 ≤ δ') (hle : δ' ≤ δ) (hn : 1 ≤ n) (hF : ∀ i ∈ F, wt i = r)
    (hgap : ∀ i, a i ≠ 0 → i ∉ F → r + δ ≤ wt i) :
    ‖((n ^ r : ℝ) : ℂ) * (∑' i, a i * m i * ((n ^ (-wt i) : ℝ) : ℂ))
        - ∑ i ∈ F, a i * m i‖
      ≤ n ^ (-δ') * ∑' i, ‖a i * m i‖ :=
  face_expansion_scaled hsum hδ' hn hF fun i ha hi =>
    le_trans (by linarith) (hgap i ha hi)

/-- `eq:appNF-delta`: `δ = min{1, δ_D, δ_N}` is positive. -/
theorem delta_pos {δD δN : ℝ} (hD : 0 < δD) (hN : 0 < δN) : 0 < min 1 (min δD δN) :=
  lt_min one_pos (lt_min hD hN)

/-! ### The gap is well defined and positive -/

/-- The exposed face `eq:appNF-face-D` is finite whenever the weighted set is locally
finite. -/
theorem face_finite (hlf : {i | a i ≠ 0 ∧ wt i < r + 1}.Finite) :
    {i | a i ≠ 0 ∧ wt i = r}.Finite :=
  hlf.subset fun _ hi => ⟨hi.1, by rw [hi.2]; linarith⟩

/-- `eq:appNF-delta-D` and `eq:appNF-delta-N`: the first positive gap exists and is
positive.

The hypothesis `hlf` is the Lean form of the paper's local finiteness of the weighted
sets — only finitely many indices with a nonzero coefficient have weight below `r + 1`.
The conclusion is uniform in whether the set of positive gaps is empty: when it is, the
value `1` works, which is the paper's "otherwise the corresponding gap is `+∞`" capped
at the `1` of `eq:appNF-delta`. -/
theorem exists_weight_gap (hlf : {i | a i ≠ 0 ∧ wt i < r + 1}.Finite)
    (hbal : ∀ i, a i ≠ 0 → r ≤ wt i) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, a i ≠ 0 → wt i ≠ r → r + δ ≤ wt i := by
  have hSfin : {i | (a i ≠ 0 ∧ wt i < r + 1) ∧ wt i ≠ r}.Finite :=
    hlf.subset fun _ hi => hi.1
  have hmem : ∀ i, i ∈ hSfin.toFinset ↔ (a i ≠ 0 ∧ wt i < r + 1) ∧ wt i ≠ r := fun i =>
    hSfin.mem_toFinset
  rcases hSfin.toFinset.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, le_rfl, fun i ha hne => ?_⟩
    rcases le_or_gt (r + 1) (wt i) with h | h
    · exact h
    · have : i ∈ hSfin.toFinset := (hmem i).mpr ⟨⟨ha, h⟩, hne⟩
      rw [hemp] at this
      simp at this
  · obtain ⟨i₀, hi₀, hmin⟩ := hSfin.toFinset.exists_min_image (fun i => wt i - r) hne
    obtain ⟨⟨ha₀, _⟩, hne₀⟩ := (hmem i₀).mp hi₀
    have hpos : 0 < wt i₀ - r := lt_of_le_of_ne (by linarith [hbal i₀ ha₀]) (by
      intro h; exact hne₀ (by linarith))
    refine ⟨min 1 (wt i₀ - r), lt_min one_pos hpos, min_le_left _ _, fun i ha hne => ?_⟩
    rcases le_or_gt (r + 1) (wt i) with hge | hlt
    · have : min 1 (wt i₀ - r) ≤ 1 := min_le_left _ _
      linarith
    · have h := hmin i ((hmem i).mpr ⟨⟨ha, hlt⟩, hne⟩)
      have : min 1 (wt i₀ - r) ≤ wt i - r := le_trans (min_le_right _ _) h
      linarith

/-- `lem:appNF-face-expansion` with the gap produced rather than assumed: the balance
`eq:appNF-balance` and the local finiteness behind `eq:appNF-delta-D` yield a positive
`δ ≤ 1` for which the expansion holds at every `n ≥ 1`, with the face
`eq:appNF-face-D` as the finite index set. -/
theorem exists_face_expansion (hsum : Summable fun i => ‖a i * m i‖)
    (hlf : {i | a i ≠ 0 ∧ wt i < r + 1}.Finite) (hbal : ∀ i, a i ≠ 0 → r ≤ wt i) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ n : ℝ, 1 ≤ n →
      ‖((n ^ r : ℝ) : ℂ) * (∑' i, a i * m i * ((n ^ (-wt i) : ℝ) : ℂ))
          - ∑ i ∈ (face_finite hlf).toFinset, a i * m i‖
        ≤ n ^ (-δ) * ∑' i, ‖a i * m i‖ := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_weight_gap hlf hbal
  refine ⟨δ, hδ0, hδ1, fun n hn => face_expansion_scaled hsum hδ0.le hn ?_ ?_⟩
  · exact fun i hi => (Set.Finite.mem_toFinset _ |>.mp hi).2
  · exact fun i ha hi => hδ i ha fun hw => hi (Set.Finite.mem_toFinset _ |>.mpr ⟨ha, hw⟩)

end WeightedFamily

/-! ### The concrete monomial indexing -/

section Monomial

variable {d : ℕ}

/-- The weight `j + ⟨μ, κ⟩` of `eq:appNF-balance`, for the monomial `x^j u^κ` indexed by
`(j, κ)`.  A multi-index is a function `Fin d → ℕ`, which on the finite type `Fin d` is
the `ℕ^d` of the paper. -/
noncomputable def monoWeight (μ : Fin d → ℝ) (i : ℕ × (Fin d → ℕ)) : ℝ :=
  (i.1 : ℝ) + ∑ ℓ, μ ℓ * (i.2 ℓ : ℝ)

/-- The monomial value `z^j λ^κ` appearing in `eq:appNF-P` and `eq:appNF-H`. -/
noncomputable def monoValue (z : ℂ) (lam : Fin d → ℂ) (i : ℕ × (Fin d → ℕ)) : ℂ :=
  z ^ i.1 * ∏ ℓ, lam ℓ ^ i.2 ℓ

/-- The monomial evaluated at the scaled point `x = z/n`, `u = λ n^{-μ}` of
`lem:appNF-face-expansion`. -/
noncomputable def scaledMonoValue (μ : Fin d → ℝ) (z : ℂ) (lam : Fin d → ℂ) (n : ℝ)
    (i : ℕ × (Fin d → ℕ)) : ℂ :=
  (z / (n : ℂ)) ^ i.1 * ∏ ℓ, (lam ℓ * ((n ^ (-μ ℓ) : ℝ) : ℂ)) ^ i.2 ℓ

private theorem prod_rpow_neg_mul {n : ℝ} (hn : 0 < n) (μ : Fin d → ℝ) (κ : Fin d → ℕ) :
    ∏ ℓ, (n ^ (-μ ℓ)) ^ κ ℓ = n ^ (-∑ ℓ, μ ℓ * (κ ℓ : ℝ)) := by
  have hneg : (-∑ ℓ, μ ℓ * (κ ℓ : ℝ)) = ∑ ℓ, -(μ ℓ * (κ ℓ : ℝ)) := by simp
  rw [hneg, Real.rpow_sum_of_pos hn]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  rw [← Real.rpow_natCast (n ^ (-μ ℓ)) (κ ℓ), ← Real.rpow_mul hn.le]
  congr 1
  ring

/-- The scaling of `lem:appNF-face-expansion` acts on a monomial by the single factor
`n^{-(j + ⟨μ,κ⟩)}`: this is the displayed computation in the proof of
`lem:appNF-face-expansion`. -/
theorem scaledMonoValue_eq (μ : Fin d → ℝ) (z : ℂ) (lam : Fin d → ℂ) {n : ℝ}
    (hn : 0 < n) (i : ℕ × (Fin d → ℕ)) :
    scaledMonoValue μ z lam n i
      = monoValue z lam i * ((n ^ (-monoWeight μ i) : ℝ) : ℂ) := by
  obtain ⟨j, κ⟩ := i
  have hprod : ∏ ℓ, (lam ℓ * ((n ^ (-μ ℓ) : ℝ) : ℂ)) ^ κ ℓ
      = (∏ ℓ, lam ℓ ^ κ ℓ) * ((n ^ (-∑ ℓ, μ ℓ * (κ ℓ : ℝ)) : ℝ) : ℂ) := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, ← prod_rpow_neg_mul hn μ κ, Complex.ofReal_prod]
    congr 1
    exact Finset.prod_congr rfl fun ℓ _ => (Complex.ofReal_pow _ _).symm
  have hz : (z / (n : ℂ)) ^ j = z ^ j * ((n ^ (-(j : ℝ)) : ℝ) : ℂ) := by
    rw [Real.rpow_neg hn.le, Real.rpow_natCast, div_pow, div_eq_mul_inv]
    push_cast
    ring
  have hadd : (n ^ (-(j : ℝ)) : ℝ) * (n ^ (-∑ ℓ, μ ℓ * (κ ℓ : ℝ)) : ℝ)
      = n ^ (-((j : ℝ) + ∑ ℓ, μ ℓ * (κ ℓ : ℝ))) := by
    rw [← Real.rpow_add hn]
    congr 1
    ring
  simp only [scaledMonoValue, monoValue, monoWeight]
  rw [hprod, hz, ← hadd]
  push_cast
  ring

/-- The monic term `x^r` of `eq:appNF-W` is the index `(r, 0)`, and its weight is
exactly `r`: it lies on the face `eq:appNF-face-D`. -/
@[simp] theorem monoWeight_monic (μ : Fin d → ℝ) (r : ℕ) :
    monoWeight μ (r, (0 : Fin d → ℕ)) = (r : ℝ) := by
  simp [monoWeight]

/-- The monic term contributes `z^r` to `eq:appNF-P`, which is why `P_λ` is monic. -/
@[simp] theorem monoValue_monic (z : ℂ) (lam : Fin d → ℂ) (r : ℕ) :
    monoValue z lam (r, (0 : Fin d → ℕ)) = z ^ r := by
  simp [monoValue]

/-- `eq:appNF-W-expand` in the concrete indexing of `eq:appNF-W`: with
`wt (j, κ) = j + ⟨μ, κ⟩` and the monomials evaluated at `x = z/n`, `u = λ n^{-μ}`, the
rescaled series is the face polynomial `eq:appNF-P` up to `n^{-δ_D}` times the total
mass.  Reading it with `r` replaced by `ν` of `eq:appNF-nu` and `a` by the numerator
coefficients of `eq:appNF-B` gives `eq:appNF-B-expand`. -/
theorem mono_face_expansion {μ : Fin d → ℝ} {a : ℕ × (Fin d → ℕ) → ℂ} {z : ℂ}
    {lam : Fin d → ℂ} {r δ n : ℝ} {F : Finset (ℕ × (Fin d → ℕ))}
    (hsum : Summable fun i => ‖a i * monoValue z lam i‖) (hδ : 0 ≤ δ) (hn : 1 ≤ n)
    (hF : ∀ i ∈ F, monoWeight μ i = r)
    (hgap : ∀ i, a i ≠ 0 → i ∉ F → r + δ ≤ monoWeight μ i) :
    ‖((n ^ r : ℝ) : ℂ) * (∑' i, a i * scaledMonoValue μ z lam n i)
        - ∑ i ∈ F, a i * monoValue z lam i‖
      ≤ n ^ (-δ) * ∑' i, ‖a i * monoValue z lam i‖ := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn
  simp_rw [scaledMonoValue_eq μ z lam hn0, ← mul_assoc]
  exact face_expansion_scaled hsum hδ hn hF hgap

end Monomial

/-! ### The quantitative division step -/

section Division

/-- The division of `lem:appNF-localization` with explicit constants.  If `A` and `B`
approximate `P` and `H` to within `ε`, and `‖P‖` is bounded below by `c` with
`ε ≤ c/2`, then the ratio `B/A` approximates `H/P` to within
`2(c + ‖H‖)c^{-2} ε`. -/
theorem norm_div_sub_div_le {A B P H : ℂ} {c ε : ℝ} (hA : ‖A - P‖ ≤ ε)
    (hB : ‖B - H‖ ≤ ε) (hc : 0 < c) (hP : c ≤ ‖P‖) (hεc : ε ≤ c / 2) :
    ‖B / A - H / P‖ ≤ 2 * (c + ‖H‖) / c ^ 2 * ε := by
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) hA
  have hP0 : (0 : ℝ) < ‖P‖ := lt_of_lt_of_le hc hP
  have hPne : P ≠ 0 := norm_pos_iff.mp hP0
  have hlow : ‖P‖ - ε ≤ ‖A‖ := by
    have h : ‖P‖ - ‖A‖ ≤ ‖A - P‖ := by
      rw [← norm_neg (A - P), neg_sub]
      exact norm_sub_norm_le P A
    linarith
  have hA2 : c / 2 ≤ ‖A‖ := by linarith
  have hA0 : (0 : ℝ) < ‖A‖ := lt_of_lt_of_le (by linarith) hA2
  have hAne : A ≠ 0 := norm_pos_iff.mp hA0
  have key : B / A - H / P = (B * P - H * A) / (A * P) := by field_simp
  have hnum : ‖B * P - H * A‖ ≤ ε * (‖P‖ + ‖H‖) := by
    have hsplit : B * P - H * A = (B - H) * P - H * (A - P) := by ring
    rw [hsplit]
    calc ‖(B - H) * P - H * (A - P)‖ ≤ ‖(B - H) * P‖ + ‖H * (A - P)‖ := norm_sub_le _ _
      _ = ‖B - H‖ * ‖P‖ + ‖H‖ * ‖A - P‖ := by rw [norm_mul, norm_mul]
      _ ≤ ε * ‖P‖ + ‖H‖ * ε :=
          add_le_add (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
      _ = ε * (‖P‖ + ‖H‖) := by ring
  rw [key, norm_div, norm_mul, div_le_iff₀ (by positivity)]
  have hrw : 2 * (c + ‖H‖) / c ^ 2 * ε * (‖A‖ * ‖P‖)
      = 2 * (c + ‖H‖) * ε * (‖A‖ * ‖P‖) / c ^ 2 := by ring
  rw [hrw, le_div_iff₀ (by positivity : (0 : ℝ) < c ^ 2)]
  have e1 : ‖B * P - H * A‖ * c ^ 2 ≤ ε * (‖P‖ + ‖H‖) * c ^ 2 :=
    mul_le_mul_of_nonneg_right hnum (by positivity)
  have e2 : ε * (‖P‖ + ‖H‖) * c ^ 2 ≤ (c + ‖H‖) * ε * c * ‖P‖ := by
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hε0 hc.le) (norm_nonneg H))
      (sub_nonneg.mpr hP)]
  have e3 : (c + ‖H‖) * ε * c * ‖P‖ ≤ 2 * (c + ‖H‖) * ε * (‖A‖ * ‖P‖) := by
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith [norm_nonneg H] : (0 : ℝ) ≤ c + ‖H‖) hε0)
      (norm_nonneg P)) (sub_nonneg.mpr hA2)]
  linarith

/-- `eq:appNF-F-expand`: the two expansions of `lem:appNF-face-expansion` divide.  With
both numerator and denominator known to rate `C n^{-δ}` and the face polynomial bounded
below by `c` on the contour, the ratio is known to rate `2(c + ‖H‖)c^{-2} C n^{-δ}`, at
every `n` for which the error has already fallen below `c/2`. -/
theorem ratio_expansion {A B P H : ℂ} {c C δ n : ℝ} (hA : ‖A - P‖ ≤ C * n ^ (-δ))
    (hB : ‖B - H‖ ≤ C * n ^ (-δ)) (hc : 0 < c) (hP : c ≤ ‖P‖)
    (hsmall : C * n ^ (-δ) ≤ c / 2) :
    ‖B / A - H / P‖ ≤ 2 * (c + ‖H‖) / c ^ 2 * C * n ^ (-δ) := by
  calc ‖B / A - H / P‖ ≤ 2 * (c + ‖H‖) / c ^ 2 * (C * n ^ (-δ)) :=
        norm_div_sub_div_le hA hB hc hP hsmall
    _ = 2 * (c + ‖H‖) / c ^ 2 * C * n ^ (-δ) := by ring

end Division

end NewtonBoundary
