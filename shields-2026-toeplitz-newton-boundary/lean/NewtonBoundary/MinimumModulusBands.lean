/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MinimumModulus

/-!
# The three bands of the minimum modulus, for zeros on a ray

Formalizes the remaining input of Hadamard's constancy step in `thm:ML-spectrum`.

`MinimumModulus` bounds `∏(1-λ/w_j)` below on the closed left half-plane with no exceptional set.
The other half of the plane holds the zeros, and there a lower bound needs an exceptional set —
but for zeros on a **ray** it needs no Cartan lemma either, only a split of the factors by size:

* `w_j ≤ R/2`: the factor has modulus `≥ 1` — `one_le_norm_one_sub_div_of_le_half`;
* `w_j ≥ 2R`: the factor is `≥ 1 - R/w_j`, whose logarithm is `≥ -2R/w_j` —
  `norm_one_sub_div_ge_of_two_mul_le` and `log_one_sub_ge`;
* `R/2 < w_j < 2R`: the factor is `≥ \mathrm{dist}(λ, w_j)/w_j ≥ η/(2R)` —
  `norm_one_sub_div_ge_of_dist`, and the band holds at most `N(2R)` indices.

`logFactorMinorant` assembles the three into a single summable minorant of
`\log‖1-λ/w_j‖`, and `log_norm_canonicalProduct_ge` is the resulting lower bound for the whole
product, off the `η`-discs about the zeros.  It is stated with the band count and the far tail as
explicit parameters, so that the growth `w_j ≳ j^m` enters only where it is used.

Sorry-free.
-/

open Complex Metric Filter Topology

namespace NewtonBoundary

/-! ### The factor bounds, band by band -/

/-- `‖1 - λ/w‖ = ‖λ - w‖/w`, the form all three bands are read from. -/
theorem norm_one_sub_div_eq {w : ℝ} (hw : 0 < w) (lam : ℂ) :
    ‖1 - lam / ((w : ℝ) : ℂ)‖ = ‖lam - ((w : ℝ) : ℂ)‖ / w := by
  have hwc : ((w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hrw : 1 - lam / ((w : ℝ) : ℂ) = -((lam - ((w : ℝ) : ℂ)) / ((w : ℝ) : ℂ)) := by
    field_simp
    ring
  rw [hrw, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]

/-- **Band A.**  A zero at most half the radius gives a factor of modulus at least `1`. -/
theorem one_le_norm_one_sub_div_of_le_half {w R : ℝ} (hw : 0 < w) (hwR : w ≤ R / 2) {lam : ℂ}
    (hlam : ‖lam‖ = R) : 1 ≤ ‖1 - lam / ((w : ℝ) : ℂ)‖ := by
  have hR : 0 < R := by linarith
  have hge : R - w ≤ ‖lam - ((w : ℝ) : ℂ)‖ := by
    have h := norm_sub_norm_le lam ((w : ℝ) : ℂ)
    rw [hlam, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw] at h
    exact h
  rw [norm_one_sub_div_eq hw, le_div_iff₀ hw]
  linarith

/-- **Band B.**  A zero at least twice the radius gives a factor at least `1 - R/w`. -/
theorem norm_one_sub_div_ge_of_two_mul_le {w R : ℝ} (hw : 0 < w)
    (_hwR : 2 * R ≤ w) {lam : ℂ} (hlam : ‖lam‖ = R) :
    1 - R / w ≤ ‖1 - lam / ((w : ℝ) : ℂ)‖ := by
  have hge : R - w ≤ ‖lam - ((w : ℝ) : ℂ)‖ ∧ w - R ≤ ‖lam - ((w : ℝ) : ℂ)‖ := by
    constructor
    · have h := norm_sub_norm_le lam ((w : ℝ) : ℂ)
      rw [hlam, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw] at h
      exact h
    · have h := norm_sub_norm_le ((w : ℝ) : ℂ) lam
      rw [hlam, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, ← norm_neg] at h
      simpa [neg_sub] using h
  rw [norm_one_sub_div_eq hw, le_div_iff₀ hw]
  have h2 := hge.2
  have : (1 - R / w) * w = w - R := by field_simp
  rw [this]
  exact h2

/-- **Band C.**  Away from the zero by `η`, the factor is at least `η/w`. -/
theorem norm_one_sub_div_ge_of_dist {w eta : ℝ} (hw : 0 < w) {lam : ℂ}
    (hd : eta ≤ ‖lam - ((w : ℝ) : ℂ)‖) : eta / w ≤ ‖1 - lam / ((w : ℝ) : ℂ)‖ := by
  rw [norm_one_sub_div_eq hw]
  gcongr

/-! ### The logarithmic minorant -/

/-- `\log(1 - x) ≥ -2x` for `0 ≤ x ≤ 1/2`: the linear minorant of the logarithm on the range
band B produces. -/
theorem log_one_sub_ge {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    -(2 * x) ≤ Real.log (1 - x) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  have h1 : (0 : ℝ) < 1 - x := by linarith
  have hp : (0 : ℝ) < 1 + 2 * x := by linarith
  have hexp : Real.exp (-(2 * x)) ≤ 1 - x := by
    have hle : Real.exp (-(2 * x)) ≤ (1 + 2 * x)⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hp]
      linarith [Real.add_one_le_exp (2 * x)]
    refine hle.trans ?_
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith
  calc -(2 * x) = Real.log (Real.exp (-(2 * x))) := (Real.log_exp _).symm
    _ ≤ Real.log (1 - x) := Real.log_le_log (Real.exp_pos _) hexp

/-! ### The minorant, assembled -/

variable {w : ℕ → ℝ}

/-- The piecewise minorant of `\log‖1-λ/w_j‖`: zero in band A, `-2R/w_j` in band B, and the
constant `\log(η/2R)` in the middle band. -/
noncomputable def logFactorMinorant (w : ℕ → ℝ) (R eta : ℝ) (j : ℕ) : ℝ :=
  if w j ≤ R / 2 then 0 else if 2 * R ≤ w j then -(2 * R / w j) else Real.log (eta / (2 * R))

/-- **The minorant is one.**  Each band's bound, read through the logarithm. -/
theorem logFactorMinorant_le (hpos : ∀ j, 0 < w j) {R eta : ℝ} (hR : 0 < R) (heta : 0 < eta)
    {lam : ℂ} (hlam : ‖lam‖ = R) (hdist : ∀ j, eta ≤ ‖lam - ((w j : ℝ) : ℂ)‖) (j : ℕ) :
    logFactorMinorant w R eta j ≤ Real.log ‖1 - lam / ((w j : ℝ) : ℂ)‖ := by
  rw [logFactorMinorant]
  split_ifs with hA hB
  · exact Real.log_nonneg (one_le_norm_one_sub_div_of_le_half (hpos j) hA hlam)
  · have hwj := hpos j
    have hband := norm_one_sub_div_ge_of_two_mul_le (hpos j) hB hlam
    have hx : R / w j ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (hpos j) (by norm_num)]; linarith
    have hx0 : 0 ≤ R / w j := by positivity
    have hlog := log_one_sub_ge hx0 hx
    have hpos' : (0 : ℝ) < 1 - R / w j := by linarith
    calc -(2 * R / w j) = -(2 * (R / w j)) := by ring
      _ ≤ Real.log (1 - R / w j) := hlog
      _ ≤ Real.log ‖1 - lam / ((w j : ℝ) : ℂ)‖ := Real.log_le_log hpos' hband
  · have hlt : w j < 2 * R := lt_of_not_ge hB
    have hband : eta / (2 * R) ≤ ‖1 - lam / ((w j : ℝ) : ℂ)‖ := by
      refine le_trans ?_ (norm_one_sub_div_ge_of_dist (hpos j) (hdist j))
      exact div_le_div_of_nonneg_left heta.le (hpos j) hlt.le
    exact Real.log_le_log (div_pos heta (by linarith)) hband

/-- The far band alone, as a separately summable piece. -/
noncomputable def farPart (w : ℕ → ℝ) (R : ℝ) (j : ℕ) : ℝ :=
  if 2 * R ≤ w j then -(2 * R / w j) else 0

/-- The reciprocals of the far band.  The far part of the minorant is `-2R` times this, and it is
the **tail** `∑_{w_j ≥ 2R}w_j^{-1}` rather than the whole reciprocal sum — which is what makes the
resulting exponent less than one, since the whole sum contributes `O(R)`. -/
noncomputable def farRecip (w : ℕ → ℝ) (R : ℝ) (j : ℕ) : ℝ :=
  if 2 * R ≤ w j then (w j)⁻¹ else 0

theorem farPart_eq (w : ℕ → ℝ) (R : ℝ) (j : ℕ) :
    farPart w R j = -(2 * R) * farRecip w R j := by
  rw [farPart, farRecip]
  split_ifs with h
  · rw [div_eq_mul_inv]; ring
  · ring

theorem summable_farRecip (hpos : ∀ j, 0 < w j) {R : ℝ}
    (hsum : Summable fun j => (w j)⁻¹) : Summable (farRecip w R) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hsum <;> rw [farRecip] <;>
    split_ifs with h
  · exact le_of_lt (inv_pos.mpr (hpos j))
  · exact le_refl 0
  · exact le_refl _
  · exact le_of_lt (inv_pos.mpr (hpos j))

/-- The middle band alone, as a finitely supported piece. -/
noncomputable def midPart (w : ℕ → ℝ) (R eta : ℝ) (j : ℕ) : ℝ :=
  if w j ≤ R / 2 then 0 else if 2 * R ≤ w j then 0 else Real.log (eta / (2 * R))

theorem logFactorMinorant_eq (w : ℕ → ℝ) {R eta : ℝ} (hR : 0 < R) (_hpos : ∀ j, 0 < w j)
    (j : ℕ) :
    logFactorMinorant w R eta j = farPart w R j + midPart w R eta j := by
  rw [logFactorMinorant, farPart, midPart]
  by_cases hA : w j ≤ R / 2
  · have hB : ¬ (2 * R ≤ w j) := by intro h; linarith
    simp [hA, hB]
  · by_cases hB : 2 * R ≤ w j <;> simp [hA, hB]

theorem summable_farPart (hpos : ∀ j, 0 < w j) {R : ℝ} (_hR : 0 < R)
    (hsum : Summable fun j => (w j)⁻¹) : Summable (farPart w R) :=
  ((summable_farRecip (w := w) (R := R) hpos hsum).mul_left (-(2 * R))).congr
    fun j => (farPart_eq w R j).symm

theorem tsum_farPart {R : ℝ} :
    ∑' j, farPart w R j = -(2 * R * ∑' j, farRecip w R j) := by
  rw [tsum_congr (farPart_eq w R), tsum_mul_left]
  ring

theorem summable_midPart {R eta : ℝ} (B : Finset ℕ)
    (hB : ∀ j, ¬ (w j ≤ R / 2) → ¬ (2 * R ≤ w j) → j ∈ B) :
    Summable (midPart w R eta) := by
  refine summable_of_hasFiniteSupport (Set.Finite.subset B.finite_toSet fun j hj => ?_)
  simp only [Function.mem_support, midPart] at hj
  by_cases hA : w j ≤ R / 2
  · exact absurd (by simp [hA]) hj
  · by_cases hBj : 2 * R ≤ w j
    · exact absurd (by simp [hA, hBj]) hj
    · exact hB j hA hBj

/-- **The minimum modulus off the `η`-discs, for zeros on a ray.**  With the zeros positive, of
summable reciprocals, and the middle band contained in a finite index set `B`, the product is
bounded below by an explicit quantity: the far band costs at most `2R∑_{w_j ≥ 2R}w_j^{-1}` and
the middle band at most `|B|\log(2R/η)`.  No Cartan lemma and no counting function of the general
theory enter — only that the zeros lie on a ray.

The far band is charged against its own **tail**, not against the whole reciprocal sum: the whole
sum contributes `O(R)`, which would leave the exponent at `1` and prove nothing. -/
theorem log_norm_canonicalProduct_ge (hpos : ∀ j, 0 < w j)
    (hsumc : Summable fun j => ‖((w j : ℝ) : ℂ)‖⁻¹) (hsum : Summable fun j => (w j)⁻¹)
    {R eta : ℝ} (hR : 0 < R) (heta : 0 < eta) (B : Finset ℕ)
    (hB : ∀ j, ¬ (w j ≤ R / 2) → ¬ (2 * R ≤ w j) → j ∈ B)
    (hlog : Real.log (eta / (2 * R)) ≤ 0)
    {lam : ℂ} (hlam : ‖lam‖ = R) (hdist : ∀ j, eta ≤ ‖lam - ((w j : ℝ) : ℂ)‖) :
    -(2 * R * ∑' j, farRecip w R j) + (B.card : ℝ) * Real.log (eta / (2 * R))
      ≤ Real.log ‖Shields.canonicalProduct (fun j => ((w j : ℝ) : ℂ)) lam‖ := by
  have hne : ∀ j, ((w j : ℝ) : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (hpos j).ne'
  have hzne : ∀ j, ((w j : ℝ) : ℂ) ≠ lam := by
    intro j hj
    have hd := hdist j
    rw [← hj, sub_self, norm_zero] at hd
    linarith
  have hmin : Summable (logFactorMinorant w R eta) := by
    have := (summable_farPart hpos hR hsum).add (summable_midPart (w := w) (eta := eta) B hB)
    exact this.congr fun j => (logFactorMinorant_eq w hR hpos j).symm
  have hmaj : Summable fun j => Real.log ‖1 - lam / ((w j : ℝ) : ℂ)‖ :=
    Shields.summable_log_norm_factor hsumc lam
  rw [Shields.norm_canonicalProduct_eq_exp_tsum hne hsumc hzne, Real.log_exp]
  refine le_trans ?_ (hmin.tsum_le_tsum
    (logFactorMinorant_le hpos hR heta hlam hdist) hmaj)
  -- evaluate the minorant's sum from below
  rw [tsum_congr (logFactorMinorant_eq w hR hpos),
    (summable_farPart hpos hR hsum).tsum_add (summable_midPart (w := w) (eta := eta) B hB)]
  have hfar : -(2 * R * ∑' j, farRecip w R j) = ∑' j, farPart w R j := tsum_farPart.symm
  have hmid : (B.card : ℝ) * Real.log (eta / (2 * R)) ≤ ∑' j, midPart w R eta j := by
    have hle : ∀ j, (if j ∈ B then Real.log (eta / (2 * R)) else 0) ≤ midPart w R eta j := by
      intro j
      by_cases hA : w j ≤ R / 2
      · rw [midPart, ite_eq_left hA]
        split_ifs with hjB
        · exact hlog
        · exact le_refl 0
      · by_cases hBj : 2 * R ≤ w j
        · rw [midPart, ite_eq_right hA, ite_eq_left hBj]
          split_ifs with hjB
          · exact hlog
          · exact le_refl 0
        · rw [midPart, ite_eq_right hA, ite_eq_right hBj, ite_eq_left (hB j hA hBj)]
    have hsumB : Summable fun j => (if j ∈ B then Real.log (eta / (2 * R)) else 0) :=
      summable_of_hasFiniteSupport (Set.Finite.subset B.finite_toSet fun j hj => by
        simp only [Function.mem_support] at hj
        by_contra hc
        exact hj (ite_eq_right hc))
    have heq : ∑' j, (if j ∈ B then Real.log (eta / (2 * R)) else 0)
        = (B.card : ℝ) * Real.log (eta / (2 * R)) := by
      rw [tsum_eq_sum (s := B) fun j hj => ite_eq_right hj,
        Finset.sum_congr rfl fun j hj => ite_eq_left hj, Finset.sum_const, nsmul_eq_mul]
    rw [← heq]
    exact hsumB.tsum_le_tsum hle (summable_midPart (w := w) (eta := eta) B hB)
  linarith

end NewtonBoundary
