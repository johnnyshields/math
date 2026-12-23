/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.PickImage
import Shields.Analysis.Complex.EntirePick

/-!
# `hrep` discharged: `thm:spectral-image`(2) ⟹ (3)

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §4.1 (`thm:spectral-image`),
clause (2) ⟹ (3): the leg whose classical input `PickImage.three_of_two` carries as the
hypothesis `hrep`.

`hrep` asserts the already-regularized partial-fraction form of the germ,

  `R(u) = γu + Σ_i c_i (1/(λ_i - u) - 1/λ_i)`,

and the whole of the Herglotz--Nevanlinna representation together with Donoghue's reflection
lemma used to sit behind it.  That is more than the leg needs, and lumping them together hid how
much of the step is bookkeeping.  This file separates them and then discharges what is left.

* `herglotzGerm` is the right-hand side as an object.  `im_herglotzGerm_nonneg` and
  `im_herglotzGerm_pos` show it **is** a Pick function, `residue_herglotzGerm` computes its
  residue at each pole as `-c_i`, and `herglotzGerm_zero` normalizes it at the origin.  So the
  form `hrep` asserts is a genuine characterization, not a one-way assumption: everything the
  leg reads off `R` is present in it and is proved here.
* `EntirePartAffine` isolates the analytic content: after the principal parts `c_i/(λ_i - u)`
  are subtracted, what is left is affine with real nonnegative slope.
* `hrep_of_entirePartAffine` closes the gap between the two: given `EntirePartAffine` and
  `R(0) = 0`, the regularization is forced, because evaluating at the origin pins the additive
  constant.  `three_of_two_of_entirePartAffine` is `three_of_two` restated on that hypothesis.
* `entirePartAffine_of_pick` **proves** `EntirePartAffine` from clause (2) as the paper states
  it, and `three_of_two_of_pick` is the resulting leg: `R` meromorphic on `ℂ` with simple poles
  at the real `λ_i` of residue `-c_i`, real on the axis, Pick on the upper half-plane.

The classical route to that last step is the canonical representation of a Pick function
(Donoghue, Ch. II, Thm. I) followed by the reflection lemma (Ch. II, Lem. 2) to make the
representing measure atomic.  Neither is used, and neither is in Mathlib: it carries the Poisson
and Herglotz--Riesz kernels on the **disk** only, with no half-plane representation and no
representing measure for a nonnegative harmonic function on a half-plane.

What replaces them is `Shields.eq_affine_of_neg_le_im_mul_im`, which needs only that
`Im E · Im z` be bounded **below**.  A real pole contributes a bounded defect, since
`|λ_i - z| ≥ |Im z|` forces `c_i (Im z)²/|λ_i - z|² ≤ c_i`; so the entire part is never shown to
be a Pick function, only to be one up to `Σ c_i`, and Donoghue's reflection lemma -- the step
that would supply exactly that -- is not needed at all.

`residue_im_eq_zero_and_re_nonpos` in `Shields.Analysis.Complex.PickFunction` supplies the
*sign* of each `c_i` from the Pick property alone.

Sorry-free.
-/

open Filter Topology

namespace EdreiRecon

section Herglotz

variable {ι : Type*} [Fintype ι] {gam : ℝ} {c lam : ι → ℝ}

/-- The regularized partial fraction of `hrep`, as an object rather than as the right-hand side
of a hypothesis. -/
noncomputable def herglotzGerm (gam : ℝ) (c lam : ι → ℝ) (u : ℂ) : ℂ :=
  (gam : ℂ) * u + ∑ i, (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ))

@[simp] theorem herglotzGerm_apply (gam : ℝ) (c lam : ι → ℝ) (u : ℂ) :
    herglotzGerm gam c lam u
      = (gam : ℂ) * u + ∑ i, (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ)) := rfl

/-- The germ vanishes at the origin: that is what the regularization `- 1/λ_i` is for. -/
@[simp] theorem herglotzGerm_zero (gam : ℝ) (c lam : ι → ℝ) :
    herglotzGerm gam c lam 0 = 0 := by
  simp [herglotzGerm]

/-- A real point is never a pole from the upper half-plane. -/
theorem sub_ne_zero_of_im_pos {x : ℝ} {u : ℂ} (hu : 0 < u.im) : (x : ℂ) - u ≠ 0 := by
  intro h
  have : u.im = 0 := by
    have := congrArg Complex.im h
    simpa using this.symm
  exact absurd this (ne_of_gt hu)

/-- The imaginary part of one regularized pole term: `c/(λ-u)` contributes
`c · Im u / |λ-u|²`, and the constant `-c/λ` is real. -/
theorem im_poleTerm {x cc : ℝ} {u : ℂ} (_hu : 0 < u.im) :
    ((cc : ℂ) * (1 / ((x : ℂ) - u) - 1 / (x : ℂ))).im
      = cc * (u.im / Complex.normSq ((x : ℂ) - u)) := by
  simp only [Complex.im_ofReal_mul, Complex.sub_im, one_div, Complex.inv_im,
    Complex.ofReal_im, zero_sub, neg_neg, neg_zero, zero_div, sub_zero]

/-- **The regularized partial fraction is a Pick function.**  Each pole term contributes
`c_i · Im u / |λ_i - u|² ≥ 0` and the linear term contributes `γ · Im u ≥ 0`. -/
theorem im_herglotzGerm_nonneg (hgam : 0 ≤ gam) (hc : ∀ i, 0 ≤ c i) {u : ℂ} (hu : 0 < u.im) :
    0 ≤ (herglotzGerm gam c lam u).im := by
  rw [herglotzGerm, Complex.add_im, Complex.im_ofReal_mul, Complex.im_sum]
  refine add_nonneg (mul_nonneg hgam hu.le) (Finset.sum_nonneg fun i _ => ?_)
  rw [im_poleTerm hu]
  have hpos : 0 < Complex.normSq ((lam i : ℂ) - u) :=
    Complex.normSq_pos.2 (sub_ne_zero_of_im_pos hu)
  exact mul_nonneg (hc i) (div_pos hu hpos).le

/-- Strictly positive as soon as one residue is, which is the Pick property of
`thm:spectral-image`(2). -/
theorem im_herglotzGerm_pos (hgam : 0 ≤ gam) (hc : ∀ i, 0 ≤ c i) {i₀ : ι} (hc₀ : 0 < c i₀)
    {u : ℂ} (hu : 0 < u.im) : 0 < (herglotzGerm gam c lam u).im := by
  rw [herglotzGerm, Complex.add_im, Complex.im_ofReal_mul, Complex.im_sum]
  refine add_pos_of_nonneg_of_pos (mul_nonneg hgam hu.le) ?_
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
  · rw [im_poleTerm hu]
    have hpos : 0 < Complex.normSq ((lam i : ℂ) - u) :=
      Complex.normSq_pos.2 (sub_ne_zero_of_im_pos hu)
    exact mul_nonneg (hc i) (div_pos hu hpos).le
  · rw [im_poleTerm hu]
    have hpos : 0 < Complex.normSq ((lam i₀ : ℂ) - u) :=
      Complex.normSq_pos.2 (sub_ne_zero_of_im_pos hu)
    exact mul_pos hc₀ (div_pos hu hpos)

/-- **The residue of the germ at each pole is `-c_i`.**  Multiplying by `u - λ_{i₀}` turns the
`i₀` term into the constant `-c_{i₀}` and kills every other term, so the parameters `hrep` names
are exactly the ones a residue computation reads back off it. -/
theorem residue_herglotzGerm (hinj : Function.Injective lam) (i₀ : ι) :
    Tendsto (fun u : ℂ => (u - ((lam i₀ : ℝ) : ℂ)) * herglotzGerm gam c lam u)
      (𝓝[≠] ((lam i₀ : ℝ) : ℂ)) (𝓝 (-(c i₀ : ℂ))) := by
  classical
  set L : ℂ := ((lam i₀ : ℝ) : ℂ) with hL
  have hneL : ∀ i ∈ Finset.univ.erase i₀, ((lam i : ℝ) : ℂ) - L ≠ 0 := by
    intro i hi
    have hi' : i ≠ i₀ := Finset.ne_of_mem_erase hi
    rw [sub_ne_zero, hL, Ne, Complex.ofReal_inj]
    exact fun hEq => hi' (hinj hEq)
  have hid : Tendsto (fun u : ℂ => u - L) (𝓝 L) (𝓝 0) := by
    simpa using
      (tendsto_id : Tendsto (fun u : ℂ => u) (𝓝 L) (𝓝 L)).sub (tendsto_const_nhds (x := L))
  -- the comparison function, with the `i₀` singularity already canceled
  set h : ℂ → ℂ := fun u => (u - L) * ((gam : ℂ) * u)
    + (c i₀ : ℂ) * (-1 - (u - L) / ((lam i₀ : ℝ) : ℂ))
    + ∑ i ∈ Finset.univ.erase i₀,
        (c i : ℂ) * ((u - L) / (((lam i : ℝ) : ℂ) - u) - (u - L) / ((lam i : ℝ) : ℂ)) with hh
  have h1 : Tendsto (fun u : ℂ => (u - L) * ((gam : ℂ) * u)) (𝓝 L) (𝓝 0) := by
    have := hid.mul ((tendsto_const_nhds (x := ((gam : ℝ) : ℂ))).mul
      (tendsto_id : Tendsto (fun u : ℂ => u) (𝓝 L) (𝓝 L)))
    simpa using this
  have h2 : Tendsto (fun u : ℂ => (c i₀ : ℂ) * (-1 - (u - L) / ((lam i₀ : ℝ) : ℂ))) (𝓝 L)
      (𝓝 (-(c i₀ : ℂ))) := by
    have := (tendsto_const_nhds (x := ((c i₀ : ℝ) : ℂ))).mul
      ((tendsto_const_nhds (x := (-1 : ℂ))).sub (hid.div_const ((lam i₀ : ℝ) : ℂ)))
    simpa using this
  have h3 : Tendsto (fun u : ℂ => ∑ i ∈ Finset.univ.erase i₀,
      (c i : ℂ) * ((u - L) / (((lam i : ℝ) : ℂ) - u) - (u - L) / ((lam i : ℝ) : ℂ)))
      (𝓝 L) (𝓝 0) := by
    have hterm : ∀ i ∈ Finset.univ.erase i₀,
        Tendsto (fun u : ℂ => (c i : ℂ) * ((u - L) / (((lam i : ℝ) : ℂ) - u)
          - (u - L) / ((lam i : ℝ) : ℂ))) (𝓝 L) (𝓝 0) := by
      intro i hi
      have hden : Tendsto (fun u : ℂ => (((lam i : ℝ) : ℂ) - u)) (𝓝 L)
          (𝓝 (((lam i : ℝ) : ℂ) - L)) :=
        (tendsto_const_nhds (x := ((lam i : ℝ) : ℂ))).sub
          (tendsto_id : Tendsto (fun u : ℂ => u) (𝓝 L) (𝓝 L))
      have := (tendsto_const_nhds (x := ((c i : ℝ) : ℂ))).mul
        ((hid.div hden (hneL i hi)).sub (hid.div_const ((lam i : ℝ) : ℂ)))
      simpa using this
    have := tendsto_finsetSum (Finset.univ.erase i₀) hterm
    simpa using this
  have hlim : Tendsto h (𝓝 L) (𝓝 (-(c i₀ : ℂ))) := by
    have hsum := (h1.add h2).add h3
    rw [show (-(c i₀ : ℂ)) = 0 + -(c i₀ : ℂ) + 0 by ring]
    exact hsum
  -- the germ's residue quotient agrees with `h` away from `L`
  have hcongr : ∀ᶠ u in 𝓝[≠] L, h u = (u - L) * herglotzGerm gam c lam u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have huL : u - L ≠ 0 := sub_ne_zero.mpr (by simpa using hu)
    have hLu : L - u ≠ 0 := fun hz => huL (by linear_combination -hz)
    have hi₀ : (u - L) / (((lam i₀ : ℝ) : ℂ) - u) = -1 := by
      rw [← hL, div_eq_iff hLu]
      ring
    have hexp : (u - L) * herglotzGerm gam c lam u
        = (u - L) * ((gam : ℂ) * u)
          + ((c i₀ : ℂ) * ((u - L) / (((lam i₀ : ℝ) : ℂ) - u) - (u - L) / ((lam i₀ : ℝ) : ℂ))
            + ∑ i ∈ Finset.univ.erase i₀, (c i : ℂ) * ((u - L) / (((lam i : ℝ) : ℂ) - u)
              - (u - L) / ((lam i : ℝ) : ℂ))) := by
      rw [herglotzGerm, mul_add, Finset.mul_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      congr 1
      · rw [mul_sub, mul_sub, mul_one_div, mul_one_div]; ring
      · exact Finset.sum_congr rfl fun i _ => by
          rw [mul_sub, mul_sub, mul_one_div, mul_one_div]; ring
    rw [hexp, hi₀, hh, ← add_assoc]
  exact Tendsto.congr' hcongr (hlim.mono_left nhdsWithin_le_nhds)

end Herglotz

/-! ## The reduction -/

section Reduction

variable {ι : Type*} [Fintype ι] {R : ℂ → ℂ} {c lam : ι → ℝ}

/-- **What `hrep` still needs, and nothing more.**  After the principal parts `c_i/(λ_i - u)`
are subtracted from the germ, what is left is affine with real nonnegative slope.

This is where the Herglotz--Nevanlinna representation enters `thm:spectral-image`(2) ⟹ (3), and
`hrep_of_entirePartAffine` shows it is the *only* place: the regularization at the origin, the
Pick property of the resulting form, and the residues are all proved. -/
def EntirePartAffine (R : ℂ → ℂ) (c lam : ι → ℝ) : Prop :=
  ∃ gam : ℝ, 0 ≤ gam ∧ ∃ b : ℂ, ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) →
    R u = (gam : ℂ) * u + b + ∑ i, (c i : ℂ) / ((lam i : ℂ) - u)

/-- **The reduction.**  Given the affine entire part and `R(0) = 0`, the regularized form of
`hrep` follows: evaluating at the origin pins the additive constant to `-Σ c_i/λ_i`, which is
exactly the regularization. -/
theorem hrep_of_entirePartAffine (hl0 : ∀ i, lam i ≠ 0) (hR0 : R 0 = 0)
    (h : EntirePartAffine R c lam) :
    ∃ gam : ℝ, 0 ≤ gam ∧ ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) →
      R u = (gam : ℂ) * u + ∑ i, (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ)) := by
  obtain ⟨gam, hgam, b, hsplit⟩ := h
  have hl0' : ∀ i, ((lam i : ℝ) : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (hl0 i)
  have hzero : ∀ i, ((lam i : ℝ) : ℂ) ≠ 0 := hl0'
  have hb : b = -∑ i, (c i : ℂ) / (lam i : ℂ) := by
    have h0 := hsplit 0 fun i => hzero i
    rw [hR0] at h0
    have hsimp : ∑ i, (c i : ℂ) / ((lam i : ℂ) - 0) = ∑ i, (c i : ℂ) / (lam i : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_zero]
    rw [mul_zero, zero_add, hsimp] at h0
    linear_combination -h0
  refine ⟨gam, hgam, fun u hu => ?_⟩
  rw [hsplit u hu, hb]
  rw [show ∑ i, (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ))
      = (∑ i, (c i : ℂ) / ((lam i : ℂ) - u)) - ∑ i, (c i : ℂ) / (lam i : ℂ) by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub]
    congr 1 <;> rw [mul_one_div]]
  ring

/-- **`thm:spectral-image`(2) ⟹ (3) on the reduced hypothesis.**  `three_of_two` restated with
`EntirePartAffine` in place of `hrep`: the classical input is now one named lemma about the
entire part rather than the whole canonical representation. -/
theorem three_of_two_of_entirePartAffine {delta : ℝ} (hdelta : 0 < delta)
    (hc : ∀ i, 0 < c i) (hlam : ∀ i, delta ≤ |lam i|) (hinj : Function.Injective lam)
    (hquant : ∀ i, ∃ n : ℕ, c i = n * |lam i|) (hR0 : R 0 = 0)
    (haff : EntirePartAffine R c lam) (hR1 : HasDerivAt R 1 0) :
    ∃ P : ParamMeasure, (∀ i, P.mass (1 / lam i) = c i / lam i ^ 2) ∧
      ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) → R u = pickOf P.mass u := by
  have hl0 : ∀ i, lam i ≠ 0 := fun i hz => by
    have h := hlam i
    rw [hz, abs_zero] at h
    linarith
  obtain ⟨gam, hgam, hrep⟩ := hrep_of_entirePartAffine hl0 hR0 haff
  obtain ⟨P, -, hpole, -, hval⟩ :=
    three_of_two hgam hdelta hc hlam hinj hquant hrep hR1
  exact ⟨P, hpole, hval⟩

/-- The reduction is not vacuous: the germ itself satisfies `EntirePartAffine`, with the slope
`γ` and the constant `-Σ c_i/λ_i`. -/
theorem entirePartAffine_herglotzGerm {gam : ℝ} (hgam : 0 ≤ gam) (_hl0 : ∀ i, lam i ≠ 0) :
    EntirePartAffine (herglotzGerm gam c lam) c lam := by
  refine ⟨gam, hgam, -∑ i, (c i : ℂ) / (lam i : ℂ), fun u _ => ?_⟩
  rw [herglotzGerm]
  rw [show ∑ i, (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ))
      = (∑ i, (c i : ℂ) / ((lam i : ℂ) - u)) - ∑ i, (c i : ℂ) / (lam i : ℂ) by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub]
    congr 1 <;> rw [mul_one_div]]
  ring

end Reduction


/-! ## Closing the reduction -/

section Meromorphic

variable {ι : Type*} [Fintype ι] {R E : ℂ → ℂ} {c lam : ι → ℝ}

/-- **`EntirePartAffine` from meromorphy and the Pick property.**  This is the step that used to
be assumed.  The hypotheses are `thm:spectral-image`(2) as it stands: `R` is meromorphic on `ℂ`
with at worst simple poles at the real points `λᵢ`, residues `-cᵢ` -- stated by exhibiting the
entire remainder `E` -- it is real on the axis, which is what the paper means by the
continuation across `ℝ` being a continuation by reflection, and it has nonnegative imaginary
part on the upper half-plane.

All the content is `Shields.eq_affine_add_principalParts_of_pick`; this only repackages its
conclusion in the shape `EntirePartAffine` asserts. -/
theorem entirePartAffine_of_pick (hc : ∀ i, 0 ≤ c i) (hE : Differentiable ℂ E)
    (hsplit : ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) →
      R u = E u + ∑ i, (c i : ℂ) / ((lam i : ℂ) - u))
    (hconjR : ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) →
      R ((starRingEnd ℂ) u) = (starRingEnd ℂ) (R u))
    (hpick : ∀ z : ℂ, 0 < z.im → 0 ≤ (R z).im) :
    EntirePartAffine R c lam := by
  obtain ⟨gam, hgam, b, hrep⟩ :=
    Shields.eq_affine_add_principalParts_of_pick hc hE hsplit hconjR hpick
  exact ⟨gam, hgam, (b : ℂ), hrep⟩

/-- **`thm:spectral-image`(2) ⟹ (3), from clause (2) as stated.**  The hypotheses are now the
paper's: `R` is meromorphic on `ℂ` with simple poles at the real `λᵢ` and residues `-cᵢ` (given by
exhibiting the entire remainder), real on the axis, Pick on the upper half-plane, normalized by
`R 0 = 0` and `R' 0 = 1`, with residues quantized by their pole locations.  No canonical
representation is assumed anywhere. -/
theorem three_of_two_of_pick {delta : ℝ} (hdelta : 0 < delta)
    (hc : ∀ i, 0 < c i) (hlam : ∀ i, delta ≤ |lam i|) (hinj : Function.Injective lam)
    (hquant : ∀ i, ∃ n : ℕ, c i = n * |lam i|) (hR0 : R 0 = 0) (hR1 : HasDerivAt R 1 0)
    (hE : Differentiable ℂ E)
    (hsplit : ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) →
      R u = E u + ∑ i, (c i : ℂ) / ((lam i : ℂ) - u))
    (hconjR : ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) →
      R ((starRingEnd ℂ) u) = (starRingEnd ℂ) (R u))
    (hpick : ∀ z : ℂ, 0 < z.im → 0 ≤ (R z).im) :
    ∃ P : ParamMeasure, (∀ i, P.mass (1 / lam i) = c i / lam i ^ 2) ∧
      ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) → R u = pickOf P.mass u :=
  three_of_two_of_entirePartAffine hdelta hc hlam hinj hquant hR0
    (entirePartAffine_of_pick (fun i => (hc i).le) hE hsplit hconjR hpick) hR1

end Meromorphic

end EdreiRecon
