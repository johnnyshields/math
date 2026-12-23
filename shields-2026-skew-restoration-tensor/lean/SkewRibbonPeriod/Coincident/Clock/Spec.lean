-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/Spec.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/Spec.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/Spec.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.Frame
import SkewRibbonPeriod.Coincident.Entry.ClassPole
import SkewRibbonPeriod.Contacts.Leading.RigidityDet
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# The physical specialization of the coincident reader

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The contact calculation of `thm:contact-rigidity`,
with coherent `h_0 = ν`, gives endpoint products ... at one separated negative-lex
specialization".

Over `F = HahnSeries ℤ ℝ` and `K = RatFunc F` with the transcendental `t = X`, the specialization
of the low and port variables used by the residue calculation is `h_d = hSeries hr d / ν` for
`0 < d < g`, `d ≠ u`, `h_u = t`, the single port `x_1 = 1`, and `h_0 = 1`.  Every kept value is a
polynomial of degree at most one in `t` (`hpoly`), and the top entries are those polynomials
evaluated at `t` (`topE_eq_aeval`).

`det_ne_zero_of_sdet` turns a nonzero sorted real board into a nonzero determinant of any matrix
whose entries are `c · hSeries hr (R i - C j)`, indexed by an arbitrary type (the private blocks of
the profile), and `det_aeval_ne_zero` evaluates a polynomial matrix at `t`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Contacts HahnSeries Polynomial Matrix

/-- The Laurent series field. -/
abbrev HF := HahnSeries ℤ ℝ

/-- The rational functions in the transcendental `t`. -/
abbrev RF := RatFunc HF

theorem nu_ne_zero : (nu : HF) ≠ 0 := by
  unfold nu
  exact single_ne_zero one_ne_zero

/-- The low values: `hSeries hr d / ν`, and `t` at `d = u`. -/
noncomputable def loS (hr : ℤ → ℝ) (u : ℕ) : ℕ → RF := fun m =>
  if m = u then RatFunc.X else algebraMap HF RF (hSeries hr m / nu)

/-- The port values: `x_1 = 1` and no other port. -/
noncomputable def xS : ℕ → RF := fun d => if d = 1 then 1 else 0

/-- The kept generator values as polynomials of degree at most one in `t`. -/
noncomputable def hpoly (hr : ℤ → ℝ) (g u : ℕ) (m : ℕ) : HF[X] :=
  if m = 0 then 1 else if m < g then
    (if m = u then X else C (hSeries hr m / nu))
  else if m % g = u ∧ m / g = 1 then 1 else 0

theorem aeval_X_injective : Function.Injective (aeval (RatFunc.X : RF) : HF[X] →ₐ[HF] RF) :=
  transcendental_iff_injective.mp RatFunc.transcendental_X

theorem hn_eq_aeval (hr : ℤ → ℝ) (g u : ℕ) (hu : 0 < u) (m : ℕ) :
    hn g u (loS hr u) xS m = aeval (RatFunc.X : RF) (hpoly hr g u m) := by
  unfold hn hpoly
  by_cases h0 : m = 0
  · simp [h0]
  by_cases h1 : m < g
  · by_cases h2 : m = u
    · subst h2
      have : ¬ m = 0 := h0
      simp [this, h1, loS]
    · simp [h0, h1, h2, loS]
  · by_cases h2 : m % g = u
    · by_cases h3 : m / g = 1
      · simp [h0, h1, h2, h3, xS]
      · simp [h0, h1, h2, h3, xS]
    · simp [h0, h1, h2]

/-- The polynomial entry of the top matrix. -/
noncomputable def topPoly (hr : ℤ → ℝ) (g u : ℕ) (β γ : ℕ) : HF[X] :=
  if β < γ ∨ β % g < γ % g then 0 else hpoly hr g u (β - γ)

theorem topE_eq_aeval (hr : ℤ → ℝ) (g u : ℕ) (hu : 0 < u) (β γ : ℕ) :
    topE g u (loS hr u) xS β γ = aeval (RatFunc.X : RF) (topPoly hr g u β γ) := by
  unfold topE topPoly
  split_ifs
  · simp
  · exact hn_eq_aeval hr g u hu _

/-- The value of a kept polynomial at `t = h_u / ν`, below `g`. -/
theorem eval_hpoly_low (hr : ℤ → ℝ) {g u m : ℕ} (hm : m < g) :
    (hpoly hr g u m).eval (hSeries hr u / nu) = hSeries hr m / nu := by
  unfold hpoly
  by_cases h0 : m = 0
  · subst h0
    have : hSeries hr 0 / nu = 1 := by
      have : hSeries hr 0 = nu := by simp [hSeries]
      rw [this]; exact div_self nu_ne_zero
    simp [this]
  · by_cases h2 : m = u
    · subst h2; simp [h0, hm]
    · simp [h0, hm, h2]

/-! ### Nonzero determinants from nonzero sorted boards -/

section Dets

variable {ι : Type*} [Fintype ι]

/-- A strictly decreasing enumeration of an injective label function. -/
theorem exists_equiv_desc [DecidableEq ι] {R : ι → ℤ} (hR : Function.Injective R) {n : ℕ}
    (hc : (Finset.univ.image R).card = n) :
    ∃ σ : Fin n ≃ ι, ∀ a, R (σ a) = desc (Finset.univ.image R) hc a := by
  have hcard : Fintype.card ι = n := by
    rw [← hc, Finset.card_image_of_injective _ hR]; simp
  choose s hs using fun a : Fin n =>
    Finset.mem_image.mp (desc_mem (S := Finset.univ.image R) hc a)
  have hinj : Function.Injective s := fun a b h => by
    apply desc_injective hc
    rw [← (hs a).2, ← (hs b).2, h]
  have hbij : Function.Bijective s := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp [hcard]⟩
  exact ⟨Equiv.ofBijective s hbij, fun a => by simpa using (hs a).2⟩

/-- **A nonzero sorted real board makes every matrix of its entries nonsingular.**  If the
entries of `N` are `c · hSeries hr (R i - C j)` for injective labels with `sdet hr R C ≠ 0`,
then `N` has nonzero determinant. -/
theorem det_ne_zero_of_sdet [DecidableEq ι] (hr : ℤ → ℝ) {R C : ι → ℤ} (hR : Function.Injective R)
    (hC : Function.Injective C) {c : HF} (hc : c ≠ 0) (N : Matrix ι ι HF)
    (hN : ∀ i j, N i j = c * hSeries hr (R i - C j))
    (hs : sdet hr (Finset.univ.image R) (Finset.univ.image C) ≠ 0) : N.det ≠ 0 := by
  set n := Fintype.card ι with hn
  have hRc : (Finset.univ.image R).card = n := by
    rw [Finset.card_image_of_injective _ hR]; simp [hn]
  have hCc : (Finset.univ.image C).card = n := by
    rw [Finset.card_image_of_injective _ hC]; simp [hn]
  obtain ⟨σ, hσ⟩ := exists_equiv_desc hR hRc
  obtain ⟨τ, hτ⟩ := exists_equiv_desc hC hCc
  rw [sdet_eq hr hRc hCc] at hs
  have hB := nuBoard_det_ne_zero hr (desc (Finset.univ.image R) hRc)
    (desc (Finset.univ.image C) hCc) (desc_injective hRc) (desc_injective hCc) hs
  have e : nuBoard hr (desc (Finset.univ.image R) hRc) (desc (Finset.univ.image C) hCc) =
      c⁻¹ • N.submatrix σ τ := by
    ext a b
    simp only [nuBoard, Matrix.of_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
      hN, ← hσ, ← hτ]
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [e, Matrix.det_smul] at hB
  intro h0
  apply hB
  have : (N.submatrix σ τ).det = 0 := by
    have h1 : N.submatrix σ τ = (N.submatrix σ σ).submatrix id (τ.trans σ.symm : Equiv.Perm (Fin n)) := by
      ext a b; simp
    rw [h1, Matrix.det_permute', Matrix.det_submatrix_equiv_self, h0]
    simp
  rw [this, mul_zero]

/-- The determinant of a polynomial matrix evaluated at `t` is nonzero as soon as its value at
some point is. -/
theorem det_aeval_ne_zero [DecidableEq ι] (N0 : Matrix ι ι HF[X]) (a : HF)
    (h : (N0.map (Polynomial.evalRingHom a)).det ≠ 0) :
    (N0.map (aeval (RatFunc.X : RF))).det ≠ 0 := by
  have h1 : (N0.map (aeval (RatFunc.X : RF))).det = aeval (RatFunc.X : RF) N0.det := by
    have := RingHom.map_det (aeval (RatFunc.X : RF) : HF[X] →ₐ[HF] RF).toRingHom N0
    exact this.symm
  rw [h1]
  have h2 : N0.det ≠ 0 := by
    intro h0
    apply h
    have := RingHom.map_det (Polynomial.evalRingHom a) N0
    rw [h0, map_zero] at this
    exact this.symm
  exact fun h3 => h2 (aeval_X_injective (by rw [h3, map_zero]))

end Dets

end SkewRibbonPeriod
