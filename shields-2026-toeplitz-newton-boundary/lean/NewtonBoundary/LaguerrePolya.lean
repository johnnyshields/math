/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Analysis.Complex.LaguerrePolya
import NewtonBoundary.ZeroTransfer

/-!
# The Laguerre–Pólya class

The content of this module now lives in `Shields.Analysis.Complex.LaguerrePolya`,
shared across the papers in this repository and written in the form a Mathlib pull request would
take.  Nothing was dropped in the move and no statement changed; what remains here is the
re-export, so that every reference in this development resolves exactly as before.

What stays below is the part specific to this paper, which is not Mathlib material.
-/

namespace NewtonBoundary

open Complex Filter Metric Polynomial Set Topology

export Shields (HasRealCoeffs HasRealCoeffs.im_eval_ofReal HasRealCoeffs.derivative
  IsLaguerrePolyaLimit IsLaguerrePolyaLimit.differentiable IsLaguerrePolyaLimit.analyticOnNhd
  im_apply_ofReal_of_tendsto IsLaguerrePolyaLimit.im_apply_ofReal
  IsLaguerrePolyaLimit.of_tendstoLocallyUniformly norm_eval_le_of_isRealRooted
  IsLaguerrePolyaLimit.norm_le IsLaguerrePolyaLimit.im_eq_zero_of_eq_zero
  tendstoLocallyUniformly_derivative card_rootsIn_le_one_of_derivative_ne_zero
  exists_radius_eventually_card_rootsIn_eq_one isLaguerrePolyaLimit_of_tendsto
  isLaguerrePolyaLimit_eval isLaguerrePolyaLimit_exp
  not_exists_polynomial_eval_eq_exp exists_isLaguerrePolyaLimit_not_polynomial)

/-! ### `cor:appNF-LP`

The corollary states two things and proves them by citing two facts about the class, both of
which `Shields.Analysis.Complex.LaguerrePolya` carries.  The statement below is the corollary
itself, assembled: nothing new is proved here, and the point of writing it out is that the
paper result should have a name in this development rather than being reachable only by
composing two lemmas.

Its hypothesis — real-rootedness of the finite polynomials — is exactly the hypothesis the
corollary carries.  The paper's remark that it is *automatic* for genuine Schoenberg--Edrei
approximants rests on `thm:sturm`, which is one of §2's eleven imports from the classification
companion and is not proved here. -/

/-- **`cor:appNF-LP`.**  A real slice producing real-rooted finite polynomials with real
coefficients, whose normalized functions converge locally uniformly on `ℂ` to a profile that is
not identically zero, puts that profile in the Laguerre--Pólya class: it is entire, real on the
real axis, and every one of its zeros is real.  And each **simple** real zero of the profile
attracts exactly one finite zero — in every small enough disc about it, for all large `n`,
counted with multiplicity — which is the corollary's "uniquely labeled finite parameter
zeros".

The rescaling carrying the finite zeros to the real axis does not appear: it has already been
applied when `p n` is formed, and the corollary asks of it only that it be real and
zero-preserving, which is what makes `IsRealRooted (p n)` the right hypothesis rather than a
statement about the unrescaled family. -/
theorem appNF_LP {p : ℕ → Polynomial ℂ} {f : ℂ → ℂ} (hreal : ∀ n, IsRealRooted (p n))
    (hcoeff : ∀ n, HasRealCoeffs (p n))
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f atTop) (hne : ∃ w, f w ≠ 0) :
    IsLaguerrePolyaLimit f ∧ Differentiable ℂ f ∧ (∀ x : ℝ, (f (x : ℂ)).im = 0) ∧
      (∀ z : ℂ, f z = 0 → z.im = 0) ∧
      ∀ x₀ : ℝ, f (x₀ : ℂ) = 0 → deriv f (x₀ : ℂ) ≠ 0 →
        ∃ r > 0, ∀ ε, 0 < ε → ε ≤ r →
          ∀ᶠ n in atTop, (rootsIn (p n) ((x₀ : ℂ)) ε).card = 1 := by
  obtain ⟨hLP, hdiff, hre, hzeros⟩ := isLaguerrePolyaLimit_of_tendsto hreal hcoeff hconv hne
  exact ⟨hLP, hdiff, hre, hzeros, fun x₀ hx₀ hs =>
    exists_radius_eventually_card_rootsIn_eq_one hreal hcoeff hconv hx₀ hs⟩

/-! ### The Schoenberg--Edrei genus-zero symbol

`exp` shows the class is larger than the polynomials.  This section exhibits the object the paper is
actually about: the genus-zero symbol `∏ (1 + βⱼ t)` of a summable sequence, whose finite
truncations are the real-rooted polynomials the class is generated from. -/

/-- The genus-zero Schoenberg--Edrei symbol `∏ (1 + βⱼ t)`. -/
noncomputable def edreiSymbol (β : ℕ → ℝ) (t : ℂ) : ℂ := ∏' j, (1 + (β j : ℂ) * t)

/-- The truncation of `edreiSymbol` to its first `n` factors, coerced from a real polynomial. -/
private noncomputable def edreiSymbolApprox (β : ℕ → ℝ) (n : ℕ) : Polynomial ℂ :=
  (∏ j ∈ Finset.range n, (1 + Polynomial.C (β j) * Polynomial.X)).map (algebraMap ℝ ℂ)

private theorem hasRealCoeffs_edreiSymbolApprox (β : ℕ → ℝ) (n : ℕ) :
    HasRealCoeffs (edreiSymbolApprox β n) := fun i => by
  rw [edreiSymbolApprox, Polynomial.coeff_map]
  simp

private theorem eval_edreiSymbolApprox (β : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    (edreiSymbolApprox β n).eval z = ∏ j ∈ Finset.range n, (1 + (β j : ℂ) * z) := by
  simp [edreiSymbolApprox]

private theorem isRealRooted_edreiSymbolApprox (β : ℕ → ℝ) (n : ℕ) :
    IsRealRooted (edreiSymbolApprox β n) := by
  rw [isRealRooted_iff_forall_im]
  intro z hz
  have hval : ∏ j ∈ Finset.range n, (1 + (β j : ℂ) * z) = 0 := by
    rw [← eval_edreiSymbolApprox]; exact (mem_roots'.mp hz).2
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hval
  have hβj : ((β j : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h] at hj
    simp at hj
  have hzval : z = -(((β j)⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination hj
  rw [hzval]
  simp

private theorem tendstoUniformlyOn_edreiSymbolApprox {β : ℕ → ℝ}
    (hβ : Summable fun j => |β j|) (R : ℝ) :
    TendstoUniformlyOn (fun n z => (edreiSymbolApprox β n).eval z) (edreiSymbol β) atTop
      (closedBall (0 : ℂ) R) := by
  have hbd : ∀ᶠ j in atTop, ∀ z ∈ closedBall (0 : ℂ) R, ‖(β j : ℂ) * z‖ ≤ |β j| * R := by
    filter_upwards with j z hzm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hzR : ‖z‖ ≤ R := by simpa using mem_closedBall.mp hzm
    exact mul_le_mul_of_nonneg_left hzR (abs_nonneg _)
  have hprod := Summable.hasProdUniformlyOn_nat_one_add
    (f := fun (j : ℕ) (z : ℂ) => (β j : ℂ) * z)
    (isCompact_closedBall (0 : ℂ) R) (hβ.mul_right R) hbd
    (fun j => (continuous_const.mul continuous_id).continuousOn)
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn] at hprod
  intro u hu
  filter_upwards [tendsto_finset_range.eventually (hprod u hu)] with n hn z hz
  rw [eval_edreiSymbolApprox]
  exact hn z hz

/-- **The Schoenberg--Edrei genus-zero symbol lies in the class.**  Its truncations are the
real-rooted polynomials with real coefficients that generate the class, and summability of `|β|`
makes them converge locally uniformly. -/
theorem isLaguerrePolyaLimit_edreiSymbol {β : ℕ → ℝ} (hβ : Summable fun j => |β j|) :
    IsLaguerrePolyaLimit (edreiSymbol β) := by
  refine ⟨edreiSymbolApprox β, isRealRooted_edreiSymbolApprox β,
    hasRealCoeffs_edreiSymbolApprox β, ?_⟩
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact (tendstoUniformlyOn_edreiSymbolApprox hβ R).mono hR

/-! ### The hypotheses are satisfiable -/

/-- The class is inhabited and the hypotheses of the count are simultaneously satisfiable: the
identity is the locally uniform limit of the constant family `X`, whose members are real-rooted with
real coefficients, and `0` is a simple real zero of the limit. -/
example : IsLaguerrePolyaLimit (fun z : ℂ => z) ∧
    ∃ r > 0, ∀ ε, 0 < ε → ε ≤ r →
      ∀ᶠ _ : ℕ in atTop, (rootsIn (X : Polynomial ℂ) (((0 : ℝ) : ℂ)) ε).card = 1 := by
  have hreal : ∀ _ : ℕ, IsRealRooted (X : Polynomial ℂ) := fun _ => ⟨by simp, by simp⟩
  have hcoeff : ∀ _ : ℕ, HasRealCoeffs (X : Polynomial ℂ) := by
    intro _ i
    rcases eq_or_ne 1 i with rfl | h
    · simp
    · simp [coeff_X, h]
  have hconv : TendstoLocallyUniformly (fun (_ : ℕ) (z : ℂ) => (X : Polynomial ℂ).eval z)
      (fun z : ℂ => z) atTop := by
    intro u hu x
    refine ⟨univ, univ_mem, ?_⟩
    filter_upwards with n y _
    simpa using refl_mem_uniformity hu
  exact ⟨⟨fun _ => X, hreal, hcoeff, hconv⟩,
    exists_radius_eventually_card_rootsIn_eq_one hreal hcoeff hconv (x₀ := 0) (by simp) (by simp)⟩

/-- The summability hypothesis of `isLaguerrePolyaLimit_edreiSymbol` is met by a sequence that
vanishes nowhere, so the symbol it produces is a genuine infinite product. -/
example : IsLaguerrePolyaLimit (edreiSymbol fun j => (1 / 2 : ℝ) ^ j) :=
  isLaguerrePolyaLimit_edreiSymbol
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num) :
        Summable fun j : ℕ => ((1 : ℝ) / 2) ^ j).congr
      fun j => (abs_of_nonneg (by positivity)).symm)

end NewtonBoundary
