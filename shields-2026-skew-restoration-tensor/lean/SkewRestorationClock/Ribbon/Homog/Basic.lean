/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/Basic.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.Diagram
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The homogenized letters `Λ[ν]`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:threshold`: "At span zero replace the positive letters by `h_i/ν` ... the heat with
constant `ν`").

`LamN = ℚ[h_0, h_1, …]` with `ν = h_0` a letter.  `hhN j` is `h_j` for `j ≥ 0` and `0` for `j < 0`,
`jtSeriesN = ∑ h_n z^n` over `LamNField = Frac LamN` (constant coefficient `ν`, not `1`).

* `specN : LamN →ₐ Λ`, `ν ↦ 1`, sends `hhN j` to `hh j`; `inclN : Λ →ₐ LamN` is the inclusion of the
  letters `h_n`, `n ≥ 1`; `specN ∘ inclN = id`.
* The determinant of a `k × k` matrix whose entries are homogeneous of degree `1` is homogeneous of
  degree `k` (`det_isHomogeneous`).  Hence the number of columns of a nonzero weak square
  `(h_{r_i - c_j})` is the total degree of its determinant (`totalDegree_det_hhMatN`), and associated
  determinants have the same number of columns (`card_eq_of_associated_det`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open MvPolynomial SkewGluing

/-- `ℚ[ν, h_1, h_2, …]` with `ν = h_0` a letter. -/
abbrev LamN : Type := MvPolynomial ℕ ℚ

/-- The fraction field of `LamN`. -/
abbrev LamNField : Type := FractionRing LamN

/-- The letter `ν = h_0`. -/
noncomputable def nu : LamN := X 0

/-- `h_j` for `j ≥ 0` (with `h_0 = ν`), `0` for `j < 0`. -/
noncomputable def hhN (j : ℤ) : LamN := if j < 0 then 0 else X j.toNat

@[simp] theorem hhN_of_neg {j : ℤ} (hj : j < 0) : hhN j = 0 := by simp [hhN, hj]

@[simp] theorem hhN_zero : hhN 0 = nu := by simp [hhN, nu]

theorem hhN_of_nonneg {j : ℤ} (hj : 0 ≤ j) : hhN j = X j.toNat := by simp [hhN, not_lt.mpr hj]

/-- `H_ν = ∑ h_n z^n`, constant coefficient `ν`. -/
noncomputable def jtSeriesN : PowerSeries LamNField :=
  PowerSeries.mk fun i => algebraMap LamN LamNField (hhN (i : ℤ))

theorem constantCoeff_jtSeriesN : PowerSeries.constantCoeff jtSeriesN = algebraMap LamN LamNField nu := by
  simp [jtSeriesN]

theorem constantCoeff_jtSeriesN_ne_zero : PowerSeries.constantCoeff jtSeriesN ≠ 0 := by
  rw [constantCoeff_jtSeriesN]
  intro h
  have := IsFractionRing.injective LamN LamNField (h.trans (map_zero _).symm)
  simp [nu, X_ne_zero] at this

/-- The specialization `ν ↦ 1`. -/
noncomputable def specN : LamN →ₐ[ℚ] Lambda :=
  aeval fun n => if h : 0 < n then X ⟨n, h⟩ else 1

/-- The inclusion of the letters `h_n`, `n ≥ 1`. -/
noncomputable def inclN : Lambda →ₐ[ℚ] LamN :=
  aeval fun k : ℕ+ => X (k : ℕ)

theorem specN_hhN (j : ℤ) : specN (hhN j) = hh j := by
  by_cases hj : j < 0
  · simp [hhN, hj, hh]
  · simp [hhN, hj, hh, hPos, specN]

theorem isHomogeneous_hhN (j : ℤ) : (hhN j).IsHomogeneous 1 := by
  by_cases hj : j < 0
  · simp [hhN, hj, isHomogeneous_zero]
  · simp only [hhN, hj, if_false]
    exact isHomogeneous_X _ _

/-- **The determinant of a square of letters of degree `1` is homogeneous of degree `k`.** -/
theorem det_isHomogeneous {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι LamN)
    (h : ∀ i j, (M i j).IsHomogeneous 1) : M.det.IsHomogeneous (Fintype.card ι) := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def]
  have hp : (∏ i, M (σ i) i).IsHomogeneous (Fintype.card ι) := by
    have := IsHomogeneous.prod (Finset.univ : Finset ι) (fun i => M (σ i) i) (fun _ => 1)
      (fun i _ => h _ _)
    simpa using this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1, hp, hp.neg]

/-- The matrix with entries `h_{rv r - cv c}`, `h_0 = ν`. -/
noncomputable def hhMatN {α : Type*} (rv cv : α → ℕ) : Matrix α α LamN :=
  Matrix.of fun r c => hhN ((rv r : ℤ) - (cv c : ℤ))

/-- **The number of columns is the degree of the determinant.** -/
theorem totalDegree_det_hhMatN {α : Type*} [Fintype α] [DecidableEq α] (rv cv : α → ℕ)
    (h : (hhMatN rv cv).det ≠ 0) : (hhMatN rv cv).det.totalDegree = Fintype.card α :=
  (det_isHomogeneous _ fun i j => isHomogeneous_hhN _).totalDegree h

/-- Associated nonzero determinants of two squares have the same number of columns. -/
theorem card_eq_of_associated_det {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (rv cv : α → ℕ) (rv' cv' : β → ℕ) (h : (hhMatN rv cv).det ≠ 0)
    (h' : (hhMatN rv' cv').det ≠ 0) (hass : Associated (hhMatN rv cv).det (hhMatN rv' cv').det) :
    Fintype.card α = Fintype.card β := by
  obtain ⟨u, hu⟩ := hass
  obtain ⟨κ, hκu, hκ⟩ := (isUnit_iff_eq_C_of_isReduced (P := (u : LamN))).mp u.isUnit
  rw [← totalDegree_det_hhMatN rv cv h, ← totalDegree_det_hhMatN rv' cv' h', ← hu, hκ,
    totalDegree_mul_of_isDomain h (C_ne_zero.mpr (isUnit_iff_ne_zero.mp hκu))]
  simp

end SkewRestorationClock.Ribbon.Homog
