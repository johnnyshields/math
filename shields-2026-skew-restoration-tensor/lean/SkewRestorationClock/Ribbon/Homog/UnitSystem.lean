/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/UnitSystem.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Homog.IotaInf
import SkewRestorationClock.Ribbon.ChainStep

/-!
# The scaled linear system at span zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:threshold`: "Scaling the solve and its forcing together gives the heat with
constant `ν`.  Positive whole blocks stay invertible generically at `ν = 0` by the strictly positive
sorted indices.").

`NN ρ k = expandN (h_{ρ - k})` is the entry of the scaled system: a regular Laurent series, `0` for
`ρ < k`, `T` for `ρ = k`, and the constant `letter h_{ρ - k}` for `ρ > k`; its constant coefficient
is `letter (hh0 (ρ - k))`.  A square `(NN (row a) (val b))` with strictly increasing `val`, `row` and
`val b < row b` has a regular left inverse (`exists_regular_left_inv`): its determinant has the
nonzero constant coefficient `letter (det (hh0 (row a - val b)))` (`det_hh0_subtype_ne_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open MvPolynomial SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators HahnSeries

/-- The entry of the scaled system: the `ν`-expansion of the letter `h_{ρ - k}`. -/
noncomputable def NN (ρ k : ℕ) : LaurentSeries KK := expandN (hhN ((ρ : ℤ) - (k : ℤ)))

theorem NN_regular (ρ k : ℕ) : Regular (NN ρ k) := expandN_regular _

theorem NN_eq_zero {ρ k : ℕ} (h : ρ < k) : NN ρ k = 0 := by
  have : ((ρ : ℤ) - (k : ℤ)) < 0 := by omega
  simp [NN, hhN_of_neg this]

theorem NN_self (k : ℕ) : NN k k = HahnSeries.single (1 : ℤ) (1 : KK) := by
  simp [NN, expandN_nu]

theorem NN_coeff_zero (ρ k : ℕ) : (NN ρ k).coeff 0 = letter (hh0 ((ρ : ℤ) - (k : ℤ))) := by
  rw [NN, expandN_coeff_zero, zeroN_hhN]

section Matrix

variable {β : Type*} [Fintype β]

/-- The scaled system over `LamN`. -/
noncomputable def NMat (val row : β → ℕ) : Matrix β β LamN :=
  Matrix.of fun a b => hhN ((row a : ℤ) - (val b : ℤ))

/-- The scaled system over the Laurent series. -/
noncomputable def NSys (val row : β → ℕ) : Matrix β β (LaurentSeries KK) :=
  Matrix.of fun a b => NN (row a) (val b)

theorem NSys_eq_map (val row : β → ℕ) : NSys val row = (NMat val row).map expandN := rfl

theorem zeroN_NMat (val row : β → ℕ) :
    (NMat val row).map zeroN = Matrix.of fun a b => hh0 ((row a : ℤ) - (val b : ℤ)) := by
  ext a b
  simp [NMat, zeroN_hhN]

/-- **The determinant of a positive square is a unit power series.**  Its constant coefficient is
the letter image of the `ν = 0` determinant. -/
theorem det_NSys_coeff_zero [LinearOrder β] (val row : β → ℕ) (hval : StrictMono val)
    (hrow : StrictMono row) (hlt : ∀ b, val b < row b) : (NSys val row).det.coeff 0 ≠ 0 := by
  have h1 : (NSys val row).det = expandN (NMat val row).det := by
    rw [NSys_eq_map]; exact (RingHom.map_det expandN (NMat val row)).symm
  have h2 : zeroN (NMat val row).det = ((NMat val row).map zeroN).det :=
    RingHom.map_det zeroN (NMat val row)
  rw [h1, expandN_coeff_zero, h2, zeroN_NMat]
  refine letter_ne_zero ?_
  exact det_hh0_subtype_ne_zero (fun a => (row a : ℤ)) (fun a => (val a : ℤ))
    (fun a b h => by show (row a : ℤ) < row b; exact_mod_cast hrow h)
    (fun a b h => by show (val a : ℤ) < val b; exact_mod_cast hval h)
    (fun b => by exact_mod_cast hlt b)

/-- **A positive square of the scaled system has a regular left inverse.** -/
theorem exists_regular_left_inv [LinearOrder β] (val row : β → ℕ) (hval : StrictMono val)
    (hrow : StrictMono row) (hlt : ∀ b, val b < row b) :
    ∃ R : Matrix β β (LaurentSeries KK), (∀ a b, Regular (R a b)) ∧ R * NSys val row = 1 := by
  set M := NSys val row with hM
  have hDreg : Regular M.det := by
    have h1 : (NSys val row).det = expandN (NMat val row).det := by
      rw [NSys_eq_map]; exact (RingHom.map_det expandN (NMat val row)).symm
    rw [hM, h1]; exact expandN_regular _
  have hD0 := det_NSys_coeff_zero val row hval hrow hlt
  obtain ⟨hinvreg, -, hmul⟩ := regular_inv_of_coeff hDreg hD0
  have hDne : M.det ≠ 0 := fun h => hD0 (by rw [h]; simp)
  refine ⟨Matrix.of fun a b => M.det⁻¹ * M.adjugate a b, fun a b => ?_, ?_⟩
  · refine Regular.mul hinvreg ?_
    have : M.adjugate = (Matrix.adjugate (NMat val row)).map expandN := by
      have := RingHom.map_adjugate expandN (NMat val row)
      rw [hM, NSys_eq_map]
      simpa [RingHom.mapMatrix_apply] using this.symm
    rw [this, Matrix.map_apply]
    exact expandN_regular _
  · have hinv : M.det⁻¹ * M.det = 1 := by rw [mul_comm]; exact hmul
    refine Matrix.ext fun a b => ?_
    have h := congrFun (congrFun (Matrix.adjugate_mul M) a) b
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
    calc ∑ c, M.det⁻¹ * M.adjugate a c * M c b = M.det⁻¹ * ∑ c, M.adjugate a c * M c b := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      _ = M.det⁻¹ * (M.det * if a = b then 1 else 0) := by rw [h]
      _ = _ := by split_ifs <;> simp [hinv]

end Matrix

end SkewRestorationClock.Ribbon.Homog
