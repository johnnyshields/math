/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SkewOrder.lean (neutral strip)
import SkewRestorationClock.Domino.PeriodSumAll
import SkewRestorationClock.Domino.Order

/-!
# The order of the transformed period-sum defect

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `eq:skew`: "the common-sum error after one inverse transform has order at least
`p + 1`").

`defect_entries_dvd`: for four strips with `lem:period-sum` on all inputs, every entry of the
matrix `Δ = (P₁ + P₂) − (P₃ + P₄)` over `K⟦t⟧` is divisible by `t²`.  `tCoeff_eq_zero_of_dvd`: if
every entry of `D` is divisible by `t²` then the transformed entry `d_{ij}` has no coefficient of
`s^e` for `e < p + 1` (the transform loses at most `p - 1` orders).  Together
(`defect_transform_order`): the Fourier entries of the period-sum defect have order at least
`p + 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix

/-- **Order bound of the transform.**  If every entry of the phase matrix `D` is divisible by
`t²`, then `tCoeff D i j e = 0` for `e < p + 1`. -/
theorem tCoeff_eq_zero_of_dvd {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ}
    {ζ : L}
    (D : Fin p → Fin p → K⟦X⟧) (hD : ∀ a b, (X : K⟦X⟧) ^ 2 ∣ D a b) (i j : ℕ) {e : ℤ}
    (he : e < (p : ℤ) + 1) : tCoeff p ζ D i j e = 0 := by
  unfold tCoeff
  have hz : ∀ a b : Fin p, (∑ k ∈ Finset.range (e.toNat + 2),
      if (a : ℤ) - b + p * k = e then
        ζ ^ (i * (a : ℕ)) * (ζ ^ (j * (b : ℕ)))⁻¹ * algebraMap K L (coeff k (D a b))
      else 0) = 0 := by
    intro a b
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases h : (a : ℤ) - b + p * k = e
    · have ha := a.2
      have hb := b.2
      have hk2 : k < 2 := by
        by_contra hk2
        have : (2 : ℤ) ≤ k := by exact_mod_cast not_lt.mp hk2
        have : (p : ℤ) * 2 ≤ p * k := by nlinarith [Int.natCast_nonneg p]
        omega
      have hc : coeff k (D a b) = 0 := (PowerSeries.X_pow_dvd_iff.mp (hD a b)) k hk2
      simp [h, hc]
    · simp [h]
  simp [hz]

/-- **Entries of the period-sum defect are divisible by `t²`.** -/
theorem defect_entries_dvd {r : ℕ} (PF PH : SkewGluing.Profile (r + 1))
    (hS : PF.schur = PH.schur) {p : ℕ} (hp : 0 < p) (hspan : 2 * p ≤ Prof.span PF + 1)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
    (a i : Fin p) :
    (X : LambdaField⟦X⟧) ^ 2 ∣
      (((cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
        (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û)) a i) := by
  set Δ := ((cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
    (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û)) with hΔ
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  have h := period_sum_schur_inputs PF PH hS hp hspan S₁ S₂ S₃ S₄ hU (i : ℕ) (n := j * p + a)
    (by have := a.2; have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at this; omega)
  rw [← cycApply_add, ← cycApply_add, ← cycApply_sub] at h
  have hv := congrFun (phaseVec_cycApply Δ (X ^ (i : ℕ))) a
  have hX : phaseVec p (X ^ (i : ℕ) : LambdaField⟦X⟧) = fun l => if l = i then 1 else 0 := by
    funext l; exact phase_X_pow i l
  rw [hX] at hv
  have hj' : coeff j (phase p (cycApply Δ (X ^ (i : ℕ))) a) =
      coeff (j * p + a) (cycApply Δ (X ^ (i : ℕ))) := coeff_phase _ _ _
  simp only [phaseVec] at hv
  rw [hv] at hj'
  have hmv : (Δ *ᵥ fun l => if l = i then (1 : LambdaField⟦X⟧) else 0) a = Δ a i := by
    simp [Matrix.mulVec, dotProduct]
  rw [hmv] at hj'
  rw [hj', h]

/-- **The Fourier entries of the period-sum defect have order at least `p + 1`** (`eq:skew`, the
common-sum error). -/
theorem defect_transform_order {r : ℕ} (PF PH : SkewGluing.Profile (r + 1))
    (hS : PF.schur = PH.schur) {p : ℕ} (hp : 0 < p) (hspan : 2 * p ≤ Prof.span PF + 1)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
    {L : Type*} [Field L] [Algebra LambdaField L] {ζ : L} (i j : ℕ) {e : ℤ}
    (he : e < (p : ℤ) + 1) :
    tCoeff p ζ (fun a b =>
      ((cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
        (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û)) a b) i j e = 0 :=
  tCoeff_eq_zero_of_dvd _ (fun a b => defect_entries_dvd PF PH hS hp hspan S₁ S₂ S₃ S₄ hU a b)
    i j he

end SkewRestorationClock.Domino
