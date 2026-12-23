/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedLead2.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OrderedLead1

/-!
# The four individual levels in terms of one list

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`): "Subtract the corresponding expression for `C̃`, using `C' - C̃' = -Z`" and the
common sum of `lem:lift-horizon`.

For the matrices `C = indOp S₁`, `C̃ = indOp S₃`, `C̃' = indOp S₄`, `C' = indOp S₂` of a lift
context, each level of reach `t ≥ 0`, read at any integer input, satisfies

* `Lv_ct`: `C̃_{-t} = C_{-t} - Z_{-t}`,
* `Lv_ctp`: `C̃'_{-t} = C_{-t} - (B₀)_{-t}`,
* `Lv_cp`: `C'_{-t} = C_{-t} - Z_{-t} - (B₀)_{-t}` (from `HorizonPeriodSum` read through
  `coeff_cycApply_series`).

So only the list `c = C_{-T}` is unknown at the reach `T`, `Z_{-T}` and `(B₀)_{-T}` being regular by
`lem:signed`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem Lv_ct (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries) (t y : ℤ) :
    Lv p (indOp S₃ S₁ S₂) t y = Lv p (indOp S₁ S₁ S₂) t y - Lv p (redMat S₁ S₂ S₃) t y := by
  rw [redMat_eq, Lv_sub]; ring

theorem Lv_ctp (S₁ S₂ S₄ : AnyStrip LambdaField p jtSeries) (t y : ℤ) :
    Lv p (indOp S₄ S₁ S₂) t y = Lv p (indOp S₁ S₁ S₂) t y - Lv p (blueMat S₁ S₂ S₄) t y := by
  rw [blueMat_eq, Lv_sub]; ring

/-- The levels of the common-sum matrix vanish through physical degree `2p + w`. -/
theorem sLevel_periodSum_zero (hp : 0 < p) (w : ℕ) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hPS : ∀ k n, n ≤ 2 * p + w →
      coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0)
    (y : ℕ) (n : ℕ) (hn : n ≤ 2 * p + w) :
    sLevel (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂ - indOp S₃ S₁ S₂ - indOp S₄ S₁ S₂)
      ((n : ℤ) - y) y = 0 := by
  have hE : indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂ - indOp S₃ S₁ S₂ - indOp S₄ S₁ S₂ =
      (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) *
        phaseMat p (normW S₁ S₂)⁻¹ := by
    unfold indOp
    simp only [Matrix.add_mul, Matrix.sub_mul]
  rw [hE, ← coeff_cycApply_monomial hp, cycApply_mulMat, cycApply_phaseMat hp,
    mul_comm ((normW S₁ S₂)⁻¹) (X ^ y), coeff_cycApply_series hp]
  apply Finset.sum_eq_zero
  intro m _
  rw [← coeff_cycApply_monomial hp, hPS (y + m) n hn, mul_zero]

theorem Lv_cp (hp : 0 < p) (w : ℕ) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hPS : ∀ k n, n ≤ 2 * p + w →
      coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0)
    {t : ℤ} (ht : 0 ≤ t) (y : ℤ) :
    Lv p (indOp S₂ S₁ S₂) t y =
      Lv p (indOp S₁ S₁ S₂) t y - Lv p (redMat S₁ S₂ S₃) t y - Lv p (blueMat S₁ S₂ S₄) t y := by
  have hsum : Lv p (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂ - indOp S₃ S₁ S₂ - indOp S₄ S₁ S₂) t y = 0 := by
    set i : ℕ := (y % (p : ℤ)).toNat with hi
    have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
    have hip : i < p := by
      have := Int.emod_lt_of_pos y hpZ
      have := Int.emod_nonneg y hpZ.ne'
      omega
    unfold Lv sZ
    rw [← hi]
    by_cases hti : t ≤ i
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = i - t := ⟨(i - t).toNat, by omega⟩
      have := sLevel_periodSum_zero hp w S₁ S₂ S₃ S₄ hPS i n (by omega)
      rwa [show (n : ℤ) - i = -t by omega] at this
    · exact sLevel_eq_zero_of_lt _ _ _ (by omega)
  rw [Lv_sub, Lv_sub, Lv_add, Lv_ct S₁ S₂ S₃, Lv_ctp S₁ S₂ S₄] at hsum
  linear_combination hsum

end SkewRestorationClock.Domino
