/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/JointInterface.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.FixedCost
import SkewRestorationClock.Domino.LiftHorizonS4
import SkewRestorationClock.Domino.CeilTop

/-!
# `lem:joint-transfer`: the descent and the blue reading

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:transfer-bound`, `eq:triple`).  "Descend from \(U\); the inequalities
persist at greater reaches."

* `JointStep`: the statement at one reach `T`: if the four individual lists have period `d_*`
  outside the simultaneous `g`-ends at every reach above `T`, they have it at `T`.  It is the
  content of the proof of `lem:joint-transfer` (the tests of `S` and `B₀`).
* `lemJointTransfer_of_step`: `LemJointTransfer` from `JointStep`.  Above `U` all levels vanish;
  below, descending induction on `U - T`.
* `blue_equation`: "For `B₀` use `eq:triple` at `τ = -h - T`": for `i + j + l ≡ w + h + T (mod p)`,
  `∑_{a ≤ b - T} 𝒴(Z_{a-h}, (B₀)_{-T-a}) = 0` when one of `i, j, l` is at most `p + w + 1 + h + T`.

Sorry-free; `JointStep` is a named input.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **The per-reach step of `lem:joint-transfer`.** -/
def JointStep : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ g L : ℕ, q ∣ g → g ∣ dStar (redMat S₁ S₂ S₃) h q →
        (L : ℤ) ≤ (p : ℤ) + w + 1 + h →
        (∀ a : ℕ, a ≤ L → RegularLevel g w (redMat S₁ S₂ S₃) ((a : ℤ) - h)) →
        ∀ T : ℤ, 1 - (dStar (redMat S₁ S₂ S₃) h q : ℤ) ≤ T →
          max (indU S₁ S₂ S₃ S₄ : ℤ) (max ((h + x : ℕ) : ℤ) (2 * g - 1)) ≤ L + T →
          (∀ M ∈ fourOps S₁ S₂ S₃ S₄, ∀ T' : ℤ, T < T' →
            PeriodOutsideSim g (dStar (redMat S₁ S₂ S₃) h q) w M (-T')) →
          ∀ M ∈ fourOps S₁ S₂ S₃ S₄,
            PeriodOutsideSim g (dStar (redMat S₁ S₂ S₃) h q) w M (-T)

/-- **`lem:joint-transfer` from the per-reach step**, by descent from `U`. -/
theorem lemJointTransfer_of_step (hS : JointStep) : LemJointTransfer := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx g L hqg hgd hL hreg T hT hLT
  have hp : 0 < p := by have := ctx.setting.shift.hp; omega
  have hzero : ∀ T' : ℤ, (indU S₁ S₂ S₃ S₄ : ℤ) < T' → ∀ M ∈ fourOps S₁ S₂ S₃ S₄,
      PeriodOutsideSim g (dStar (redMat S₁ S₂ S₃) h q) w M (-T') := by
    intro T' hT' M hM i _
    have hT0 : T' = ((T'.toNat : ℕ) : ℤ) := by omega
    have h0 : ∀ n : ℕ, sLevel M (-T') n = 0 := fun n => by
      rw [hT0, sLevel_eq_sZ hp]
      exact Lv_zero_of_indU hp S₁ S₂ S₃ S₄ hM (t := T'.toNat) (by omega) n
    rw [h0, h0]
  have key : ∀ n : ℕ, ∀ T : ℤ, (indU S₁ S₂ S₃ S₄ : ℤ) - T = n →
      1 - (dStar (redMat S₁ S₂ S₃) h q : ℤ) ≤ T →
      max (indU S₁ S₂ S₃ S₄ : ℤ) (max ((h + x : ℕ) : ℤ) (2 * g - 1)) ≤ L + T →
      ∀ M ∈ fourOps S₁ S₂ S₃ S₄, PeriodOutsideSim g (dStar (redMat S₁ S₂ S₃) h q) w M (-T) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hn hT hLT
      refine hS p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx g L hqg hgd hL hreg T hT hLT ?_
      intro M hM T' hTT'
      by_cases hu : (indU S₁ S₂ S₃ S₄ : ℤ) < T'
      · exact hzero T' hu M hM
      · exact ih ((indU S₁ S₂ S₃ S₄ : ℤ) - T').toNat (by omega) T' (by omega) (by omega)
          (by omega) M hM
  by_cases hu : (indU S₁ S₂ S₃ S₄ : ℤ) < T
  · exact fun M hM => hzero T hu M hM
  · exact key ((indU S₁ S₂ S₃ S₄ : ℤ) - T).toNat T (by omega) hT hLT

/-- **The blue equation** (`eq:triple` at `τ = -h - T`): the coefficient identity for the lists
`Z_{a-h}` and `(B₀)_{-T-a}`, `0 ≤ a ≤ b - T`. -/
theorem blue_equation (hThm : ThmPitch) {p r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (T : ℤ) (i j l : ℕ)
    (hijl : (i : ℤ) + j + l ≡ (w : ℤ) + h + T [ZMOD p])
    (hTb : b - T ≤ (p : ℤ) + w + 1 + h) (hT : -T ≤ (p : ℤ) + w + 1)
    (hlow : (i : ℤ) ≤ p + w + 1 + h + T ∨ (j : ℤ) ≤ p + w + 1 + h + T ∨
      (l : ℤ) ≤ p + w + 1 + h + T) :
    ∑ v ∈ Finset.Icc (-(h : ℤ)) (-(h : ℤ) - T + b),
      ysym (sLevel (redMat S₁ S₂ S₃) v) (sLevel (blueMat S₁ S₂ S₄) (-(h : ℤ) - T - v)) i j l = 0 := by
  refine ctx.triple hThm (-(h : ℤ) - T) i j l ?_ (by omega) (by omega) ?_
  · have : (w : ℤ) - (-(h : ℤ) - T) = (w : ℤ) + h + T := by ring
    rw [this]; exact hijl
  · omega

end SkewRestorationClock.Domino
