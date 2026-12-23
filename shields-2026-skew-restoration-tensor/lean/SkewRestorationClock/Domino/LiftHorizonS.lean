/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LiftHorizonS.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SubgroupDefs
import SkewRestorationClock.Domino.LevelReading
import SkewRestorationClock.Domino.HorizonTripleOf

/-!
# `lem:lift-horizon`, restated for contexts without `eq:generate`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`): the two strip products agree through physical degree `2p + w`;
the paired projection identity and its mixed derivative act equally through that degree; the common
compensated sum `C + C' - C̃ - C̃'` vanishes at every signed degree `v ≤ p + w + 1`; `Z`, `B₀` satisfy
`eq:level-skew` there and `S = (C + C')/2` satisfies the same reflection with positive sign; and the
coefficient identity `eq:triple` holds when one representative is at most `p + w + 1 - τ` and all
contributing levels are at most `p + w + 1`.

* `LiftHorizonS`: the statement, over `ShiftContext` (no test `eq:generate`, no chosen shift).
* `compSum_level_zero`: the compensated sum vanishes through signed degree `p + w + 1`, from the
  paired projection identity through physical degree `2p + w` (the common right gauge `M_{1/W}`
  costs no degree).
* `horizonTriple_of_S`, `levelSkewHorizon_of_S`: the earlier, narrower statements (`HorizonTriple`,
  `LevelSkewHorizon`, signed degree at most `p`) follow, in a lift context.

Sorry-free; `liftHorizonS_of_pitch` (`LiftHorizonS4`) proves `LiftHorizonS` from `ThmPitch`.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- Skewness of a level matrix through signed degree `N`: `P_v(c) = -P_v(c')` when
`c + c' ≡ w - v (mod p)`. -/
def LevelSkewTo (N : ℤ) (p w : ℕ) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : Prop :=
  ∀ (v : ℤ) (c c' : ℕ), v ≤ N → (c : ℤ) + c' ≡ (w : ℤ) - v [ZMOD p] →
    sLevel P v c = - sLevel P v c'

/-- The same reflection with positive sign. -/
def LevelSymmTo (N : ℤ) (p w : ℕ) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : Prop :=
  ∀ (v : ℤ) (c c' : ℕ), v ≤ N → (c : ℤ) + c' ≡ (w : ℤ) - v [ZMOD p] →
    sLevel P v c = sLevel P v c'

/-- The common compensated sum `C + C' - C̃ - C̃'`. -/
noncomputable def compSum {p : ℕ} (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) :
    Matrix (Fin p) (Fin p) LambdaField⟦X⟧ :=
  indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂ - indOp S₃ S₁ S₂ - indOp S₄ S₁ S₂

/-- **`lem:lift-horizon`.** -/
def LiftHorizonS : Prop :=
  ∀ (p r w q h b : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ →
      (∀ n, n ≤ 2 * p + w →
        coeff n (jtSeries * (S₁.U * S₂.U)) = coeff n (jtSeries * (S₃.U * S₄.U))) ∧
      (∀ k n, n ≤ 2 * p + w →
        coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
          cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0) ∧
      (∀ (f y : LambdaField⟦X⟧) n, n ≤ 2 * p + w →
        coeff n (cycApply (motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
          (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û) f) y) = 0) ∧
      (∀ (v : ℤ) (c : ℕ), v ≤ (p : ℤ) + w + 1 → sLevel (compSum S₁ S₂ S₃ S₄) v c = 0) ∧
      LevelSkewTo ((p : ℤ) + w + 1) p w (redMat S₁ S₂ S₃) ∧
      LevelSkewTo ((p : ℤ) + w + 1) p w (blueMat S₁ S₂ S₄) ∧
      LevelSymmTo ((p : ℤ) + w + 1) p w (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) ∧
      ∀ (τ : ℤ) (i j l : ℕ), (i : ℤ) + j + l ≡ (w : ℤ) - τ [ZMOD p] →
        τ + b ≤ (p : ℤ) + w + 1 → τ + h ≤ (p : ℤ) + w + 1 →
        ((i : ℤ) ≤ p + w + 1 - τ ∨ (j : ℤ) ≤ p + w + 1 - τ ∨ (l : ℤ) ≤ p + w + 1 - τ) →
        ∑ v ∈ Finset.Icc (-(h : ℤ)) (τ + b),
          ysym (sLevel (redMat S₁ S₂ S₃) v) (sLevel (blueMat S₁ S₂ S₄) (τ - v)) i j l = 0

/-- **The compensated sum vanishes through signed degree `p + w + 1`**, from the paired projection
identity through physical degree `2p + w` on every input `z^k`. -/
theorem compSum_level_zero {p w : ℕ} (hp : 0 < p) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hPS : ∀ k n, n ≤ 2 * p + w →
      coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0)
    (v : ℤ) (c : ℕ) (hv : v ≤ (p : ℤ) + w + 1) :
    sLevel (compSum S₁ S₂ S₃ S₄) v c = 0 := by
  set A : Matrix (Fin p) (Fin p) LambdaField⟦X⟧ :=
    cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
      cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û with hA
  have hcomp : compSum S₁ S₂ S₃ S₄ = A * phaseMat p (normW S₁ S₂)⁻¹ := by
    unfold compSum indOp
    rw [hA]
    simp only [Matrix.add_mul, Matrix.sub_mul]
  unfold sLevel
  split_ifs with h0
  · rw [hcomp, cycApply_mulMat, cycApply_phaseMat hp, mul_comm, coeff_cycApply_series hp]
    apply Finset.sum_eq_zero
    intro m _
    have hlt : c % p < p := Nat.mod_lt _ hp
    rw [← coeff_cycApply_monomial hp A (c % p + m), hPS _ _ (by omega), mul_zero]
  · rfl

/-- The narrower `HorizonTriple` (levels at most `p`) follows from `LiftHorizonS`. -/
theorem horizonTriple_of_S (hS : LiftHorizonS) : HorizonTriple := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx τ i j l hijl hτb hτh hlow
  have := (hS p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx.toShift).2.2.2.2.2.2.2
  exact this τ i j l hijl (by omega) (by omega) hlow

/-- The narrower `LevelSkewHorizon` (degree at most `p`) follows from `LiftHorizonS`. -/
theorem levelSkewHorizon_of_S (hS : LiftHorizonS) : LevelSkewHorizon := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  obtain ⟨-, -, -, -, hZ, hB, -, -⟩ := hS p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx.toShift
  exact ⟨fun v c c' hv hc => hZ v c c' (by omega) hc, fun v c c' hv hc => hB v c c' (by omega) hc⟩

end SkewRestorationClock.Domino
