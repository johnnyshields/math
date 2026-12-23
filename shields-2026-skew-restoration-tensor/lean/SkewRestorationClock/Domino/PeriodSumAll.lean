/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PeriodSumAll.lean (neutral strip)
import SkewRestorationClock.Domino.PeriodSumWrapper

/-!
# `P 1` and the input `1` in `lem:period-sum`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, proof of `lem:period-sum`: "`P1` is zero or one according as the restored seat is on
the input or output, and `P² = P`").

`cycProj_one_in`: for the input-seat signal `û = z^s - L 𝓗 z^s`, `P 1 = 0`;
`cycProj_one_out`: for the output-seat signal `û = L e_r`, `P 1 = 1`.  Hence for a strip and its
turn of opposite seat kinds `P 1 + P' 1 = 1`, and `eq:period-sum` holds on the input `1` too
(`period_sum_schur_all`): modulo `t²` on every input `z^k`, `k ≥ 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix

variable {K : Type*} [Field K] {p : ℕ}

theorem phaseMat_cycProj_one {L : Matrix (Fin p) (Fin p) K⟦X⟧} {H û : K⟦X⟧} :
    cycProj L H û *ᵥ phaseVec p 1 =
      phaseMat p û⁻¹ *ᵥ (L *ᵥ (phaseMat p H *ᵥ phaseVec p û)) := by
  unfold cycProj
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 2
  rw [← phaseVec_mul, ← phaseVec_mul, mul_one]

/-- **`P 1 = 0` for an input seat.** -/
theorem cycProj_one_in {L : Matrix (Fin p) (Fin p) K⟦X⟧} {C I : Finset (Fin p)} {H : K⟦X⟧}
    (hL : IsPaddedInverse (phaseMat p H) L C I) (s : Fin p) :
    cycProj L H (cycSig L H s) *ᵥ phaseVec p 1 = 0 := by
  rw [phaseMat_cycProj_one]
  have h : L *ᵥ (phaseMat p H *ᵥ phaseVec p (cycSig L H s)) = 0 := by
    rw [phaseVec_cycSig, Matrix.mulVec_sub, Matrix.mulVec_sub]
    have hLML := hL.mul_mul_self
    have : L *ᵥ (phaseMat p H *ᵥ (L *ᵥ (phaseMat p H *ᵥ
        phaseVec p (X ^ (s : ℕ) : K⟦X⟧)))) =
        L *ᵥ (phaseMat p H *ᵥ phaseVec p (X ^ (s : ℕ) : K⟦X⟧)) := by
      simp only [Matrix.mulVec_mulVec]
      rw [show L * (phaseMat p H * (L * phaseMat p H)) = L * phaseMat p H by
        calc L * (phaseMat p H * (L * phaseMat p H)) = (L * phaseMat p H * L) * phaseMat p H := by
              simp only [Matrix.mul_assoc]
          _ = L * phaseMat p H := by rw [hLML]]
    rw [this, sub_self]
  rw [h, Matrix.mulVec_zero]

/-- **`P 1 = 1` for an output seat.** -/
theorem cycProj_one_out {L : Matrix (Fin p) (Fin p) K⟦X⟧} {C I : Finset (Fin p)} {H : K⟦X⟧}
    (hL : IsPaddedInverse (phaseMat p H) L C I) (r : Fin p)
    (hc : constantCoeff (cycSigOut L r) ≠ 0) :
    cycProj L H (cycSigOut L r) *ᵥ phaseVec p 1 = phaseVec p 1 := by
  rw [phaseMat_cycProj_one]
  have h : L *ᵥ (phaseMat p H *ᵥ phaseVec p (cycSigOut L r)) = phaseVec p (cycSigOut L r) := by
    rw [phaseVec_cycSigOut]
    simp only [Matrix.mulVec_mulVec]
    rw [show L * (phaseMat p H * L) = L by
      calc L * (phaseMat p H * L) = L * phaseMat p H * L := by simp only [Matrix.mul_assoc]
        _ = L := hL.mul_mul_self]
  rw [h, ← phaseVec_mul, PowerSeries.inv_mul_cancel _ hc]

theorem ofPhases_zero : ofPhases p (0 : Fin p → K⟦X⟧) = 0 := by
  ext d
  simp [ofPhases]

theorem ofPhases_add (v w : Fin p → K⟦X⟧) : ofPhases p (v + w) = ofPhases p v + ofPhases p w := by
  ext d
  simp [ofPhases]
  split_ifs <;> simp

/-- Whether a strip restores its seat on the input side. -/
def AnyStrip.isInp {H : K⟦X⟧} : AnyStrip K p H → Bool
  | .inp _ => true
  | .out _ => false

/-- **`P 1` by seat kind.** -/
theorem AnyStrip.cycApply_one (hp : 0 < p) {H : K⟦X⟧} (S : AnyStrip K p H) :
    cycApply (cycProj S.L H S.û) 1 = if S.isInp then 0 else 1 := by
  unfold cycApply
  cases S with
  | inp S =>
    simp only [AnyStrip.isInp, ite_true, AnyStrip.L, AnyStrip.û]
    exact (congrArg (ofPhases p) (cycProj_one_in S.hL S.s)).trans ofPhases_zero
  | out S =>
    simp only [AnyStrip.isInp, Bool.false_eq_true, ↓reduceIte, AnyStrip.L, AnyStrip.û]
    exact (congrArg (ofPhases p) (cycProj_one_out S.hL S.r (DominoStripOut.û_const_ne hp S))).trans
      (ofPhases_phaseVec hp 1)

/-- **`P 1 + P' 1 = 1` for a strip and its turn of opposite seat kinds.** -/
theorem AnyStrip.cycApply_one_add (hp : 0 < p) {H : K⟦X⟧} (S S' : AnyStrip K p H)
    (h : S.isInp ≠ S'.isInp) :
    cycApply (cycProj S.L H S.û) 1 + cycApply (cycProj S'.L H S'.û) 1 = 1 := by
  rw [S.cycApply_one hp, S'.cycApply_one hp]
  cases hS : S.isInp <;> cases hS' : S'.isInp <;> simp_all

/-- **`lem:period-sum` on every input, for strips whose turns have the opposite seat kind.**  The
identity `(P₁ + P₂) z^k = (P₃ + P₄) z^k` modulo `t²` holds also for `k = 0`: `P 1 + P' 1 = 1` for
each of the two pairs. -/
theorem period_sum_schur_all {r : ℕ} (PF PH : SkewGluing.Profile (r + 1))
    (hS : PF.schur = PH.schur) {p : ℕ} (hp : 0 < p) (hspan : 2 * p ≤ Prof.span PF + 1)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
    (hk12 : S₁.isInp ≠ S₂.isInp) (hk34 : S₃.isInp ≠ S₄.isInp)
    (k : ℕ) {n : ℕ} (hn : n < 2 * p) :
    coeff n ((cycApply (cycProj S₁.L jtSeries S₁.û) (X ^ k) +
        cycApply (cycProj S₂.L jtSeries S₂.û) (X ^ k)) -
      (cycApply (cycProj S₃.L jtSeries S₃.û) (X ^ k) +
        cycApply (cycProj S₄.L jtSeries S₄.û) (X ^ k))) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, S₁.cycApply_one_add hp S₂ hk12, S₃.cycApply_one_add hp S₄ hk34, sub_self]
    simp
  · exact period_sum_schur_any PF PH hS hp hspan S₁ S₂ S₃ S₄ hU hk hn

theorem phaseVec_injective (hp : 0 < p) : Function.Injective (phaseVec p : K⟦X⟧ → Fin p → K⟦X⟧) :=
  fun a b h => by rw [← ofPhases_phaseVec hp a, ← ofPhases_phaseVec hp b, h]

/-- **`t`-linearity of the cyclic projection.**  `P (z^p f) = z^p (P f)`. -/
theorem cycApply_X_pow_mul (hp : 0 < p) (P : Matrix (Fin p) (Fin p) K⟦X⟧) (f : K⟦X⟧) :
    cycApply P (X ^ p * f) = X ^ p * cycApply P f := by
  apply phaseVec_injective hp
  have h1 : phaseVec p (X ^ p * f : K⟦X⟧) = (X : K⟦X⟧) • phaseVec p f := by
    funext i; simp only [phaseVec, Pi.smul_apply, smul_eq_mul]; exact phase_X_pow_mul _ i.2
  have h2 : phaseVec p (X ^ p * cycApply P f : K⟦X⟧) = (X : K⟦X⟧) • phaseVec p (cycApply P f) := by
    funext i; simp only [phaseVec, Pi.smul_apply, smul_eq_mul]; exact phase_X_pow_mul _ i.2
  rw [h2, phaseVec_cycApply, h1, phaseVec_cycApply, Matrix.mulVec_smul]

theorem cycApply_X_pow_eq (hp : 0 < p) (P : Matrix (Fin p) (Fin p) K⟦X⟧) :
    cycApply P (X ^ p) = X ^ p * cycApply P 1 := by
  simpa using cycApply_X_pow_mul hp P 1

/-- **`lem:period-sum` on every input, without any assumption on the seat kinds.**  Modulo `t²`,
`(P₁ + P₂) z^k = (P₃ + P₄) z^k` for all `k ≥ 0`: for `k = 0` the coefficients below `p` come from
`k = p` and `t`-linearity (`z^p = t`), and the others vanish since each `P 1` is the scalar
`0` or `1` (`AnyStrip.cycApply_one`). -/
theorem period_sum_schur_inputs {r : ℕ} (PF PH : SkewGluing.Profile (r + 1))
    (hS : PF.schur = PH.schur) {p : ℕ} (hp : 0 < p) (hspan : 2 * p ≤ Prof.span PF + 1)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
    (k : ℕ) {n : ℕ} (hn : n < 2 * p) :
    coeff n ((cycApply (cycProj S₁.L jtSeries S₁.û) (X ^ k) +
        cycApply (cycProj S₂.L jtSeries S₂.û) (X ^ k)) -
      (cycApply (cycProj S₃.L jtSeries S₃.û) (X ^ k) +
        cycApply (cycProj S₄.L jtSeries S₄.û) (X ^ k))) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero]
    set Δ1 := (cycApply (cycProj S₁.L jtSeries S₁.û) 1 + cycApply (cycProj S₂.L jtSeries S₂.û) 1) -
      (cycApply (cycProj S₃.L jtSeries S₃.û) 1 + cycApply (cycProj S₄.L jtSeries S₄.û) 1) with hΔ
    by_cases hnp : n < p
    · have h := period_sum_schur_any PF PH hS hp hspan S₁ S₂ S₃ S₄ hU (k := p) hp (n := n + p)
        (by omega)
      rw [cycApply_X_pow_eq hp, cycApply_X_pow_eq hp, cycApply_X_pow_eq hp,
        cycApply_X_pow_eq hp] at h
      have h' : coeff (n + p) (X ^ p * Δ1 : LambdaField⟦X⟧) = 0 := by
        rw [hΔ]; simpa [mul_add, mul_sub] using h
      rw [coeff_X_pow_mul] at h'
      exact h'
    · rw [hΔ, S₁.cycApply_one hp, S₂.cycApply_one hp, S₃.cycApply_one hp, S₄.cycApply_one hp]
      have hn0 : n ≠ 0 := by omega
      cases S₁.isInp <;> cases S₂.isInp <;> cases S₃.isInp <;> cases S₄.isInp <;>
        simp [coeff_one, hn0]
  · exact period_sum_schur_any PF PH hS hp hspan S₁ S₂ S₃ S₄ hU hk hn

end SkewRestorationClock.Domino
