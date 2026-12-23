/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.BalancedExclusionCap

/-!
# The exclusion for the cap log-gradient of two caps of different rank

For two caps of the same rank the unit coordinate of the cap log-gradient vanishes when the positive
coordinates do (`capLogGradient_zero_of_pos_zero`), so a greatest nonzero index `0` does not occur.
For the two caps of a mixed (c) mate, which have ranks `r` and `r + 1`, Euler's identity reads
`d_0 = rank Ca - rank Cb` when the positive coordinates vanish: the unit coordinate is `±1`, the
greatest nonzero index `0` does occur, and the exclusion at offset `0` (no drift of the diagonal of
the adjacent private differences) is a separate statement, `MixedUnitExcluded`.

* `biasLogGradient_unit_of_pos_zero`, `capLogGradient_unit_of_pos_zero`: the unit coordinate under
  vanishing positive coordinates, for any two degrees.
* `MixedUnitExcluded`: the offset-`0` exclusion of the adjacent private differences.
* `balanced_gradient_excluded_of_birth_unit`, `mixed_cap_gradient_excluded`: the exclusion at every
  greatest nonzero index, from the product birth at positive offsets and `MixedUnitExcluded` at offset
  `0`, with no equal-rank hypothesis.

Sorry-free.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **Euler's identity for arbitrary degrees.**  If the positive coordinates of the log-gradient
vanish, the unit coordinate is the difference of the degrees. -/
theorem biasLogGradient_unit_of_pos_zero {w : ℕ} {K : Type*} [Field K]
    (ev : MvPolynomial (Fin (w + 1)) ℤ →+* K) {P Q : MvPolynomial (Fin (w + 1)) ℤ} {m n : ℕ}
    (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous n) (p0 : ev P ≠ 0) (q0 : ev Q ≠ 0)
    (hunit : ev (X 0) = 1) (h : ∀ i : Fin (w + 1), i ≠ 0 → biasLogGradient ev P Q i = 0) :
    biasLogGradient ev P Q 0 = (m : K) - n := by
  have he := bias_logGradient_euler ev 1 hP hQ p0 q0
  simp only [Pi.one_apply, Nat.cast_one, one_mul] at he
  rw [Finset.sum_eq_single 0] at he
  · rw [hunit, one_mul] at he; exact he
  · intro i _ hi; rw [h i hi, mul_zero]
  · simp

/-- **The unit coordinate of the cap log-gradient of two caps of any ranks.**  When the positive
coordinates vanish, `d_0` is the difference of the ranks of the two caps. -/
theorem capLogGradient_unit_of_pos_zero {w : ℕ} (Ca Cb : OrdinaryGapBoard (rawBeforePole w))
    (h : ∀ q : Fin (w + 1), 0 < q.val → capLogGradient Ca Cb q = 0) :
    capLogGradient Ca Cb 0 =
      ((Ca.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).rank : CohField) -
        ((Cb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).rank : CohField) := by
  let A := Ca.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w)
  let B := Cb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w)
  let ev := ordinaryPhysicalBiasEval.comp (biasFixUnit w)
  have live {k : ℕ} (C : BiasBoard w k) : ev C.coherentDet ≠ 0 := by
    intro hz
    have : biasFixUnit w C.coherentDet = 0 :=
      ordinary_physical_bias_eval_injective (hz.trans ordinaryPhysicalBiasEval.map_zero.symm)
    exact C.map_fixUnit_ne_zero ℤ (by rw [this, map_zero])
  exact biasLogGradient_unit_of_pos_zero ev A.toBias.coherentDet_homogeneous
    B.toBias.coherentDet_homogeneous (live _) (live _) (by simp [ev, biasFixUnit])
    (fun i hi => h i (by
      rcases Nat.eq_zero_or_pos i.val with h0 | h0
      · exact absurd (Fin.ext h0) hi
      · exact h0))

/-- **The exclusion at offset `0`.**  If the first-row gradient `d` has greatest nonzero index `0`
(`d_0 ≠ 0`, `d_q = 0` for `q > 0`; for the cap log-gradient of caps of ranks `r`, `r + 1` this is
`d_0 = ±1`), and every adjacent private difference of the private windows of the mate is lower
triangular, then none has a nonzero diagonal entry.  This is the no-drift statement for the scalar
private units. -/
def MixedUnitExcluded {N : ℕ} (ω : MarkedInner) (D H : Diagram) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (d : Fin (ω.width + 1) → CohField) : Prop :=
  d ⟨0, by omega⟩ ≠ 0 → (∀ q (hq : q ≤ ω.width), 0 < q → d ⟨q, by omega⟩ = 0) →
    BalancedOffsetExcluded
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (ω.width + 1 + j * ω.period.toNat) (ω.period.toNat - ω.width - 1)) (span D) 0

/-- **The exclusion at the greatest nonzero index, from the product birth at positive offsets and
the exclusion at offset `0`.**  `balanced_gradient_excluded_of_birth` with the vanishing of the
unit case replaced by `MixedUnitExcluded`. -/
theorem balanced_gradient_excluded_of_birth_unit {N : ℕ} {ω : MarkedInner} {D H : Diagram}
    (hH : IsConnectedSkew H) (hNH : span H = N + 1) (d : Fin (ω.width + 1) → CohField)
    (hF : IsConnectedSkew (ω.compose D)) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hwp : (ω.width : ℤ) < ω.period)
    (hlink : ∀ B (hB : B ≤ ω.width), 0 < B → d ⟨B, by omega⟩ ≠ 0 →
      (∀ q (hq : q ≤ ω.width), B < q → d ⟨q, by omega⟩ = 0) →
      noTailConnection (oneTailOriginalRead H hH hNH false) (1 * ω.period.toNat) B 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * ω.period.toNat) B 0 =
        d ⟨B, by omega⟩)
    (hgrid : BalancedGridData ω D H hH hNH)
    (hbirth : BalancedChangingPrimeBirth ω D H hH hNH d)
    (hunit : MixedUnitExcluded ω D H hH hNH d) :
    BalancedGradientExcluded ω D H hH hNH d := by
  intro B hB hdB hab hUpper j hj i k hik
  by_cases hB0 : B = 0
  · subst hB0
    exact hunit hdB hab hUpper j hj i k hik
  by_contra hne
  have hBz : (0 : ℤ) < (B : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hB0
  have hw0 : (0 : ℤ) ≤ (ω.width : ℤ) := by positivity
  rcases hbirth hgrid hF hwhole B hB (Nat.pos_of_ne_zero hB0) hdB hab
    (hlink B hB (Nat.pos_of_ne_zero hB0) hdB hab) hUpper j hj i k hik hne with h | h
  · exact balanced_birth_side_false hF hH hwhole hNH hw0 hwp hBz h
  · exact balanced_birth_side_false (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hH)
      (by rw [cellSchur_rotate, cellSchur_rotate]; exact hwhole) (span_rotate.trans hNH) hw0 hwp hBz h

/-- **The exclusion for the cap log-gradient of two caps of any ranks.**
`balanced_cap_gradient_excluded` without the equal-rank hypothesis: the offset-`0` case is
`MixedUnitExcluded`. -/
theorem mixed_cap_gradient_excluded {N : ℕ} {ω : MarkedInner} {D H : Diagram}
    (hH : IsConnectedSkew H) (hNH : span H = N + 1)
    (hd₀ : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (hF : IsConnectedSkew (ω.compose D)) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hwp : (ω.width : ℤ) < ω.period)
    (hlink : ∀ B (hB : B ≤ ω.width), 0 < B →
      capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard ⟨B, by omega⟩ ≠ 0 →
      (∀ q (hq : q ≤ ω.width), B < q →
        capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard ⟨q, by omega⟩ = 0) →
      noTailConnection (oneTailOriginalRead H hH hNH false) (1 * ω.period.toNat) B 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * ω.period.toNat) B 0 =
        capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard ⟨B, by omega⟩)
    (hgrid : BalancedGridData ω D H hH hNH)
    (hbirth : BalancedChangingPrimeBirth ω D H hH hNH
      (fun q => capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard q))
    (hunit : MixedUnitExcluded ω D H hH hNH
      (fun q => capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard q)) :
    BalancedGradientExcluded ω D H hH hNH
      (fun q => capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard q) :=
  balanced_gradient_excluded_of_birth_unit hH hNH _ hF hwhole hwp hlink hgrid hbirth hunit

end SkewRestorationBash
