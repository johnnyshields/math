/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.StripG
import SkewRestorationClock.Grid.ExpandCoeff
import SkewRestorationClock.Strip.Deriv

/-!
# The source paired input agrees with `G` below the pitch

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `eq:lifts`): "Both start no earlier than `ap`, with head `v`", for
`f° = z^{ap} b_v / (𝓗 Γ_E)`, and `lem:strip`/`eq:strict-product`: "Both ratios equal 1 below `p`".

The strip shape of the paired product of a composite `B` over the row strip `R'`,
`G_B ≡ G_{R'} (l' l)(z^p)` below `n` (`Grid.strip_G_agree`), has `(l' l)(z^p) = 1` in the degrees
below `p`.  So with `n ≥ p` the paired input `Γ_{R'} = gammaPair R'` of the row strip agrees with `G_B`
below `p` (`gammaPair_agree_below_pitch`), and, if `G` is a series agreeing with `G_B` below `p`
(the common paired product of mate and source), `𝓗 Γ_{R'} ≡ 𝓗 G` through degree `w < p`
(`mul_gammaPair_agree`): the hypothesis `hW` of `coeff_fcirc_head`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

/-- **`Γ_{R'} ≡ G_B` below the pitch.** -/
theorem gammaPair_agree_below_pitch {ω : MarkedInner} {p : ℕ} (hp : p ≠ 0) {B R' : Diagram}
    {l l' : LambdaField⟦X⟧} {n : ℕ} (hpn : p ≤ n) (hl : coeff 0 l = 1) (hl' : coeff 0 l' = 1)
    (hstrip : ∀ k, k < n → coeff k (diagU B) = coeff k (diagU R' * gridExpand p l))
    (hstrip' : ∀ k, k < n →
      coeff k (unitU (Prof.span (cellProfile B).2) (antiT (bdL B)) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile R').2) (antiT (bdL R')) jtSeries *
          gridExpand p l')) :
    ∀ k < p, coeff k (gOf (Prof.span (cellProfile B).2) jtSeries (bdL B)) =
      coeff k (gammaPair R') := by
  intro k hk
  have h := strip_G_agree hp hstrip hstrip' k (by omega)
  rw [h]
  have e : gOf (Prof.span (cellProfile R').2) jtSeries (bdL R') = gammaPair R' := rfl
  rw [e, mul_comm, coeff_expand_mul_sum hp, Nat.div_eq_of_lt hk]
  simp [coeff_mul, hl, hl']

/-- **`𝓗 Γ_{R'} ≡ 𝓗 G` through degree `w < p`.** -/
theorem mul_gammaPair_agree {ω : MarkedInner} {p : ℕ} (hp : p ≠ 0) {B R' : Diagram}
    {l l' : LambdaField⟦X⟧} {n : ℕ} (hpn : p ≤ n) (hl : coeff 0 l = 1) (hl' : coeff 0 l' = 1)
    (hstrip : ∀ k, k < n → coeff k (diagU B) = coeff k (diagU R' * gridExpand p l))
    (hstrip' : ∀ k, k < n →
      coeff k (unitU (Prof.span (cellProfile B).2) (antiT (bdL B)) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile R').2) (antiT (bdL R')) jtSeries *
          gridExpand p l'))
    {G : LambdaField⟦X⟧}
    (hG : ∀ k < p, coeff k G = coeff k (gOf (Prof.span (cellProfile B).2) jtSeries (bdL B)))
    {w : ℕ} (hw : w < p) :
    ∀ k ≤ w, coeff k (jtSeries * gammaPair R') = coeff k (jtSeries * G) := by
  intro k hk
  have h := gammaPair_agree_below_pitch (ω := ω) hp hpn hl hl' hstrip hstrip'
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [← h x.2 (by omega), hG x.2 (by omega)]

end SkewRestorationClock.Compensation
