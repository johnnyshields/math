/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCapReturn

/-!
# The paired cap product of a mate at the common pole, for any chart

`mixed_first_pole_product` is `two_tail_first_pole_product` without its case and phase binders, which
the proof does not use: the inclusive original product of the four cap series
(`two_tail_original_cap_product`) holds for any source-minimal chart with empty outer interior, and
evaluating it at the pole turns the four cap centers into the four lower-field cap gauges.  It is the
paired-product hypothesis `hcap` of `live_cap_assembly` for a mixed chart.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField physInclude topQuotientOf
  properMatrixOf cornerOf schurOf_eq_cornerOf_mul_topQuotientOf rowSet colSet span)

section ProductAtPole

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low

private theorem mixed_affine_cap_eval_center (α : markedCapLowerField w) (R d : Polynomial (markedCapLowerField w)) :
    (ordinaryRawCoframe α R d).map (evalRingHom α) = R := by
  have hC : (evalRingHom α).comp (C : (markedCapLowerField w) →+* (markedCapLowerField w)[X]) =
      RingHom.id (markedCapLowerField w) := by
    apply RingHom.ext
    intro f
    exact eval_C
  have hX : (evalRingHom α) (X : (markedCapLowerField w)[X]) = α := eval_X
  simp only [ordinaryRawCoframe, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map,
    Polynomial.map_C, hC, Polynomial.map_id, hX]
  ring

private theorem mixed_center_product_matches_lower_gauges {F H : Diagram}
    (A : OneTailActualCap F w) (B : OneTailActualCap H w) (α : Low) (k : ℕ) (hk : k ≤ w) :
    PowerSeries.coeff k ((liveCapGaugeResidue α A.lowerInverse A.no_zero : PS) *
      (liveCapGaugeResidue α B.lowerInverse B.no_zero : PS)) =
      (directedMarkedCapCenter F w α * directedMarkedCapCenter H w α).coeff k := by
  rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro q hq
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  exact congrArg₂ (· * ·)
    (ordinary_one_tail_cap_gauge_residue_eq_center A α (⟨q.1, by omega⟩ : Seat))
    (ordinary_one_tail_cap_gauge_residue_eq_center B α (⟨q.2, by omega⟩ : Seat))


/-- **The paired cap product of the mate equals the source's at the pole, any chart.** -/
theorem mixed_first_pole_product {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H)
    (α : markedCapLowerField χ.ω.width)
    (A : OneTailActualCap F χ.ω.width) (B : OneTailActualCap (rotate F) χ.ω.width)
    (C' : OneTailActualCap H χ.ω.width) (D : OneTailActualCap (rotate H) χ.ω.width) :
    let w := χ.ω.width
    let g (G : Diagram) (C : OneTailActualCap G w) : PowerSeries (markedCapLowerField w) :=
      liveCapGaugeResidue α C.lowerInverse C.no_zero
    PowerSeries.trunc (w + 1) (g F A * g (rotate F) B) =
      PowerSeries.trunc (w + 1) (g H C' * g (rotate H) D) := by
  intro w g
  have hp := two_tail_original_cap_product hχ hW hI hH hs α
  dsimp only at hp
  apply Polynomial.ext
  intro k
  by_cases hk : k < w + 1
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hk, ite_eq_left hk]
    change PowerSeries.coeff k ((liveCapGaugeResidue α A.lowerInverse A.no_zero :
      PowerSeries (markedCapLowerField w)) *
        (liveCapGaugeResidue α B.lowerInverse B.no_zero : PowerSeries (markedCapLowerField w))) =
      PowerSeries.coeff k ((liveCapGaugeResidue α C'.lowerInverse C'.no_zero :
      PowerSeries (markedCapLowerField w)) *
        (liveCapGaugeResidue α D.lowerInverse D.no_zero : PowerSeries (markedCapLowerField w)))
    rw [mixed_center_product_matches_lower_gauges A B α k (Nat.lt_succ_iff.mp hk),
      mixed_center_product_matches_lower_gauges C' D α k (Nat.lt_succ_iff.mp hk)]
    have he := congrArg (Polynomial.evalRingHom α) (hp k (Nat.lt_succ_iff.mp hk))
    rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_mul,
      mixed_affine_cap_eval_center, mixed_affine_cap_eval_center, mixed_affine_cap_eval_center,
      mixed_affine_cap_eval_center] at he
    exact he
  · simp only [PowerSeries.coeff_trunc, ite_eq_right hk]

end ProductAtPole

end SkewRestorationBash
