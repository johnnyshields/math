-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/SeriesQuotient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/SeriesQuotient.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/SeriesQuotient.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Limits
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Quotients of power series in `z` with Laurent-series coefficients

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `eq:first-response`) and section "The complete scalar
and its second channel" (`sec:response`, `lem:boolean`), the passage from the expansion of the
numerator `x_R` to that of `T_R = x_R / l`.

`SmallPS s f` says every coefficient of the power series `f` in `z` is `O(ν^{-s})`.  If
`l = l_∞ + O(ν⁻¹)` with `l(0) = l_∞(0) = 1` and `x = ν⁻¹ N + O(ν⁻²)` then
`x / l = ν⁻¹ N / l_∞ + O(ν⁻²)`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries HahnSeries

/-- Every `z`-coefficient is `O(ν^{-s})`. -/
def SmallPS (s : ℤ) (f : PowerSeries (HahnSeries ℤ LamK)) : Prop :=
  ∀ k, Small s (PowerSeries.coeff k f)

theorem SmallPS.add {s : ℤ} {f g : PowerSeries (HahnSeries ℤ LamK)} (hf : SmallPS s f)
    (hg : SmallPS s g) : SmallPS s (f + g) := fun k => by
  rw [map_add]; exact (hf k).add (hg k)

theorem SmallPS.neg {s : ℤ} {f : PowerSeries (HahnSeries ℤ LamK)} (hf : SmallPS s f) :
    SmallPS s (-f) := fun k => by rw [map_neg]; exact (hf k).neg

theorem SmallPS.sub {s : ℤ} {f g : PowerSeries (HahnSeries ℤ LamK)} (hf : SmallPS s f)
    (hg : SmallPS s g) : SmallPS s (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem SmallPS.mono {s s' : ℤ} {f : PowerSeries (HahnSeries ℤ LamK)} (hf : SmallPS s f)
    (h : s' ≤ s) : SmallPS s' f := fun k => (hf k).mono h

theorem SmallPS.mul {a b : ℤ} {f g : PowerSeries (HahnSeries ℤ LamK)} (hf : SmallPS a f)
    (hg : SmallPS b g) : SmallPS (a + b) (f * g) := fun k => by
  rw [PowerSeries.coeff_mul]
  exact Small.sum _ fun p _ => (hf p.1).mul (hg p.2)

theorem smallPS_map (s : ℤ) (f : PowerSeries LamK) :
    SmallPS 0 (PowerSeries.map cK f) := fun k => by
  rw [PowerSeries.coeff_map]; exact small_const _

/-- A series `T` with `T * l = x`, `l(0) = 1` and `l` and `x` of order `s`... : `T` inherits the
order of `x` when `l` is `O(1)` coefficientwise. -/
theorem SmallPS.quot_order {s : ℤ} {l T x : PowerSeries (HahnSeries ℤ LamK)}
    (hl0 : PowerSeries.constantCoeff l = 1) (hl : SmallPS 0 l) (hx : SmallPS s x)
    (hT : T * l = x) : SmallPS s T := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h := congrArg (PowerSeries.coeff k) hT
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ] at h
    have hc0 : PowerSeries.coeff 0 l = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hl0
    simp only [Nat.sub_self, hc0, mul_one] at h
    have : PowerSeries.coeff k T = PowerSeries.coeff k x
        - ∑ a ∈ Finset.range k, PowerSeries.coeff a T * PowerSeries.coeff (k - a) l := by
      rw [← h]; ring
    rw [this]
    refine (hx k).sub (Small.sum _ fun a ha => ?_)
    have := (ih a (Finset.mem_range.mp ha)).mul (hl (k - a))
    simpa using this

theorem hT1_aux {s : ℤ} {l T x : PowerSeries (HahnSeries ℤ LamK)}
    (hl0 : PowerSeries.constantCoeff l = 1) (hl : SmallPS 0 l) (hx : SmallPS s x)
    (hT : T * l = x) : SmallPS s T := SmallPS.quot_order hl0 hl hx hT

/-- **First-order quotient.**  If `l = l_∞ + O(ν⁻¹)` with `l(0) = l_∞(0) = 1`,
`x = ν⁻¹ N + O(ν⁻²)`, and `T * l = x`, then `T = ν⁻¹ N / l_∞ + O(ν⁻²)`. -/
theorem first_order_quotient {l T x : PowerSeries (HahnSeries ℤ LamK)}
    {lInf N : PowerSeries LamK}
    (hl0 : PowerSeries.constantCoeff l = 1) (hlInf0 : PowerSeries.constantCoeff lInf = 1)
    (hl : SmallPS 1 (l - PowerSeries.map cK lInf))
    (hx : SmallPS 2 (x - PowerSeries.C tinv * PowerSeries.map cK N)) (hT : T * l = x) :
    SmallPS 2 (T - PowerSeries.C tinv * PowerSeries.map cK (N * lInf⁻¹)) := by
  have hlInfne : PowerSeries.constantCoeff lInf ≠ 0 := by rw [hlInf0]; exact one_ne_zero
  have hinv : lInf * lInf⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hlInfne
  set M : PowerSeries (HahnSeries ℤ LamK) := PowerSeries.map cK lInf with hM
  set Mi : PowerSeries (HahnSeries ℤ LamK) := PowerSeries.map cK lInf⁻¹ with hMi
  have hMMi : M * Mi = 1 := by
    rw [hM, hMi, ← map_mul, hinv, map_one]
  have hcC : SmallPS 1 (PowerSeries.C tinv) := fun k => by
    rw [PowerSeries.coeff_C]
    split_ifs
    · exact small_tinv
    · exact Small.zero 1
  have hcC1 : SmallPS 1 (PowerSeries.C (tinv : HahnSeries ℤ LamK)) := hcC
  have hxN : SmallPS 1 (PowerSeries.C tinv * PowerSeries.map cK N) := by
    simpa using hcC1.mul (smallPS_map 0 N)
  have hx1 : SmallPS 1 x := by
    have : x = (x - PowerSeries.C tinv * PowerSeries.map cK N)
        + PowerSeries.C tinv * PowerSeries.map cK N := by ring
    rw [this]; exact (hx.mono (by norm_num)).add hxN
  have hlbd : SmallPS 0 l := by
    have : l = (l - M) + M := by ring
    rw [this]; exact (hl.mono (by norm_num)).add (smallPS_map 0 lInf)
  have hT1 : SmallPS 1 T := hT1_aux hl0 hlbd hx1 hT
  -- `M * T = x - (l - M) * T`
  have hMT : M * T = x - (l - M) * T := by
    have : M * T = l * T - (l - M) * T := by ring
    rw [this, mul_comm l T, hT]
  have hD : SmallPS 2 ((l - M) * T) := by simpa using hl.mul hT1
  have hMT2 : SmallPS 2 (M * T - PowerSeries.C tinv * PowerSeries.map cK N) := by
    rw [hMT]
    have : x - (l - M) * T - PowerSeries.C tinv * PowerSeries.map cK N
        = (x - PowerSeries.C tinv * PowerSeries.map cK N) - (l - M) * T := by ring
    rw [this]; exact hx.sub hD
  have e : T - PowerSeries.C tinv * PowerSeries.map cK (N * lInf⁻¹)
      = Mi * (M * T - PowerSeries.C tinv * PowerSeries.map cK N) := by
    have hNi : PowerSeries.map cK (N * lInf⁻¹) = PowerSeries.map cK N * Mi := by
      rw [map_mul]
    rw [hNi]
    calc T - PowerSeries.C tinv * (PowerSeries.map cK N * Mi)
        = (M * Mi) * T - PowerSeries.C tinv * (PowerSeries.map cK N * Mi) := by rw [hMMi, one_mul]
      _ = _ := by ring
  rw [e]
  simpa using (smallPS_map 0 lInf⁻¹).mul hMT2

end SkewRibbonPeriod.Response
