-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Limits.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Limits.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Limits.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.CapBridge

/-!
# Limits at `ν = ∞` and the first coefficient

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`) and section "Endpoint poles and outward boundary defects"
(`sec:poles`, `lem:first-response`), the notions "`x → a` as `ν → ∞`" and `[ν^{-1}]_∞ x`.

`Tends x a` says `x - a` is `O(ν⁻¹)`; `firstCoeff x` is the coefficient of `ν⁻¹`.  A power series
in `z` over the Laurent series tends coefficientwise.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open HahnSeries

/-- `x → a` as `ν → ∞`, for a constant `a`. -/
def Tends (x : HahnSeries ℤ LamK) (a : LamK) : Prop := Small 1 (x - cK a)

/-- The coefficient of `ν⁻¹` (`[ν^{-1}]_∞`). -/
def firstCoeff (x : HahnSeries ℤ LamK) : LamK := x.coeff 1

theorem Tends.add {x y : HahnSeries ℤ LamK} {a b : LamK} (hx : Tends x a) (hy : Tends y b) :
    Tends (x + y) (a + b) := by
  unfold Tends at *
  have := hx.add hy
  simpa [map_add, add_sub_add_comm] using this

theorem Tends.neg {x : HahnSeries ℤ LamK} {a : LamK} (hx : Tends x a) : Tends (-x) (-a) := by
  unfold Tends at *
  have := hx.neg
  have e : -x - cK (-a) = -(x - cK a) := by rw [map_neg]; ring
  rw [e]; exact this

theorem Tends.of_small {x : HahnSeries ℤ LamK} (hx : Small 1 x) : Tends x 0 := by
  unfold Tends; simpa using hx

theorem tends_const (a : LamK) : Tends (cK a) a := by
  unfold Tends; simpa using Small.zero 1

theorem Tends.mul {x y : HahnSeries ℤ LamK} {a b : LamK} (hx : Tends x a) (hy : Tends y b) :
    Tends (x * y) (a * b) := by
  unfold Tends at *
  have e : x * y - cK (a * b) = (x - cK a) * y + cK a * (y - cK b) := by
    rw [map_mul]; ring
  rw [e]
  have h1 : Small 1 ((x - cK a) * y) := by
    have hy0 : Small 0 y := by
      have : y = (y - cK b) + cK b := by ring
      rw [this]; exact (hy.mono (by norm_num)).add (small_const b)
    simpa using hx.mul hy0
  have h2 : Small 1 (cK a * (y - cK b)) := by simpa using (small_const a).mul hy
  exact h1.add h2

/-- A first-order expansion `x = ν⁻¹ b + O(ν⁻²)` gives limit `0` and first coefficient `b`. -/
theorem firstCoeff_of_expansion {x : HahnSeries ℤ LamK} {b : LamK}
    (h : Small 2 (x - tinv * cK b)) : Tends x 0 ∧ firstCoeff x = b := by
  have hs : Small 1 (tinv * cK b : HahnSeries ℤ LamK) := by
    simpa using small_tinv.mul (small_const b)
  have hx : Small 1 x := by
    have : x = (x - tinv * cK b) + tinv * cK b := by ring
    rw [this]; exact (h.mono (by norm_num)).add hs
  refine ⟨Tends.of_small hx, ?_⟩
  unfold firstCoeff
  have := h 1 (by norm_num)
  rw [coeff_sub] at this
  have e : (tinv * cK b : HahnSeries ℤ LamK).coeff 1 = b := by
    unfold tinv
    change ((HahnSeries.single (1:ℤ) (1:LamK)) * HahnSeries.C b).coeff 1 = b
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single]
    simp
  rw [e] at this
  exact sub_eq_zero.mp this

end SkewRibbonPeriod.Response
