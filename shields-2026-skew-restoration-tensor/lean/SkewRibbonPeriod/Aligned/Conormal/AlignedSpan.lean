-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/AlignedSpan.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/AlignedSpan.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/AlignedSpan.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.Compensator

/-!
# A spectator-flat polynomial has aligned span

Formalizes the span step of `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex`
(`app:aligned`): "If such a numerator had high nonpivot span `d`, then `Δ_d` would act on it
simply as `∂_{h_d}`, since every compensating pivot is higher than `d`.  Its derivative is its
nonzero proper corner, contradicting spectator-flatness.  Thus every endpoint and consecutive span
is `jq+u`."

For a pivot system and a polynomial `F` in its flat algebra (the low generators and the pivot
polynomials) whose generators are at most `d` and with `∂_{h_d} F ≠ 0`, if `d ≥ q` then `d` is a
pivot (`aligned_span`).  For the pivot system of a legal mark the pivots are `jq + u`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial

namespace PivotSystem

variable (P : PivotSystem)

/-- **Aligned span.**  A flat polynomial whose top generator `h_d`, `d ≥ q`, occurs has `d` equal
to a pivot. -/
theorem aligned_span {d : ℕ+} (hdq : P.q ≤ (d : ℕ)) {J : ℕ} {F : Lambda} (hF : F ∈ P.flatAlg J)
    (hvars : ∀ k ∈ F.vars, (k : ℕ) ≤ d) (htop : pderiv d F ≠ 0) : ∃ i, 1 ≤ i ∧ d = P.x i := by
  by_contra hno
  push_neg at hno
  have h := P.Dlt_flat hdq (fun i hi e => hno i hi e) J hF
  unfold Dlt at h
  have hsum : ∑ i ∈ Finset.Ico 1 J, P.aCoef d i * gradK (P.x i) (iota F) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h1, -⟩ := Finset.mem_Ico.mp hi
    rcases lt_or_gt_of_ne (fun e : (P.x i : ℕ) = d => hno i h1 (PNat.coe_injective e.symm))
      with hlt | hgt
    · rw [P.aCoef_eq_zero_of_lt i h1 hlt, zero_mul]
    · rw [gradK_iota, pderiv_eq_zero_of_lt (n := (d : ℕ) + 1)
        (fun k hk => by have := hvars k hk; omega) (by omega), map_zero, mul_zero]
  rw [hsum, add_zero, gradK_iota] at h
  exact htop ((map_eq_zero_iff _ (IsFractionRing.injective Lambda LamK)).mp h)

end PivotSystem

end SkewRibbonPeriod.Response
