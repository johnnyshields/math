-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Poles/ScalarSign.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Poles/ScalarSign.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Poles/ScalarSign.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.ShiftedGradient
import SkewRibbonPeriod.Poles.CapLedger

/-!
# One strict sign in the whole shifted sum

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, `thm:scalar-synchronization`, the closing sign argument of each of its three
cases), on the whole identities `eq:whole-shift` and `eq:shifted-gradient`.

Fix a specialization `ev : Λ →+* ℝ` and a reference sign `ε = ±1`.

* `ordinary_shift_vanish`: if the ordinary clock `λ = r_* - τ` annihilates `s_S` and every
  weighted summand `(x - q - r_*) 𝓡_x`, `(τ - y) 𝓒_y` has `ε ev(·) ≤ 0`, then every summand vanishes
  under `ev`; in particular a shift with `ev 𝓡_x ≠ 0` has weight zero.
* `row_hall_vanish`, `col_hall_vanish`: if the Hall operator annihilates `s_S` and every row
  (resp. column) replacement has `ε ev(·) ≥ 0`, then every row (resp. column) replacement vanishes
  under `ev`.

These are the steps "every nonzero weighted summand has the same strict sign; its observed zero
permits no such summand" (ordinary) and "the zero sum has no nonzero row shift" (mixed).  The sign
of each summand is the content of `tab:cap-signs` (`CapLedger`), `eq:private-weights` and
`lem:shift-sign`, consumed here as the hypotheses.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset SkewGluing

variable {k : ℕ} (ξ ζ : Fin k → ℤ) {q : ℕ} (ev : SkewGluing.Lambda →+* ℝ) {ε : ℝ}

theorem each_zero_of_signed_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hε : ε = 1 ∨ ε = -1)
    (h : ∀ i ∈ s, ε * f i ≤ 0) (h0 : ∑ i ∈ s, f i = 0) : ∀ i ∈ s, f i = 0 := by
  have hsum : ∑ i ∈ s, ε * f i = 0 := by rw [← mul_sum, h0, mul_zero]
  have hz := (sum_eq_zero_iff_of_nonpos h).mp hsum
  intro i hi
  have := hz i hi
  rcases hε with rfl | rfl <;> linarith

/-- **Ordinary case.**  A vanishing ordinary clock with every weighted summand of one weak sign
has every summand zero under the specialization. -/
theorem ordinary_shift_vanish (hq : 0 < q) (rStar τ : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h0 : clockDer q ((rStar - τ : ℤ) : ℚ) (jtMatrix ξ ζ).det = 0)
    (hR : ∀ r, ε * ev (((ξ r - q - rStar : ℤ) : SkewGluing.Lambda) * rowShift ξ ζ q r) ≤ 0)
    (hC : ∀ c, ε * ev (((τ - ζ c : ℤ) : SkewGluing.Lambda) * colShift ξ ζ q c) ≤ 0) :
    (∀ r, ev (((ξ r - q - rStar : ℤ) : SkewGluing.Lambda) * rowShift ξ ζ q r) = 0) ∧
      ∀ c, ev (((τ - ζ c : ℤ) : SkewGluing.Lambda) * colShift ξ ζ q c) = 0 := by
  rw [clockDer_det ξ ζ q hq] at h0
  have h1 := congrArg ev h0
  rw [map_add, map_sum, map_sum, map_zero] at h1
  let f : Fin k ⊕ Fin k → ℝ := fun
    | .inl r => ev (((ξ r - q - rStar : ℤ) : SkewGluing.Lambda) * rowShift ξ ζ q r)
    | .inr c => ev (((τ - ζ c : ℤ) : SkewGluing.Lambda) * colShift ξ ζ q c)
  have hs : ∑ i, f i = 0 := by rw [Fintype.sum_sum_type]; exact h1
  have hz := each_zero_of_signed_sum univ f hε
    (fun i _ => by rcases i with r | c; exacts [hR r, hC c]) hs
  exact ⟨fun r => hz (.inl r) (mem_univ _), fun c => hz (.inr c) (mem_univ _)⟩

/-- A shift that survives the specialization has weight zero. -/
theorem weight_zero_of_ev_ne {w : ℤ} {R : SkewGluing.Lambda}
    (h : ev ((w : SkewGluing.Lambda) * R) = 0) (hR : ev R ≠ 0) : w = 0 := by
  rw [map_mul, map_intCast] at h
  exact_mod_cast (mul_eq_zero.mp h).resolve_right hR

/-- **Mixed case, row Hall sum.**  A vanishing Hall derivative with every row replacement of one
weak sign has every row replacement zero under the specialization. -/
theorem row_hall_vanish (hq : 0 < q) (hε : ε = 1 ∨ ε = -1)
    (h0 : hallDer q (jtMatrix ξ ζ).det = 0) (hR : ∀ r, 0 ≤ ε * ev (rowShift ξ ζ q r)) :
    ∀ r, ev (rowShift ξ ζ q r) = 0 := by
  rw [hallDer_det_eq_sum_rowShift ξ ζ q hq] at h0
  have h1 := congrArg ev h0
  rw [map_sum, map_zero] at h1
  have hneg : ε = 1 ∨ ε = -1 → (-ε) = 1 ∨ (-ε) = -1 := by
    rintro (rfl | rfl) <;> norm_num
  have hz := each_zero_of_signed_sum (ε := -ε) univ (fun r => ev (rowShift ξ ζ q r)) (hneg hε)
    (fun r _ => by have := hR r; linarith) h1
  exact fun r => hz r (mem_univ r)

/-- **Mixed case, column Hall sum.** -/
theorem col_hall_vanish (hq : 0 < q) (hε : ε = 1 ∨ ε = -1)
    (h0 : hallDer q (jtMatrix ξ ζ).det = 0) (hC : ∀ c, 0 ≤ ε * ev (colShift ξ ζ q c)) :
    ∀ c, ev (colShift ξ ζ q c) = 0 := by
  rw [hallDer_det_eq_sum_colShift ξ ζ q hq] at h0
  have h1 := congrArg ev h0
  rw [map_sum, map_zero] at h1
  have hneg : ε = 1 ∨ ε = -1 → (-ε) = 1 ∨ (-ε) = -1 := by
    rintro (rfl | rfl) <;> norm_num
  have hz := each_zero_of_signed_sum (ε := -ε) univ (fun c => ev (colShift ξ ζ q c)) (hneg hε)
    (fun c _ => by have := hC c; linarith) h1
  exact fun c => hz c (mem_univ c)

end SkewRibbonPeriod.Response
