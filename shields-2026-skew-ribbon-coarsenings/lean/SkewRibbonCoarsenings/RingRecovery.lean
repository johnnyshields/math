/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCoarsenings.RingRecognition
import SkewRibbonCoarsenings.Recovery

/-!
# Two-factor cancellation over an arbitrary coefficient ring

Formalizes `shields-2026-skew-ribbon-coarsenings.tex`, section `sec:recovery`
(`thm:recovery`, `eq:two-factor-cancel`, the paragraph on a ring `A` as in `cor:modular-budget`).

For prescribed factor weights `m` (outer) and `n` (inner), the product `α ∘ β` has the inventory
equality over `A` tested at the budget `H(mn)`, and the outer and inner factors at `H(m)` and
`H(n)`.  The equivalence is proved by recognition (`ring_recognition`) turning each of the three
ring equalities into an integral one, followed by the integral two-factor cancellation
(`two_factor_cancel_iff`) and the congruence `eq:congruence`.  No rational recovery operator is
defined on ring-valued polynomials, and `n · 1_A` is never inverted.  Sorry-free.
-/

namespace SkewRibbonCoarsenings

/-- `eq:two-factor-cancel` over a commutative unital ring `A` with `2 ≠ 0`, for a budget `H` as in
`prop:budget`: the three inventory equalities over `A` — product `α ∘ β` against `α' ∘ β'` through
`H(mn)`, outer through `H(m)`, inner through `H(n)` — satisfy `product ↔ outer ∧ inner`.  No
invertibility of `n · 1_A` is required. -/
theorem two_factor_cancel_ring {H : ℕ → ℕ} (hH : MonotoneDvd H) (hc : BudgetCovers H)
    {A : Type*} [CommRing A] (h2 : (2 : A) ≠ 0) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {Ao Ao' E E' : Finset ℕ} (hAo : IsCutSet m Ao) (hAo' : IsCutSet m Ao')
    (hE : IsCutSet n E) (hE' : IsCutSet n E') :
    truncLTA A (H (m * n) + 1) (ringImage A (G (m * n) (compCuts m Ao n E))) =
        truncLTA A (H (m * n) + 1) (ringImage A (G (m * n) (compCuts m Ao' n E'))) ↔
      (truncLTA A (H m + 1) (ringImage A (G m Ao)) =
          truncLTA A (H m + 1) (ringImage A (G m Ao')) ∧
        truncLTA A (H n + 1) (ringImage A (G n E)) =
          truncLTA A (H n + 1) (ringImage A (G n E'))) := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  have hP : IsCutSet (m * n) (compCuts m Ao n E) := compCuts_isCutSet hn hAo hE
  have hP' : IsCutSet (m * n) (compCuts m Ao' n E') := compCuts_isCutSet hn hAo' hE'
  rw [ring_recognition hH hc h2 hmn hP hP', ring_recognition hH hc h2 hm hAo hAo',
    ring_recognition hH hc h2 hn hE hE']
  exact two_factor_cancel_iff hm hn hAo hAo' hE hE'
    (fun h1 h2 => congruence localAlternativeOmega hm hn hAo hAo' hE hE' h1 h2)

/-- `eq:two-factor-cancel` over `A`, tested on the complete images `(G)_A`:
`(G_{α∘β})_A = (G_{α'∘β'})_A ↔ (G_α)_A = (G_{α'})_A ∧ (G_β)_A = (G_{β'})_A`. -/
theorem two_factor_cancel_ring_full {A : Type*} [CommRing A] (h2 : (2 : A) ≠ 0) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {Ao Ao' E E' : Finset ℕ} (hAo : IsCutSet m Ao)
    (hAo' : IsCutSet m Ao') (hE : IsCutSet n E) (hE' : IsCutSet n E') :
    ringImage A (G (m * n) (compCuts m Ao n E)) = ringImage A (G (m * n) (compCuts m Ao' n E')) ↔
      (ringImage A (G m Ao) = ringImage A (G m Ao') ∧
        ringImage A (G n E) = ringImage A (G n E')) := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  have hP : IsCutSet (m * n) (compCuts m Ao n E) := compCuts_isCutSet hn hAo hE
  have hP' : IsCutSet (m * n) (compCuts m Ao' n E') := compCuts_isCutSet hn hAo' hE'
  rw [ring_recognition_full monotoneDvd_arithBound budgetCovers_arithBound h2 hmn hP hP',
    ring_recognition_full monotoneDvd_arithBound budgetCovers_arithBound h2 hm hAo hAo',
    ring_recognition_full monotoneDvd_arithBound budgetCovers_arithBound h2 hn hE hE']
  exact two_factor_cancel_iff hm hn hAo hAo' hE hE'
    (fun h1 h2 => congruence localAlternativeOmega hm hn hAo hAo' hE hE' h1 h2)

end SkewRibbonCoarsenings
