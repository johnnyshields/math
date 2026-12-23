-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/CutTelescope.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/CutTelescope.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/CutTelescope.lean (dependency closure of the cell admission)
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Telescoping of the physical cuts

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the subsection "Two actual strips and the connected
predecessor".

If the successive differences of the physical cuts `N_t` vanish except for a jump `+P` at `f` and a
jump `-P` at `g`, with `N_0 = 0`, then `N_t = P` exactly for `f < t ≤ g` and `N_t = 0` otherwise.
Their sum over `1 ≤ t ≤ R` is `(g - f) P`, so `m Q_0 = (g - f) P` with `m = g - f ≠ 0` gives
`Q_0 = P` over a domain of characteristic zero.

The vertex count `m = g - f = R - 1_{d₀ ∈ P₀} - 1_{d₀ ∈ Q₀'}` is the difference of the stated
`f = 1_{d₀ ∈ P₀}`, `g = R - 1_{d₀ ∈ Q₀'}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset

/-- The cuts are `P` exactly on `(f, g]` and zero elsewhere, up to `R + 1`. -/
theorem cut_eq_of_jumps {S : Type*} [AddCommGroup S] (N : ℕ → S) (P : S) {f g R : ℕ}
    (hfg : f < g) (h0 : N 0 = 0)
    (hjump : ∀ e, e ≤ R → N (e + 1) - N e = (if e = f then P else 0) - (if e = g then P else 0)) :
    ∀ t, t ≤ R + 1 → N t = if f < t ∧ t ≤ g then P else 0 := by
  intro t
  induction t with
  | zero => intro _; simp [h0]
  | succ e ih =>
    intro he
    have h1 := ih (by omega)
    have h2 := hjump e (by omega)
    have h3 : N (e + 1) = N e + ((if e = f then P else 0) - (if e = g then P else 0)) := by
      rw [← h2]; abel
    rw [h3, h1]
    by_cases hef : e = f
    · subst hef
      have : ¬ (e = g) := by omega
      simp [this, show e + 1 ≤ g from hfg]
    · by_cases heg : e = g
      · subst heg
        simp [hef, show f < e from hfg, show ¬ (e + 1 ≤ e) from by omega]
      · simp only [hef, heg, ite_false, sub_zero, add_zero]
        by_cases ha : f < e ∧ e ≤ g
        · have : f < e + 1 ∧ e + 1 ≤ g := ⟨by omega, by omega⟩
          simp [ha, this]
        · simp only [ha, ite_false]
          have : ¬ (f < e + 1 ∧ e + 1 ≤ g) := by omega
          simp only [this, ite_false]

/-- The sum of the cuts over `1 ≤ t ≤ R` is `(g - f) P`. -/
theorem sum_cuts_eq {S : Type*} [AddCommGroup S] (N : ℕ → S) (P : S) {f g R : ℕ}
    (hfg : f < g) (hgR : g ≤ R) (h0 : N 0 = 0)
    (hjump : ∀ e, e ≤ R → N (e + 1) - N e = (if e = f then P else 0) - (if e = g then P else 0)) :
    ∑ t ∈ Icc 1 R, N t = (g - f) • P := by
  have key := cut_eq_of_jumps N P hfg h0 hjump
  rw [Finset.sum_congr rfl (fun t ht => key t (by have := (Finset.mem_Icc.mp ht).2; omega))]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  congr 1
  have : (Icc 1 R).filter (fun t => f < t ∧ t ≤ g) = Ioc f g := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [this, Nat.card_Ioc]

/-- The cut integrality step: from `m Q = Σ N_t = (g - f) P` with `m = g - f ≠ 0`, `Q = P`. -/
theorem remainder_eq {S : Type*} [CommRing S] [IsDomain S] [CharZero S] (N : ℕ → S) (P Q : S)
    {f g R : ℕ} (hfg : f < g) (hgR : g ≤ R) (h0 : N 0 = 0)
    (hjump : ∀ e, e ≤ R → N (e + 1) - N e = (if e = f then P else 0) - (if e = g then P else 0))
    (hQ : ((g - f : ℕ) : S) * Q = ∑ t ∈ Icc 1 R, N t) : Q = P := by
  rw [sum_cuts_eq N P hfg hgR h0 hjump, nsmul_eq_mul] at hQ
  have hm : ((g - f : ℕ) : S) ≠ 0 := by
    exact_mod_cast (by omega : g - f ≠ 0)
  exact mul_left_cancel₀ hm hQ

/-- The vertex count `m = g - f` equals `R - 1_{d₀ ∈ P₀} - 1_{d₀ ∈ Q₀'}`, and is positive when
the two indicators do not both cut at `R = 1`. -/
theorem vertex_count (R a b : ℕ) (hR : a + b < R) :
    (R - b) - a = R - a - b ∧ 0 < (R - b) - a := by
  omega

end SkewRibbonPeriod
