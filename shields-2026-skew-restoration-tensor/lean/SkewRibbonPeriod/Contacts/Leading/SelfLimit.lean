-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/SelfLimit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/SelfLimit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/SelfLimit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Unconditional

/-!
# The cross kernel has the leading term of the self kernel

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-self-limit`), the cross-kernel half.

By the first Lagrange identity `K(E,F) - f_E` is the sum over the rows only `F` carries of the
products `L_F(z) w_E(z)`, each of order `ν^{e-1}` with `e = ε_r + ε_t`.  Hence `K(E,F)` has the same
leading term as `f_E` at order `ν^e`: `RigidSetup.crossK_hasLead` takes the leading term of the self
kernel `f_E` as a hypothesis.  The nonvanishing leading coefficient `Φ` of `f_E` itself, from the
anchor Schur complement, is not derived here.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

theorem hasLead_add_of_coeff {x T : HahnSeries ℤ ℝ} {e : ℤ} {Φ : ℝ} (hx : HasLead x e Φ)
    (hT : ∀ n < -e + 1, T.coeff n = 0) : HasLead (x + T) e Φ := by
  obtain ⟨hΦ, hord, hlc⟩ := hx
  have hx0 : x ≠ 0 := fun h => by simp [h] at hlc; exact hΦ hlc.symm
  have hcoeff : ∀ n ≤ -e, (x + T).coeff n = x.coeff n := fun n hn => by
    rw [coeff_add, hT n (by omega), add_zero]
  have hlow : ∀ n < -e, (x + T).coeff n = 0 := fun n hn => by
    rw [hcoeff n hn.le]
    exact coeff_eq_zero_of_lt_order (by omega)
  have htop : (x + T).coeff (-e) = Φ := by
    rw [hcoeff (-e) le_rfl, ← hord, ← leadingCoeff_eq, hlc]
  have hne : x + T ≠ 0 := fun h => by
    have := htop
    rw [h] at this
    simp at this
    exact hΦ this.symm
  have hle : (x + T).order ≤ -e := order_le_of_coeff_ne_zero (by rw [htop]; exact hΦ)
  have hge : -e ≤ (x + T).order := (le_order_iff_forall hne).mpr hlow
  have hord' : (x + T).order = -e := le_antisymm hle hge
  refine ⟨hΦ, hord', ?_⟩
  rw [leadingCoeff_eq, hord', htop]

variable {h : ℤ → HahnSeries ℤ ℝ} {X Y ZE ZF : Finset ℤ} {r t : ℤ}
  {RE LE RF LF : ℤ → HahnSeries ℤ ℝ} {A G : ℤ → ℝ} {εr εt : ℤ}

/-- `lem:contact-self-limit`, cross-kernel half. -/
theorem RigidSetup.crossK_hasLead (s : RigidSetup h X Y ZE ZF r t RE LE RF LF A G εr εt) {Φ : ℝ}
    (hf : HasLead (pairing h (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LE RE)
      (εr + εt) Φ) :
    HasLead (pairing h (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RE)
      (εr + εt) Φ := by
  have hK := RigidSetup.current_of_K_E s
  rw [sub_eq_iff_eq_add'] at hK
  rw [hK]
  refine hasLead_add_of_coeff hf fun n hn => ?_
  unfold currentSeries
  rw [coeff_add, coeff_sum_series, coeff_sum_series]
  have h1 : ∀ z ∈ ZF \ ZE,
      ((((fun _ => (1 : ℤ)) z : ℤ) : HahnSeries ℤ ℝ) * (LF z *
        rightImage h (RigidSetup.cols Y ZE ZF) RE z)).coeff n = 0 := by
    intro z hz
    have hL := s.leading.own_L z hz
    have hw := s.leading.abs_w z hz
    rw [coeff_intCast_mul]
    have hp : (LF z * rightImage h ((Y ∪ ZE) ∪ (Y ∪ ZF)) RE z).order =
        -(εr - 1) + -εt := by
      rw [order_mul_of_ne_zero, hL.2.1, hw.2.1]
      rw [hL.2.2, hw.2.2]
      exact mul_ne_zero (by simpa using hL.1) hw.1
    have := coeff_eq_zero_of_lt_order (x := LF z * rightImage h ((Y ∪ ZE) ∪ (Y ∪ ZF)) RE z)
      (i := n) (by rw [hp]; omega)
    simp only [this, mul_zero]
  rw [sum_congr rfl h1]
  simp

end Contacts

end SkewRibbonPeriod
