/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Charges
import SkewExistenceAyb.History.PeriodL

/-!
# `subsec:lag-row`: the period through the charged window

If the charges of the counted legs and of their mates vanish through the grades below `κ + g`,
`g` the gcd of `s` and the counted endpoints at the first counted cost `κ`, then every profile of
grade below `g` has period `g`.  With no counted pair, `g = s`.
-/

namespace SkewExistenceAyb.History

open Finset

variable {K : Type*} [Field K] [CharZero K] {s : ℕ} [NeZero s]

/-- Zero charges below `κ + t` give the period `g` of the profiles below `t`. -/
theorem window_period_below (C : ℕ → ℕ → K) (f : ℕ → ZMod s → K) (S : Finset ℕ) {R γ κ g t : ℕ}
    (hg : g = (S.gcd id).gcd s) (low : ∀ u ≤ γ, ∀ I, C u I = 0)
    (counted : ∀ I ∈ S, ∃ J ∈ S, I + J = R * s + κ ∧ C κ I ≠ 0 ∧ C κ J ≠ 0)
    (zero : ∀ I ∈ S, ∀ v < κ + t, ∀ x,
      ∑ u ∈ Ioc γ v, C u I * (f (v - u) x - f (v - u) (x + I - u)) = 0) :
    ∀ b < t, Function.Periodic (f b) (g : ZMod s) := by
  intro b bt
  set F : ℤ → K := fun x => f b (x : ZMod s) with hF
  have Fs : Function.Periodic F (s : ℤ) := fun x => by
    simp only [hF, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  have FI : ∀ I ∈ S, Function.Periodic F (I : ℤ) := by
    intro I hI
    obtain ⟨J, hJ, mates, ne, ne'⟩ := counted I hI
    have p : Function.Periodic (f b) (I : ZMod s) :=
      counted_period (fun u => C u I) (fun u => C u J) f (V := κ + t - 1) mates
        (fun u hu => low u hu I) (fun u hu => low u hu J)
        (fun v vV x => zero I hI v (by omega) x) (fun v vV x => zero J hJ v (by omega) x)
        ne ne' (by omega)
    intro x
    simp only [hF, Int.cast_add, Int.cast_natCast]
    exact p _
  have all := periodic_gcd Fs S FI
  rw [← hg] at all
  intro x
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
  have := all y
  simpa only [hF, Int.cast_add, Int.cast_natCast] using this

/-- **`eq:charged-window`.**  `S` the counted endpoints at cost `κ`, each with its mate;
`C u I` the post coefficient of the leg `I` at cost `u`. -/
theorem window_period (C : ℕ → ℕ → K) (f : ℕ → ZMod s → K) (S : Finset ℕ) {R γ κ g : ℕ}
    (hg : g = (S.gcd id).gcd s) (low : ∀ u ≤ γ, ∀ I, C u I = 0)
    (counted : ∀ I ∈ S, ∃ J ∈ S, I + J = R * s + κ ∧ C κ I ≠ 0 ∧ C κ J ≠ 0)
    (zero : ∀ I ∈ S, ∀ v < κ + g, ∀ x,
      ∑ u ∈ Ioc γ v, C u I * (f (v - u) x - f (v - u) (x + I - u)) = 0) :
    ∀ b < g, Function.Periodic (f b) (g : ZMod s) :=
  window_period_below C f S hg low counted zero

/-- **The induction through the window.**  Below `κ` a counted leg meets only posts which act by
a multiple of `s`, so its charge is zero.  At `κ + β` the private legs are settled from the
periods below `β`, so only the grid legs have to be tested, with all earlier charges zero. -/
theorem window_zero (C : ℕ → ℕ → K) (f : ℕ → ZMod s → K) (S : Finset ℕ) {R γ κ g : ℕ}
    (hg : g = (S.gcd id).gcd s) (low : ∀ u ≤ γ, ∀ I, C u I = 0)
    (counted : ∀ I ∈ S, ∃ J ∈ S, I + J = R * s + κ ∧ C κ I ≠ 0 ∧ C κ J ≠ 0)
    (before : ∀ I ∈ S, ∀ u < κ, C u I ≠ 0 → (I : ZMod s) = u)
    (private_legs : ∀ β < g, (∀ j < β, ∀ x, f j (x + g) = f j x) → ∀ I ∈ S, ¬s ∣ I → ∀ x,
      ∑ u ∈ Ioc γ (κ + β), C u I * (f (κ + β - u) x - f (κ + β - u) (x + I - u)) = 0)
    (grid_legs : ∀ β < g,
      (∀ I ∈ S, ∀ v < κ + β, ∀ x,
        ∑ u ∈ Ioc γ v, C u I * (f (v - u) x - f (v - u) (x + I - u)) = 0) →
      ∀ I ∈ S, s ∣ I → ∀ x,
        ∑ u ∈ Ioc γ (κ + β), C u I * (f (κ + β - u) x - f (κ + β - u) (x + I - u)) = 0) :
    ∀ I ∈ S, ∀ v < κ + g, ∀ x,
      ∑ u ∈ Ioc γ v, C u I * (f (v - u) x - f (v - u) (x + I - u)) = 0 := by
  have all : ∀ t ≤ g, ∀ I ∈ S, ∀ v < κ + t, ∀ x,
      ∑ u ∈ Ioc γ v, C u I * (f (v - u) x - f (v - u) (x + I - u)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _ I hI v vκ x
      refine sum_eq_zero fun u hu => ?_
      have um := mem_Ioc.1 hu
      rcases eq_or_ne (C u I) 0 with z | nz
      · rw [z, zero_mul]
      rw [before I hI u (by omega) nz, add_sub_cancel_right, sub_self, mul_zero]
    | succ t ih =>
      intro tg I hI v vt x
      have prev := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show v < (κ + t) + 1 by omega) with c | rfl
      · exact prev I hI v c x
      by_cases d : s ∣ I
      · exact grid_legs t (by omega) prev I hI d x
      · refine private_legs t (by omega) (fun j jt y => ?_) I hI d x
        exact window_period_below C f S hg low counted prev j jt y
  exact all g le_rfl

end SkewExistenceAyb.History
