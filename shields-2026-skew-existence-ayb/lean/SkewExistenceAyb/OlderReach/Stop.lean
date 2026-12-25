/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic

/-!
# The stop of the strict-cutoff induction (`subsec:empty-marker`)

`E` is the support of the second reading beyond its total `m`: the pairs `(I, J)` with
`Y'_{IJ} ≠ 0`, of cost `I + J - m`.  `K s` is the divisor `K_s` of `q` and of the indices of cost
below `s`.  The induction stops at a cutoff `s` with `K s ∣ s`.
-/

namespace SkewExistenceAyb.OlderReach

open Finset

/-- **`K_s`**: the gcd of `q` and of the indices of positive cost below `s`. -/
def stopGcd (E : Finset (ℕ × ℕ)) (q m s : ℕ) : ℕ :=
  Nat.gcd q ((E.filter fun p => m < p.1 + p.2 ∧ p.1 + p.2 < m + s).gcd
    fun p => Nat.gcd p.1 p.2)

variable {E : Finset (ℕ × ℕ)} {q m s t : ℕ}

theorem stopGcd_dvd_q : stopGcd E q m s ∣ q := Nat.gcd_dvd_left _ _

/-- The divisors decrease by divisibility. -/
theorem stopGcd_anti (h : s ≤ t) : stopGcd E q m t ∣ stopGcd E q m s := by
  refine Nat.dvd_gcd stopGcd_dvd_q (Finset.dvd_gcd fun p hp => ?_)
  rw [mem_filter] at hp
  exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (mem_filter.2 ⟨hp.1, hp.2.1, by omega⟩))

/-- A generating index is divisible by the divisor of any later cutoff. -/
theorem stopGcd_dvd_index {p : ℕ × ℕ} (hp : p ∈ E) (h0 : m < p.1 + p.2) (hs : p.1 + p.2 < m + s) :
    stopGcd E q m s ∣ p.1 ∧ stopGcd E q m s ∣ p.2 := by
  have h : stopGcd E q m s ∣ Nat.gcd p.1 p.2 :=
    (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (mem_filter.2 ⟨hp, h0, hs⟩))
  exact ⟨h.trans (Nat.gcd_dvd_left _ _), h.trans (Nat.gcd_dvd_right _ _)⟩

/-- **The stop occurs by `q`**: from any `a ≤ q` there is a first cutoff `s ∈ [a, q]` with
`K_s ∣ s`. -/
theorem exists_stop (E : Finset (ℕ × ℕ)) (m : ℕ) {a q : ℕ} (h : a ≤ q) :
    ∃ s, a ≤ s ∧ s ≤ q ∧ stopGcd E q m s ∣ s ∧ ∀ u, a ≤ u → u < s → ¬stopGcd E q m u ∣ u := by
  have ex : ∃ s, a ≤ s ∧ stopGcd E q m s ∣ s := ⟨q, h, stopGcd_dvd_q⟩
  classical
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, Nat.find_min' ex ⟨h, stopGcd_dvd_q⟩,
    (Nat.find_spec ex).2, fun u au us hu => Nat.find_min ex us ⟨au, hu⟩⟩

/-- **"Every generating cost is at most the cutoff minus its final divisor."** -/
theorem cost_le_stop (qm : q ∣ m) (stop : stopGcd E q m s ∣ s) {p : ℕ × ℕ} (hp : p ∈ E)
    (h0 : m < p.1 + p.2) (hs : p.1 + p.2 < m + s) :
    p.1 + p.2 - m + stopGcd E q m s ≤ s := by
  obtain ⟨d1, d2⟩ := stopGcd_dvd_index (q := q) hp h0 hs
  have dm : stopGcd E q m s ∣ m := stopGcd_dvd_q.trans qm
  have du : stopGcd E q m s ∣ p.1 + p.2 - m := Nat.dvd_sub (dvd_add d1 d2) dm
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub stop du)
  omega

/-- **The stopping cost exceeds `c`**: with `c = a + g`, `g < h`, if `h` divides `a` and the
divisor at a stop `s > a`, then `c < s`. -/
theorem width_lt_stop {a g h K s : ℕ} (gh : g < h) (ha : h ∣ a) (hK : h ∣ K) (stop : K ∣ s)
    (as : a < s) : a + g < s := by
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (hK.trans stop) ha)
  omega

/-- **The stop by `U + G`**: if `G` is the divisor through the cutoff `U + 1`, where `U > 0` and
`G ∣ U`, then the induction has stopped at `U + G`. -/
theorem stop_by {U : ℕ} (G0 : 0 < stopGcd E q m (U + 1)) (GU : stopGcd E q m (U + 1) ∣ U) :
    stopGcd E q m (U + stopGcd E q m (U + 1)) ∣ U + stopGcd E q m (U + 1) :=
  (stopGcd_anti (by omega)).trans (dvd_add GU dvd_rfl)

/-- A nonterminal cost past `c` stays within `G - h - 1` of `c`, when the last earlier cost `U` is
at most `a - h`. -/
theorem nonterminal_le {a g h G U s : ℕ} (hU : U + h ≤ a) (hs : s < U + G) (cs : a + g < s) :
    s - (a + g) + h + 1 ≤ G := by
  omega

/-- A nonzero instance: one pair of cost `2`, with `m = q = 8`; the first stop from `a = 3` is at
`4`. -/
example : stopGcd {(4, 6)} 8 8 3 = 2 ∧ stopGcd {(4, 6)} 8 8 4 = 2 := by decide

end SkewExistenceAyb.OlderReach
