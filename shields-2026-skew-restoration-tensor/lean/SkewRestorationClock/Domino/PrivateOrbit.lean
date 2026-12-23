/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateOrbit.lean (dependency closure of the cell admission)
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs

/-!
# The orbit argument of the closing proof

"The omitted positions `0, ..., v_* - 1, d - 1` have distinct residues modulo `m`. Each `r`-orbit
modulo `d` misses at most one increment, which its cyclic sum restores."

`orbit_extend`: let `q` have period `d` on the inputs `j` with `g ∤ j + U` and let `r` be a multiple
of `m ∣ d` and of `g ∣ d`, with `U < m`.  If `q (j + r) = q j` for the private `j` with
`j + U + 2 ≤ d`, then it holds for every private `j`.

Sorry-free; no dependence on the rest of the development.
-/

namespace SkewRestorationClock.Domino

open Finset

variable {F : Type*} [Field F] [CharZero F]

theorem orbit_extend (q : ℕ → F) {g d r m U : ℕ} (hgd : g ∣ d) (hgr : g ∣ r) (hm : m ∣ d)
    (hmr : m ∣ r) (hU : U < m) (hd : 0 < d)
    (hper : ∀ j, ¬ g ∣ j + U → q (j + d) = q j)
    (hknown : ∀ j, j + U + 2 ≤ d → ¬ g ∣ j + U → q (j + r) = q j) :
    ∀ j, ¬ g ∣ j + U → q (j + r) = q j := by
  -- divisibility by `g` of `j + U` is unchanged by adding multiples of `d` or `r`
  have hdvd_d : ∀ j k, (g ∣ j + U ↔ g ∣ (j + d * k) + U) := by
    intro j k
    rw [show j + d * k + U = (j + U) + d * k by ring]
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hgd k)).symm
  have hdvd_r : ∀ j k, (g ∣ j + U ↔ g ∣ (j + r * k) + U) := by
    intro j k
    rw [show j + r * k + U = (j + U) + r * k by ring]
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hgr k)).symm
  have hiter : ∀ k j, ¬ g ∣ j + U → q (j + d * k) = q j := by
    intro k
    induction k with
    | zero => intro j _; simp
    | succ k ih =>
      intro j hj
      rw [show j + d * (k + 1) = (j + d * k) + d by ring,
        hper _ (fun h => hj ((hdvd_d j k).2 h)), ih j hj]
  have hmod : ∀ j, ¬ g ∣ j + U → ¬ g ∣ (j % d) + U := by
    intro j hj h
    apply hj
    have h1 := (hdvd_d (j % d) (j / d)).1 h
    rwa [show j % d + d * (j / d) = j from Nat.mod_add_div j d] at h1
  intro j hj
  have hj0 := hmod j hj
  have hjeq : j = j % d + d * (j / d) := (Nat.mod_add_div j d).symm
  have hjr : ¬ g ∣ (j % d + r) + U := by
    intro h
    apply hj0
    have := (hdvd_r (j % d) 1).2 (by simpa [mul_one, add_assoc] using h)
    exact this
  have e1 : q j = q (j % d) := by
    conv_lhs => rw [hjeq]
    exact hiter _ _ hj0
  have e2 : q (j + r) = q (j % d + r) := by
    have : j + r = (j % d + r) + d * (j / d) := by
      have := Nat.mod_add_div j d
      linarith
    rw [this]
    exact hiter _ _ hjr
  rw [e1, e2]
  set j0 := j % d with hj0def
  have hj0d : j0 < d := Nat.mod_lt _ hd
  by_cases hknownj : j0 + U + 2 ≤ d
  · exact hknown j0 hknownj hj0
  -- the orbit of `j0`
  set D : ℕ → F := fun j => q (j + r) - q j with hD
  have hDper : ∀ j, ¬ g ∣ j + U → D (j + d) = D j := by
    intro j hj
    simp only [hD]
    have hjr' : ¬ g ∣ (j + r) + U := fun h => hj ((hdvd_r j 1).2 (by simpa [mul_one, add_assoc] using h))
    have h1 : q (j + d + r) = q (j + r) := by
      rw [show j + d + r = (j + r) + d by ring]
      exact hper _ hjr'
    rw [h1, hper j hj]
  have hDiter : ∀ k j, ¬ g ∣ j + U → D (j + d * k) = D j := by
    intro k
    induction k with
    | zero => intro j _; simp
    | succ k ih =>
      intro j hj
      rw [show j + d * (k + 1) = (j + d * k) + d by ring,
        hDper _ (fun h => hj ((hdvd_d j k).2 h)), ih j hj]
  have hsum : ∑ a ∈ range d, D (j0 + a * r) = 0 := by
    have h := Finset.sum_range_sub (fun a => q (j0 + a * r)) d
    have h2 : q (j0 + d * r) = q j0 := hiter r j0 hj0
    simp only [zero_mul, add_zero] at h
    rw [h2, sub_self] at h
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hD]
    rw [show j0 + (a + 1) * r = j0 + a * r + r by ring]
  have hterm : ∀ a ∈ range d, D (j0 + a * r) = if (j0 + a * r) % d = j0 then D j0 else 0 := by
    intro a _
    have hpa : ¬ g ∣ (j0 + a * r) + U := fun h =>
      hj0 ((hdvd_r j0 a).2 (by rwa [mul_comm] at h))
    have hpu : ¬ g ∣ ((j0 + a * r) % d) + U := hmod _ hpa
    have hDu : D (j0 + a * r) = D ((j0 + a * r) % d) := by
      conv_lhs => rw [← Nat.mod_add_div (j0 + a * r) d]
      exact hDiter _ _ hpu
    rw [hDu]
    split_ifs with h
    · rw [h]
    · -- the other residues are known
      have hu : ((j0 + a * r) % d) + U + 2 ≤ d := by
        by_contra hcon
        have hcon := not_le.1 hcon
        apply h
        have hud : (j0 + a * r) % d < d := Nat.mod_lt _ hd
        have hq := Nat.mod_add_div (j0 + a * r) d
        obtain ⟨c1, hc1⟩ := hm
        obtain ⟨c2, hc2⟩ := hmr
        have hx : (((j0 + a * r) % d : ℕ) : ℤ) - j0 =
            m * ((a : ℤ) * c2 - (((j0 + a * r) / d : ℕ) : ℤ) * c1) := by
          have h3 : (((j0 + a * r) % d : ℕ) : ℤ) + d * (((j0 + a * r) / d : ℕ) : ℤ) =
              j0 + a * r := by exact_mod_cast hq
          have h4 : (d : ℤ) = m * c1 := by exact_mod_cast hc1
          have h5 : (r : ℤ) = m * c2 := by exact_mod_cast hc2
          rw [h4, h5] at h3
          linear_combination h3
        have hdvd : (m : ℤ) ∣ (((j0 + a * r) % d : ℕ) : ℤ) - j0 := ⟨_, hx⟩
        have hbd : |(((j0 + a * r) % d : ℕ) : ℤ) - j0| < m := by
          rw [abs_lt]
          constructor <;> omega
        have hz := Int.eq_zero_of_abs_lt_dvd hdvd hbd
        omega
      have := hknown _ hu hpu
      simp only [hD]
      rw [this, sub_self]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
    add_zero, nsmul_eq_mul] at hsum
  have hcard : 0 < (Finset.filter (fun a => (j0 + a * r) % d = j0) (range d)).card :=
    Finset.card_pos.2 ⟨0, by simp [hj0d, Nat.mod_eq_of_lt, hd]⟩
  have hDj0 : D j0 = 0 := by
    rcases mul_eq_zero.1 hsum with h | h
    · exact absurd (by exact_mod_cast h) hcard.ne'
    · exact h
  simpa [hD, sub_eq_zero] using hDj0

end SkewRestorationClock.Domino
