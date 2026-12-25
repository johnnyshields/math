/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Elementary steps of the displaced end comparisons

Self-contained steps used inside `subsec:grown-past`, `subsec:single-older` and
`subsec:grown-rejoin`.  Each takes the facts about the words that the paper's argument has at that
point as hypotheses.  None of the results of those subsections is proved here.
-/

namespace SkewExistenceAyb.Shifted

open Finset
open scoped Nat

/-- **Graded gauges from `eq:filter-conjugation`** (`subsec:grown-rejoin`).  `T j l` is the entry
of the child at `(B + i + j, B + i + c + l)` and `S j l` the parent entry at
`(i + j - l, i + c)`.  The gridded terms before the last one agree (`translate`), and at an offset
off `b` the last term has zero translated value (`last_zero`) and a nonzero initial one
(`last_ne`).  Then the gauge `ν` has no offset off `b` through `c`. -/
theorem graded_of_filter {K : Type*} [CommRing K] [NoZeroDivisors K] {b c : ℕ} {ν : ℕ → K}
    {T S : ℕ → ℕ → K}
    (filter : ∀ j, 0 < j → j ≤ c → ∑ l ∈ range (j + 1), ν l * (T j l - S j l) = 0)
    (translate : ∀ j l, j ≤ c → ¬b ∣ j → l < j → b ∣ l → T j l = S j l)
    (last_zero : ∀ j, j ≤ c → ¬b ∣ j → T j j = 0)
    (last_ne : ∀ j, j ≤ c → ¬b ∣ j → S j j ≠ 0) :
    ∀ j, j ≤ c → ¬b ∣ j → ν j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro jc off
    have j0 : 0 < j := Nat.pos_of_ne_zero fun e => off (e ▸ dvd_zero b)
    have rest : ∑ l ∈ range j, ν l * (T j l - S j l) = 0 := by
      refine sum_eq_zero fun l hl => ?_
      have lj := mem_range.1 hl
      by_cases bl : b ∣ l
      · rw [translate j l jc off lj bl, sub_self, mul_zero]
      · rw [ih l lj (by omega) bl, zero_mul]
    have h := filter j j0 jc
    rw [sum_range_succ, rest, zero_add, last_zero j jc off, zero_sub, mul_neg, neg_eq_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (last_ne j jc off)

/-- **The cancellation in `eq:old-copy`** (`subsec:single-older`): with the input
`U = S - χ ∂_c S` of `eq:old-whole-input`, the derivative of `U` over `S`, with the border term
`(∂χ / χ) (1 - U / S)`, no longer contains the derivative of `χ`. -/
theorem old_copy_cancel {K : Type*} [Field K] (dJ dc : Derivation ℤ K K) {S χ U : K}
    (hS : S ≠ 0) (hχ : χ ≠ 0) (hU : U = S - χ * dc S) :
    dJ U / S + dJ χ / χ * (1 - U / S) = (dJ S - χ * dJ (dc S)) / S := by
  subst hU
  rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- **The exceptional progression at the link** (`subsec:single-older`): for `T < g` with
`T ≡ g (mod h)` and a nonzero start residue `u`, the start `x = b - h + u` is private and
`(x, x + T)` lies inside the leaf of width `b + g`, strictly beyond offset `g`. -/
theorem link_progression {b g h T u : ℕ} (hb : h ∣ b) (gb : g < b) (Tg : T < g)
    (res : T ≡ g [MOD h]) (u0 : 0 < u) (uh : u < h) :
    0 < b - h + u ∧ b - h + u < b ∧ g < b - h + u + T ∧ b - h + u + T < b + g ∧
      b - h + u ≡ u [MOD h] := by
  have h0 : 0 < h := by omega
  have d : h ∣ g - T := (Nat.modEq_iff_dvd' Tg.le).1 res
  have hle : h ≤ g - T := Nat.le_of_dvd (by omega) d
  have hbb : h ≤ b := Nat.le_of_dvd (by omega) hb
  have gap : g - T ≤ b - h := by
    have d' : h ∣ b - (g - T) := Nat.dvd_sub hb d
    have := Nat.le_of_dvd (by omega) d'
    omega
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  have : b - h + u = u + (b - h) := by omega
  rw [this]
  have z : b - h ≡ 0 [MOD h] := Nat.modEq_zero_iff_dvd.2 (Nat.dvd_sub hb dvd_rfl)
  simpa using Nat.ModEq.add_left u z

/-- **The delayed tests stay above the cutoff** (`subsec:grown-past`): at a source `D ∣ s`, a
reach `T` on the phase of `c` above `T₀ = c - s` is at least `T₀ + D`, so the shorter tests
`T - j`, `j < D`, stay strictly above `T₀`. -/
theorem delayed_reach {c s D T : ℕ} (sc : s ≤ c) (Ds : D ∣ s) (phase : T ≡ c [MOD D])
    (above : c - s < T) : c - s + D ≤ T ∧ ∀ j < D, c - s < T - j := by
  have m : c - s ≡ T [MOD D] := by
    have h1 : c - s ≡ c - s + s [MOD D] := by
      simpa using (Nat.ModEq.add_left (c - s) (Nat.modEq_zero_iff_dvd.2 Ds)).symm
    rw [Nat.sub_add_cancel sc] at h1
    exact h1.trans phase.symm
  have d : D ∣ T - (c - s) := (Nat.modEq_iff_dvd' above.le).1 m
  have := Nat.le_of_dvd (by omega) d
  exact ⟨by omega, fun j hj => by omega⟩

/-- A witness for `graded_of_filter` with a nonzero gauge offset on `b`. -/
example : ∃ (ν : ℕ → ℚ) (T S : ℕ → ℕ → ℚ),
    (∀ j, 0 < j → j ≤ 2 → ∑ l ∈ range (j + 1), ν l * (T j l - S j l) = 0) ∧
    (∀ j l, j ≤ 2 → ¬2 ∣ j → l < j → 2 ∣ l → T j l = S j l) ∧
    (∀ j, j ≤ 2 → ¬2 ∣ j → T j j = 0) ∧ (∀ j, j ≤ 2 → ¬2 ∣ j → S j j ≠ 0) ∧ ν 2 ≠ 0 := by
  refine ⟨fun l => if l = 1 then 0 else 1, fun j l => if l = j ∧ j = 1 then 0 else 1,
    fun _ _ => 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro j j0 j2
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    all_goals norm_num [sum_range_succ]
  · intro j l j2 off lj _
    have : ¬(l = j ∧ j = 1) := by omega
    simp [this]
  · intro j j2 off
    have : j = 1 := by omega
    simp [this]
  · intro j _ _
    exact one_ne_zero
  · norm_num

end SkewExistenceAyb.Shifted
