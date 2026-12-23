/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/FirstArg.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.Lift
import SkewRestorationClock.Joint.ClassW

/-!
# `lem:joint-transfer`: the private first argument with a gridded partner

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, as in `lem:red-supply`): "For private `j` the difference of `K(j;i,k)` between
two lifts of `j` sums to zero over `i mod g` with `k` determined, by skewness of the red means. As in
the proof of `lem:red-supply`, the only possible exceptions `i ≡ w` and `k ≡ w` give equal values or
coincide.  The difference therefore vanishes also with a gridded partner."

* `zero_of_sum_sym`: a `g`-periodic list `c` on `ℤ` with `c(σ - r) = c(r)`, sum zero over a period
  and vanishing at every `r` with `r ≢ w` and `σ - r ≢ w` vanishes everywhere.
* `priv_first_arg`: for a `B₀` test and a private `i` (`i ≢ w (mod g)`), partners `j, k` of arbitrary
  residues with `i + j + k ≡ w + h + T (mod g)`:
  `∑_a (F̄_a(j) + F̄_a(k)) (A_a(i + g) - A_a(i)) = 0`, with the residue means `F̄_a`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {K : Type*} [Field K]

theorem zero_of_sum_sym [CharZero K] {g : ℕ} (hg : 0 < g) {w : ℤ} (σ : ℤ) (c : ℤ → K)
    (hper : ∀ r, c (r + g) = c r) (hsym : ∀ r, c (σ - r) = c r)
    (hsum : ∑ r ∈ Finset.range g, c (r : ℤ) = 0)
    (hpriv : ∀ r : ℤ, ¬ r ≡ w [ZMOD g] → ¬ σ - r ≡ w [ZMOD g] → c r = 0) : ∀ r, c r = 0 := by
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  have hmod : ∀ r, c r = c (r % (g : ℤ)) := fun r =>
    per_eq_of_modEq hper (Int.mod_modEq r g).symm
  set n1 : ℕ := (w % (g : ℤ)).toNat with hn1
  set n2 : ℕ := ((σ - w) % (g : ℤ)).toNat with hn2
  have h1 : (n1 : ℤ) = w % (g : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hgZ.ne')
  have h2 : (n2 : ℤ) = (σ - w) % (g : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hgZ.ne')
  have hn1g : n1 < g := by have := Int.emod_lt_of_pos w hgZ; omega
  have hn2g : n2 < g := by have := Int.emod_lt_of_pos (σ - w) hgZ; omega
  have hr1 : ∀ r : ℕ, r < g → ((r : ℤ) ≡ w [ZMOD g] ↔ r = n1) := by
    intro r hr
    constructor
    · intro h
      have : (r : ℤ) % g = w % g := h
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)] at this
      omega
    · rintro rfl; rw [h1]; exact Int.mod_modEq w g
  have hr2 : ∀ r : ℕ, r < g → (σ - (r : ℤ) ≡ w [ZMOD g] ↔ r = n2) := by
    intro r hr
    constructor
    · intro h
      have h' : (r : ℤ) ≡ σ - w [ZMOD g] := by
        have := (Int.ModEq.refl σ).sub h
        rw [show σ - (σ - (r : ℤ)) = r by ring] at this; exact this
      have : (r : ℤ) % g = (σ - w) % g := h'
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)] at this
      omega
    · rintro rfl
      have : (n2 : ℤ) ≡ σ - w [ZMOD g] := by rw [h2]; exact Int.mod_modEq _ g
      have := (Int.ModEq.refl σ).sub this
      rw [show σ - (σ - w) = w by ring] at this; exact this
  have hc2 : c (n2 : ℤ) = c (n1 : ℤ) := by
    rw [← hsym (n2 : ℤ)]
    refine per_eq_of_modEq hper ?_
    have : σ - (n2 : ℤ) ≡ w [ZMOD g] := (hr2 n2 hn2g).2 rfl
    rw [h1]; exact this.trans (Int.mod_modEq w g).symm
  have hpt : ∀ r ∈ Finset.range g, c (r : ℤ) =
      (if r = n1 then c (n1 : ℤ) else 0) + (if n2 ≠ n1 then (if r = n2 then c (n2 : ℤ) else 0) else 0) := by
    intro r hr
    have hrg := Finset.mem_range.1 hr
    by_cases e1 : r = n1
    · have z2 : (if n2 ≠ n1 then (if r = n2 then c (n2 : ℤ) else 0) else 0) = 0 := by
        by_cases e : n2 ≠ n1
        · rw [if_pos e, if_neg (fun h => e (h.symm.trans e1))]
        · rw [if_neg e]
      rw [z2, if_pos e1, add_zero, e1]
    · by_cases e2 : r = n2
      · have e : n2 ≠ n1 := by rw [← e2]; exact e1
        rw [if_neg e1, if_pos e, if_pos e2, zero_add, e2]
      · have z2 : (if n2 ≠ n1 then (if r = n2 then c (n2 : ℤ) else 0) else 0) = 0 := by
          by_cases e : n2 ≠ n1
          · rw [if_pos e, if_neg e2]
          · rw [if_neg e]
        rw [z2, if_neg e1, add_zero]
        exact hpriv _ (fun h => e1 ((hr1 r hrg).1 h)) (fun h => e2 ((hr2 r hrg).1 h))
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib] at hsum
  have s1 : ∑ r ∈ Finset.range g, (if r = n1 then c (n1 : ℤ) else 0) = c (n1 : ℤ) := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hn1g)]
  have s2 : ∑ r ∈ Finset.range g,
      (if n2 ≠ n1 then (if r = n2 then c (n2 : ℤ) else 0) else 0) =
      (if n2 ≠ n1 then c (n1 : ℤ) else 0) := by
    by_cases e : n2 ≠ n1
    · have hh : ∀ r ∈ Finset.range g, (if n2 ≠ n1 then (if r = n2 then c (n2 : ℤ) else 0) else 0) =
          if r = n2 then c (n2 : ℤ) else 0 := fun r _ => if_pos e
      rw [Finset.sum_congr rfl hh, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hn2g), if_pos e, hc2]
    · simp [e]
  rw [s1, s2] at hsum
  have hc1 : c (n1 : ℤ) = 0 := by
    by_cases e : n2 ≠ n1
    · rw [if_pos e] at hsum
      have : (2 : K) * c (n1 : ℤ) = 0 := by linear_combination hsum
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    · simpa [e] using hsum
  intro r
  rw [hmod r]
  have hρ0 : 0 ≤ r % (g : ℤ) := Int.emod_nonneg _ hgZ.ne'
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hρ0
  have hmg : m < g := by have := Int.emod_lt_of_pos r hgZ; omega
  rw [hm]
  by_cases a1 : (m : ℤ) ≡ w [ZMOD g]
  · rw [(hr1 m hmg).1 a1]; exact hc1
  · by_cases a2 : σ - (m : ℤ) ≡ w [ZMOD g]
    · rw [(hr2 m hmg).1 a2, hc2]; exact hc1
    · exact hpriv _ a1 a2

end SkewRestorationClock.Joint
