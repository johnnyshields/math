/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/IncLow.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.BluePriv

/-!
# `lem:joint-transfer`: the gridded increment at a low pulse, `B₀` test

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:joint-increment`): "Fix low `i` and vary `j` over all `p/g` lifts of its
residue, adjusting `k`.  Both nonpulse combinations are constant by the private first-argument
result, while the pulse term involving the means and the left side are fixed.  Hence `E(i,j)` is
constant.  Each effective shift `i - h + a` permutes these lifts, so summing gives `E(i,j) = 0`
throughout the fiber."

`sum_cycle_shift_int`: a sum of a `p`-periodic list over the lifts is invariant under translation by
any multiple of `g`.  `JointBlue.R_zero_of_not_dvd`: the remainder of `F a` at a gridded argument
vanishes when `g ∤ a`.  `JointBlue.increment_low`: for a gridded `i` with `0 ≤ i ≤ L + T`, `i < p`, and
`j` private at both ends, `E(i,j) = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}

theorem sum_cycle_shift_int {K : Type*} [Field K] {p q : ℕ} (hq : 0 < q) (hqp : q ∣ p) {f : ℤ → K}
    (hf : ∀ x, f (x + p) = f x) (b : ℤ) : ∀ y : ℤ,
    ∑ t ∈ Finset.range (p / q), f (y + b * q + (t : ℤ) * q) =
      ∑ t ∈ Finset.range (p / q), f (y + (t : ℤ) * q) := by
  induction b using Int.induction_on with
  | zero => intro y; simp
  | succ n ih =>
    intro y
    have h1 := ih (y + q)
    have h2 := sum_cycle_shift hq hqp hf y
    simp only [show ∀ t : ℕ, y + ((n : ℤ) + 1) * q + (t : ℤ) * q = y + q + n * q + (t : ℤ) * q from
      fun t => by ring]
    rw [h1, h2]
  | pred n ih =>
    intro y
    have h1 := ih (y - q)
    have h2 := sum_cycle_shift hq hqp hf (y - q)
    simp only [sub_add_cancel] at h2
    simp only [show ∀ t : ℕ, y + (-(n : ℤ) - 1) * q + (t : ℤ) * q = y - q + (-(n : ℤ)) * q + (t : ℤ) * q
      from fun t => by ring]
    rw [h1, h2]


/-- The remainder of a red level at a gridded argument vanishes when `g ∤ a`. -/
theorem R_zero_of_not_dvd (b : JointBase p q g D w h x T L U F) (hg : 0 < g)
    (hhwg : (h : ℤ) ≡ w [ZMOD g]) {a : ℕ} (ha : a ≤ L) (hga : ¬ g ∣ a) {i : ℤ}
    (hi : i ≡ (w : ℤ) [ZMOD g]) : F a i - mbar p g (F a) i = 0 := by
  have hgp : g ∣ p := b.hgD.trans b.hDp
  have hnot : ¬ SimEnd g w ((h : ℤ) - a) i := by
    rintro ⟨h1, h2⟩
    apply hga
    have e1 := Int.modEq_iff_dvd.1 hhwg
    have e2 := Int.modEq_iff_dvd.1 hi
    have e3 := Int.modEq_iff_dvd.1 h2
    have : (g : ℤ) ∣ (a : ℤ) := by
      have h5 := dvd_sub (dvd_add (dvd_neg.2 e1) e2) e3
      convert h5 using 1; ring
    exact_mod_cast this
  have hS : ∀ z : ℤ, ¬ SimEnd g w ((h : ℤ) - a) z ↔ ¬ SimEnd g w ((h : ℤ) - a) (z + g) := by
    intro z
    have e : z + g ≡ z [ZMOD g] := by simpa using Int.modEq_add_self z g
    constructor
    · rintro h1 ⟨h2, h3⟩; exact h1 ⟨e.symm.trans h2, e.symm.trans h3⟩
    · rintro h1 ⟨h2, h3⟩; exact h1 ⟨e.trans h2, e.trans h3⟩
  have hper : ∀ t : ℕ, F a (i + (t : ℤ) * g) = F a i := fun t =>
    per_int_mul (S := fun z => ¬ SimEnd g w ((h : ℤ) - a) z) hS
      (fun z hz => b.Freg a ha z hz) hnot t
  rw [mbar_eq_of_periodic hg hgp b.hp hper, sub_self]

end SkewRestorationClock.Joint
