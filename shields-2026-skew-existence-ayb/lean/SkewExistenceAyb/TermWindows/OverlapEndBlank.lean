/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapPulseBase

/-!
# The end of the padded interval at `H < t`

The sentence "For `i + p > n` the two reflected arguments lie in the end blanks" of
`subsec:later-measure`.  Here `B^β = tabX X n H s`, `β = γ - δ = s - H`, `K = n - β = n + δ - γ`,
and the genuine padded interval is `[-e, K + e]`, which runs past `n` when `δ - γ + e > 0`.

For `n < i + p ≤ K + e` the reflected start `w = K - p - i` lies in `[-e, δ - γ)`.  There `B^β_w`
has a negative second exponent and `w` is off both classes `H` and `-β`, so the regular step at `w`
gives `B^β_{w+p} = 0`, and the reflection about `K` reads this as `B^β_i = 0`.  No value is used at
the axes `-β` and `n`.

* `Cycle.end_zero` : `B^β_{i+p} = 0` and `B^β_i = 0`;
* `Cycle.padded_step` : the step `p` at every regular start of `[-e, K + e - p]`;
* `Cycle.padded_completion` : `Cycle.completion` on the whole of `[-e, K + e]` off the two axes;
* `end_witness` : the premises on the tables of `signed_witness`, at `K + e = n + 1`.
-/

namespace SkewExistenceAyb.TermWindows

open SkewExistenceAyb SkewExistenceAyb.Terminal

namespace Cycle

variable {K : Type*} [Field K] [CharZero K] {X Y : ℕ → ℕ → K} {n e H δ d t p L Q s γ : ℕ}
  {f : ZMod d → K} {F : ZMod L → K}

/-- **The two end readouts.**  For `n < i + p ≤ K + e` both `B^β_{i+p}` and `B^β_i` vanish.  Such a
start needs no regularity hypothesis. -/
theorem end_zero (S : Cycle X Y n e H δ d t p L f F) (hs : s = H - δ + γ) (st : s ≤ t + e)
    (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ) {i : ℤ} (i1 : (n : ℤ) < i + p)
    (i2 : i + p ≤ (n : ℤ) + δ - γ + e) :
    tabX X n H s (i + p) = 0 ∧ tabX X n H s i = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have δH := S.band.δ_le
  refine ⟨zent_neg_left X (by omega), ?_⟩
  set w : ℤ := (n : ℤ) + δ - γ - p - i with hw
  have pm : (p : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at this
  have oH : ¬(p : ℤ) ∣ w - H := fun c => by
    have := Int.eq_zero_of_abs_lt_dvd c.neg_right (by rw [abs_lt]; omega)
    omega
  have oβ : ¬(p : ℤ) ∣ w + (γ - δ) := fun c => by
    have h := pm.sub c
    rw [show (n : ℤ) - H - (w + (γ - δ)) = i + p - H by omega] at h
    have h' := h.sub pm
    rw [show i + (p : ℤ) - H - (n - H) = i + p - n by ring] at h'
    have := Int.le_of_dvd (by omega) h'
    omega
  have step := S.regular_step hs st ne E (i := w) (by omega) (by omega) (by omega) oH oβ
  have zero : tabX X n H s w = 0 := zent_neg_right X (by omega)
  have conv : ∀ y : ℤ, tabX X n δ γ y = tabX X n H s y := fun y => by
    unfold tabX
    congr 1
    omega
  have skew := S.band.Z_skew γ (w + p)
  rw [conv, conv, show (n : ℤ) + δ - γ - (w + p) = i by omega, step, zero] at skew
  exact neg_eq_zero.1 skew.symm

/-- **Every regular step on the padded interval** `-e ≤ i`, `i + p ≤ K + e`. -/
theorem padded_step (S : Cycle X Y n e H δ d t p L f F) (hs : s = H - δ + γ) (st : s ≤ t + e)
    (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ) {i : ℤ} (i0 : -(e : ℤ) ≤ i)
    (i2 : i + p ≤ (n : ℤ) + δ - γ + e) (oH : ¬(p : ℤ) ∣ i - H)
    (oβ : ¬(p : ℤ) ∣ i + (γ - δ)) : tabX X n H s (i + p) = tabX X n H s i := by
  rcases le_or_gt (i + p) n with i1 | i1
  · exact S.regular_step hs st ne E i0 i1 i2 oH oβ
  obtain ⟨a, b⟩ := S.end_zero hs st ne E i1 i2
  rw [a, b]

/-- **The completion of `B^β` on the genuine padded interval** `[-e, K + e]`, off the two axes
`-β` and `n`. -/
theorem padded_completion (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (hs : s = H - δ + γ) (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ)
    (anchor : tabX X n H s (H + Q) = tabX X n H s H) :
    ∃ B : ℤ → K, Function.Periodic B p ∧ ∀ x : ℤ, -(e : ℤ) ≤ x →
      x ≤ (n : ℤ) + δ - γ + e → x ≠ δ - γ → x ≠ n → B x = tabX X n H s x := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  obtain ⟨B, per, agree⟩ := S.completion T hs st ne E anchor
  refine ⟨B, per, fun x x0 x2 a1 a2 => ?_⟩
  rcases le_or_gt x n with x1 | x1
  · exact agree x x0 x1 x2 a1 a2
  obtain ⟨a, b⟩ := S.end_zero hs st ne E (i := x - p) (by omega) (by omega)
  rw [sub_add_cancel] at a
  rw [a, ← per.sub_eq x, agree (x - p) (by omega) (by omega) (by omega) (by omega) (by omega), b]

end Cycle

open SignedWitness in
/-- **Non-vacuity**: at `s = R = 5`, where `K + e = n + 1`, on the tables of `signed_witness`. -/
theorem end_witness : tabX X 65 5 5 (46 + (20 : ℕ)) = 0 ∧ tabX X 65 5 5 46 = 0 :=
  cycle_witness.end_zero (s := 5) (γ := 0) rfl (by omega) (by omega)
    (Cycle.base_earlier base_witness.2.1) (by omega) (by omega)

end SkewExistenceAyb.TermWindows
