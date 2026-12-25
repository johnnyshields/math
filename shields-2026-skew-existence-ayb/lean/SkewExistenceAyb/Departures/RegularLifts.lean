/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Constancy of the regular lifts

The setting of the argument of `subsec:two-boxes` from `eq:small-triple` to
`subsec:component-projection`, towards `prop:two-boxes`, and its statement
`RegularLiftsConstant`, which is **not proved** here.

* `RegularLifts`: the list `x` of the first exceptional grade, the leading cycle `B`, and
  `eq:small-triple` on the triples where it is used.
* `RegularLifts.difference_symm`, `RegularLifts.difference_relation`: the identities for the
  differences of consecutive lifts.
-/

namespace SkewExistenceAyb

variable {K : Type*} [Field K]

/-- The data of `eq:small-triple`.  `B` is a list on the cycle of length `L` with least period
`L`, odd about `ρ < L`; `n ≡ ρ` and `n - δ > 3L`; `x` vanishes through `δ` and from `n` on and
is skew for the total `n + δ`; and the cyclic identity holds on the triples of sum `n + δ` whose
arguments are all off `ρ` modulo `L`, or with exactly one argument equal to `ρ` and the other two
off `ρ`. -/
structure RegularLifts (L ρ δ n : ℕ) (B : ZMod L → K) (x : ℕ → K) : Prop where
  rho_lt : ρ < L
  least : ∀ p, Function.Periodic B p → p = 0
  odd : ∀ i, B (ρ - i) = -B i
  center : (n : ZMod L) = ρ
  long : 3 * L + δ < n
  zero : ∀ i, i ≤ δ ∨ n ≤ i → x i = 0
  skew : ∀ i, δ < i → i < n → x i + x (n + δ - i) = 0
  triple : ∀ i j k, i + j + k = n + δ → i ≤ n → j ≤ n → k ≤ n →
    (i = ρ ∨ (i : ZMod L) ≠ ρ) → (j : ZMod L) ≠ ρ → (k : ZMod L) ≠ ρ →
    x i * (B j + B k) + x j * (B k + B i) + x k * (B i + B j) = 0

/-- **The regular lifts are constant**: the statement of the argument, not proved here.  Two
lifts `i`, `i + L` below `n` of a residue other than `ρ` and `δ` carry the same value. -/
def RegularLiftsConstant : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (L ρ δ n : ℕ) (B : ZMod L → K) (x : ℕ → K),
    RegularLifts L ρ δ n B x →
      ∀ i, 0 < i → i + L < n → (i : ZMod L) ≠ ρ → (i : ZMod L) ≠ δ → x (i + L) = x i

namespace RegularLifts

variable {L ρ δ n : ℕ} {B : ZMod L → K} {x : ℕ → K} (h : RegularLifts L ρ δ n B x)

include h

/-- The differences of consecutive lifts are symmetric about half of `n + δ - L`. -/
theorem difference_symm {i : ℕ} (hi : δ < i) (hn : i + L < n) :
    x (n + δ - L - i + L) - x (n + δ - L - i) = x (i + L) - x i := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) h.rho_lt
  have a := h.skew i hi (by omega)
  have b := h.skew (i + L) (by omega) hn
  have l := h.long
  rw [show n + δ - L - i + L = n + δ - i by omega,
    show n + δ - L - i = n + δ - (i + L) by omega]
  linear_combination a - b

/-- **The difference relation.**  On three positions off `ρ` of sum `n + δ - L` the differences
`D` of consecutive lifts satisfy `D i (B j + B k) = D j (B k + B i)`. -/
theorem difference_relation {i j k : ℕ} (hs : i + j + k + L = n + δ) (hi : i + L ≤ n)
    (hj : j + L ≤ n) (hk : k ≤ n) (ri : (i : ZMod L) ≠ ρ) (rj : (j : ZMod L) ≠ ρ)
    (rk : (k : ZMod L) ≠ ρ) :
    (x (i + L) - x i) * (B j + B k) = (x (j + L) - x j) * (B k + B i) := by
  have ci : ((i + L : ℕ) : ZMod L) = i := by rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have cj : ((j + L : ℕ) : ZMod L) = j := by rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have a := h.triple (i + L) j k (by omega) hi (by omega) hk (Or.inr (ci.symm ▸ ri)) rj rk
  have b := h.triple i (j + L) k (by omega) (by omega) hj hk (Or.inr ri) (cj.symm ▸ rj) rk
  rw [ci] at a
  rw [cj] at b
  linear_combination a - b

end RegularLifts

/-- An instance of the setting with `L = 3`, `ρ = 0`, `δ = 0`, `n = 12`. -/
theorem regularLifts_satisfiable :
    ∃ (B : ZMod 3 → ℚ), RegularLifts 3 0 0 12 B (fun _ => 0) := by
  refine ⟨fun i => if i = 1 then 1 else if i = 2 then -1 else 0, ?_⟩
  refine
    { rho_lt := by omega
      least := fun p hp => ?_
      odd := fun i => ?_
      center := by decide
      long := by omega
      zero := fun _ _ => rfl
      skew := fun _ _ _ => by rw [add_zero]
      triple := fun _ _ _ _ _ _ _ _ _ _ => by simp }
  · have h0 := hp 0
    have h1 := hp 1
    fin_cases p
    · rfl
    · exact absurd (show (1 : ℚ) = 0 from h0) one_ne_zero
    · exact absurd (show (-1 : ℚ) = 0 from h0) (by norm_num)
  · have a : ((1 : ZMod 3) = 2) = False := by decide
    fin_cases i <;> simp +decide

end SkewExistenceAyb
