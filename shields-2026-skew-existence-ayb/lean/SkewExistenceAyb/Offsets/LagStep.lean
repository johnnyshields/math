/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Regular
import SkewExistenceAyb.History.MixedArrays

/-!
# The `p`-step of the higher array, from two words

The step used in the proof of `lem:lag-slice` when the old test is pure: with only the leading
layer of `X` (the linked equations of `subsec:cutoff-selection` at `s = p`, one score), the array
`Y` at total `n + v`, `v < p`, is `p`-periodic in its first exponent off the simultaneous
`p`-pairs.  `X` and `Y` are the normalized arrays of a coequal pair.

* `yStep`: both exponents between `p` and `m`, on arrays with `N < m + p`.
-/

namespace SkewExistenceAyb.Offsets

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification SkewExistenceAyb.Boxes
  SkewExistenceAyb.Induction SkewExistenceAyb.History

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- **The `p`-step of `Y`** at total `n + v`: two proper positions congruent mod `p`, not both on
`p` with their partners, carry the same coefficient. -/
theorem yStep (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (pre : Prepared h m Q p X Y)
    (mn : m < n) (nN : n ≤ N) (short : N < m + p) {v : ℕ} (vp : v < p)
    (grid : ∀ u u', u + u' ≤ m + v → X u u' ≠ 0 → p ∣ u ∧ p ∣ u')
    {x x' y y' : ℕ} (sum : x + y = n + v) (sum' : x' + y' = n + v)
    (xp : p ≤ x) (xm : x ≤ m) (x'p : p ≤ x') (x'm : x' ≤ m)
    (yp : p ≤ y) (ym : y ≤ m) (y'p : p ≤ y') (y'm : y' ≤ m)
    (cong : x % p = x' % p) (off : ¬(p ∣ x ∧ p ∣ y)) : Y x y = Y x' y' := by
  have p0 := LD.p_pos
  have mN : m ≤ N := le_trans mn.le nN
  have mp : m / p * p = m := Nat.div_mul_cancel LD.p_dvd
  have pp : p / p = 1 := Nat.div_self p0
  have Ysk := (arrayFacts data pre).Y_skew
  have grid' : ∀ u u', u + u' ≤ (m / p + 0) * p + v → X u u' ≠ 0 → p ∣ u ∧ p ∣ u' := by
    rw [Nat.add_zero, mp]; exact grid
  -- the mixed classes: the first exponent on `p`
  have mixed : ∀ z z' w w' : ℕ, z + w = n + v → z' + w' = n + v → p ≤ z → z ≤ m → p ≤ z' →
      z' ≤ m → p ∣ z → p ∣ z' → ¬p ∣ w → Y z w = Y z' w' := by
    intro z z' w w' s1 s2 zp zm z'p z'm pz pz' pw
    set σ := (n + v) % p with hσ
    have σ0 : 0 < σ := Nat.pos_of_ne_zero fun c => pw (by
      have : p ∣ z + w := s1 ▸ Nat.dvd_of_mod_eq_zero c
      exact (Nat.dvd_add_right pz).1 this)
    have σs : σ < p := Nat.mod_lt _ p0
    have split : n + v = (n + v) / p * p + σ := (Nat.div_add_mod' _ _).symm
    have es : N - n < p := by omega
    have total : n + (N - n) = (m / p + 0) * p + (N - m) := by
      rw [Nat.add_zero, mp]; omega
    have γs : N - m < p := by omega
    have R0 : 0 < m / p := Nat.div_pos (by omega) p0
    have bounds := mixed_bounds (s := p) (n' := n) (e := N - n) (v := v)
      (l' := (n + v) / p) (σ := σ) (R := m / p + 0) (γ := N - m) vp es γs total split σ0 σs
      (by omega)
    have low1 := bounds.2.2
    have eN : n + (N - n) = N := by omega
    rw [eN] at low1
    have L := (mixed_lists_of_arrays data LD pQ low mN pre (s := p) (v := v) (W := 0)
      (e := N - n) (l' := (n + v) / p) (σ := σ) (γ := N - m) p0 dvd_rfl vp es γs (by omega)
      total split σ0 σs (by rw [pp]; exact one_pos) grid' 0 le_rfl).1
    have value : ∀ a b : ℕ, a + b = n + v → p ≤ a → a ≤ m → p ∣ a →
        Y a b = table Y n v p 0 0 1 := by
      intro a b s ap am pa
      have i1 : 1 ≤ a / p := Nat.div_pos ap p0
      have e := L (a / p) (by omega) (by rw [Nat.add_zero]; exact Nat.div_le_div_right am)
      have one : max 1 (0 + ((n + v) / p - (N - σ) / p)) = 1 := by omega
      unfold mixedExt at e
      rw [pp, one] at e
      simp only [Nat.cast_one, Int.emod_one, add_zero] at e
      rw [e]
      have ap' : ((a / p : ℕ) : ℤ) * (p : ℤ) = a := by exact_mod_cast Nat.div_mul_cancel pa
      unfold table atZ
      rw [ap', ite_eq_left ⟨by push_cast; omega, by push_cast; omega⟩]
      congr 1
      push_cast; omega
    rw [value z w s1 zp zm pz, value z' w' s2 z'p z'm pz']
  have modd : ∀ a b : ℕ, a % p = b % p → p ∣ a → p ∣ b := fun a b c d =>
    Nat.dvd_of_mod_eq_zero (c ▸ Nat.mod_eq_zero_of_dvd d)
  by_cases px : p ∣ x
  · exact mixed x x' y y' sum sum' xp xm x'p x'm px (modd x x' cong px) fun c => off ⟨px, c⟩
  have px' : ¬p ∣ x' := fun c => px (modd x' x cong.symm c)
  by_cases py : p ∣ y
  · have cy : y % p = y' % p := by
      have e : (x + y) % p = (x' + y') % p := by rw [sum, sum']
      have c' : x ≡ x' [MOD p] := cong
      exact Nat.ModEq.add_left_cancel c' e
    rw [Ysk x y, Ysk x' y']
    congr 1
    exact mixed y y' x x' (by omega) (by omega) yp ym y'p y'm py (modd y y' cy py) px
  -- the regular classes
  set τ := x % p with hτ
  have τ0 : 0 < τ := Nat.pos_of_ne_zero fun c => px (Nat.dvd_of_mod_eq_zero c)
  have τs : τ < p := Nat.mod_lt _ p0
  set σ := y % p with hσ
  have σ0 : 0 < σ := Nat.pos_of_ne_zero fun c => py (Nat.dvd_of_mod_eq_zero c)
  have σs : σ < p := Nat.mod_lt _ p0
  have mpz : ((m / p : ℕ) : ℤ) * (p : ℤ) = m := by exact_mod_cast mp
  have split : RegularSplit (p : ℤ) n ((N : ℤ) - n) v ((x / p + y / p : ℕ) : ℤ) τ σ
      ((m / p + 0 : ℕ) : ℤ) ((N : ℤ) - m) := by
    have dx := Nat.div_add_mod' x p
    have dy := Nat.div_add_mod' y p
    have : ((n : ℤ) + v) = ((x / p : ℕ) : ℤ) * p + τ + (((y / p : ℕ) : ℤ) * p + σ) := by
      have : n + v = x / p * p + τ + (y / p * p + σ) := by rw [hτ, hσ, dx, dy, sum]
      exact_mod_cast this
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by rw [Nat.add_zero, mpz]; ring, ?_, by omega, by omega, by omega, by omega⟩
    rw [this]
    push_cast
    ring
  have L := (linked_lists_of_arrays data LD pQ low mN pre (s := p) (v := v) (W := 0)
    (τ := τ) (σ := σ) p0 dvd_rfl split grid' 0 le_rfl).1
  have hi := (regular_bounds split).2.1
  have eN : (n : ℤ) + ((N : ℤ) - n) = N := by ring
  rw [eN] at hi
  set H₀ : ℤ := ((x / p + y / p : ℕ) : ℤ) - ((N : ℤ) - σ) / p with hH
  have value : ∀ a b : ℕ, a + b = n + v → p ≤ a → a ≤ m → a % p = τ →
      Y a b = table Y n v p τ 0 H₀ := by
    intro a b s ap am at'
    have i1 : 1 ≤ a / p := Nat.div_pos ap p0
    have ae : ((a / p : ℕ) : ℤ) * (p : ℤ) + τ = a := by
      have := Nat.div_add_mod' a p
      rw [at'] at this
      exact_mod_cast this
    have top : ((a / p : ℕ) : ℤ) ≤ ((N : ℤ) - τ) / p := by
      rw [Int.le_ediv_iff_mul_le (by exact_mod_cast p0)]
      omega
    have e := L (a / p : ℕ) (by push_cast at hi ⊢; omega) top
    unfold tableExt at e
    rw [pp] at e
    simp only [Nat.cast_one, Int.emod_one, add_zero, Nat.cast_zero] at e
    rw [e]
    unfold table atZ
    rw [ae, ite_eq_left ⟨by positivity, by push_cast; omega⟩]
    congr 1
    push_cast
    omega
  rw [value x y sum xp xm hτ.symm, value x' y' sum' x'p x'm cong.symm]

end SkewExistenceAyb.Offsets
