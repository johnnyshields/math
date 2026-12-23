/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedLift.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SignedEnv

/-!
# `lem:red-supply`: the lifts of the red level at private inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Active shifts in a proper subgroup»
(`lem:red-supply`, proof): "On three private inputs the three combinations sum to zero.  Fix
consecutive low lifts of `j`, keeping `k` fixed in the subtraction.  As that fixed lift varies, the
increment of the combination at `i` is constant around its lift cycle, hence zero."

`Φ x y z` is the combination at the pulse `x` with partner residues `y, z` (`q`-periodic in the
partners, `p`-periodic in `x`).  `lift_const`: if `Φ i j k + Φ j i k + Φ k i j = 0` at all
private triples (no entry congruent to `w` modulo `q`) of sum `s` modulo `p` one of whose entries
is low, then `Φ(x + q, d, e) = Φ(x, d, e)` for private `x, d, e` with `x + d + e ≡ s (mod q)`.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewRestorationClock.Domino

variable {K : Type*} [Field K]

/-- **The lifts of a pulse are constant at private inputs.** -/
theorem lift_const [CharZero K] {p q : ℕ} (hp0 : 0 < p) (hq : 0 < q) (hqp : q ∣ p) (Φ : ℤ → ℤ → ℤ → K) (Good : ℤ → Prop)
    (hGq : ∀ y, Good y → Good (y + q) ∧ Good (y - q))
    (hp1 : ∀ x y z, Φ (x + p) y z = Φ x y z) (hq2 : ∀ x y z, Φ x (y + q) z = Φ x y z)
    (hq3 : ∀ x y z, Φ x y (z + q) = Φ x y z) {Λ s w : ℤ} (hΛ : 2 * (q : ℤ) ≤ Λ + 1)
    (H : ∀ i j k : ℤ, i + j + k ≡ s [ZMOD p] → ¬ i ≡ w [ZMOD q] → Good j →
      ¬ k ≡ w [ZMOD q] → (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      Φ i j k + Φ j i k + Φ k i j = 0)
    {x d e : ℤ} (hx : Good x) (hd : ¬ d ≡ w [ZMOD q]) (he : ¬ e ≡ w [ZMOD q])
    (hs : x + d + e ≡ s [ZMOD q]) : Φ (x + q) d e = Φ x d e := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hpq : ((p : ℤ)) = ((p / q : ℕ) : ℤ) * q := by
    obtain ⟨m, hm⟩ := hqp
    rw [hm, Nat.mul_div_cancel_left _ hq]; push_cast; ring
  -- periodicity of the partner arguments for congruent residues
  have hP2 : ∀ x y y' z, y ≡ y' [ZMOD q] → Φ x y z = Φ x y' z := fun x y y' z h =>
    per_eq_of_modEq (F := fun t => Φ x t z) (c := q) (fun t => hq2 x t z) h
  have hP3 : ∀ x y z z', z ≡ z' [ZMOD q] → Φ x y z = Φ x y z' := fun x y z z' h =>
    per_eq_of_modEq (F := fun t => Φ x y t) (c := q) (fun t => hq3 x y t) h
  have hmq : ∀ t : ℤ, t + q ≡ t [ZMOD q] := fun t => modEq_add_self t q
  have hmq' : ∀ t : ℤ, t - q ≡ t [ZMOD q] := fun t => by
    have := modEq_add_self (t - q) q
    rw [sub_add_cancel] at this
    exact this.symm
  set B : ℤ → K := fun y => Φ (y + q) d e - Φ y d e with hB
  have step : ∀ y : ℤ, Good y → y + d + e ≡ s [ZMOD q] → B y = B (y - q) := by
    intro y hy hys
    set k0 : ℤ := e % q with hk0
    have hk0e : k0 ≡ e [ZMOD q] := Int.mod_modEq e q
    have hk0nn : 0 ≤ k0 := Int.emod_nonneg _ hqZ.ne'
    have hk0lt : k0 < q := Int.emod_lt_of_pos _ hqZ
    set i : ℤ := s - y - q - k0 with hi
    have hid : i ≡ d [ZMOD q] := by
      refine Int.modEq_iff_dvd.2 ?_
      have e1 : d - i = -(s - (y + d + e)) - (e - k0) + q := by rw [hi]; ring
      rw [e1]
      exact ((dvd_neg.2 (Int.modEq_iff_dvd.1 hys)).sub (Int.modEq_iff_dvd.1 hk0e)).add
        dvd_rfl
    have hiw : ¬ i ≡ w [ZMOD q] := fun h => hd (hid.symm.trans h)
    have hkw : ¬ k0 ≡ w [ZMOD q] := fun h => he (hk0e.symm.trans h)
    have low0 : LowRep p Λ k0 := ⟨k0, Int.ModEq.refl _, hk0nn, by omega⟩
    have low1 : LowRep p Λ (k0 + q) := ⟨k0 + q, Int.ModEq.refl _, by omega, by omega⟩
    have hk1w : ¬ k0 + q ≡ w [ZMOD q] := fun h => hkw ((hmq k0).symm.trans h)
    have T1 := H i (y + q) k0 (by rw [show i + (y + q) + k0 = s by rw [hi]; ring])
      hiw (hGq y hy).1 hkw (Or.inr (Or.inr low0))
    have T2 := H (i + q) y k0 (by rw [show i + q + y + k0 = s by rw [hi]; ring])
      (fun h => hiw ((hmq i).symm.trans h)) hy hkw (Or.inr (Or.inr low0))
    have T3 := H i y (k0 + q) (by rw [show i + y + (k0 + q) = s by rw [hi]; ring])
      hiw hy hk1w (Or.inr (Or.inr low1))
    have T4 := H (i + q) (y - q) (k0 + q)
      (by rw [show i + q + (y - q) + (k0 + q) = s by rw [hi]; ring])
      (fun h => hiw ((hmq i).symm.trans h)) (hGq y hy).2 hk1w (Or.inr (Or.inr low1))
    rw [hq2 i y k0, hq3 k0 i y] at T1
    rw [hq2 y i k0, hq2 k0 i y] at T2
    rw [hq3 i y k0, hq3 y i k0] at T3
    rw [hP2 (i + q) (y - q) y (k0 + q) (hmq' y),
      hP3 (i + q) y (k0 + q) k0 (hmq k0),
      hP2 (y - q) (i + q) i (k0 + q) (hmq i), hP3 (y - q) i (k0 + q) k0 (hmq k0),
      hP2 (k0 + q) (i + q) i (y - q) (hmq i), hP3 (k0 + q) i (y - q) y (hmq' y)] at T4
    have hconv : ∀ x : ℤ, Φ x i k0 = Φ x d e := fun x =>
      (hP2 x i d k0 hid).trans (hP3 x d k0 e hk0e)
    have key : Φ (y + q) i k0 - Φ y i k0 = Φ y i k0 - Φ (y - q) i k0 := by
      linear_combination T1 - T2 - T3 + T4
    simp only [hB, hconv] at key ⊢
    rw [sub_add_cancel]
    exact key
  have hshift : ∀ t : ℤ, x + t * q ≡ x [ZMOD q] := fun t => by
    refine Int.modEq_iff_dvd.2 ⟨-t, ?_⟩
    ring
  have hGt : ∀ t : ℕ, Good (x + (t : ℤ) * q) := by
    intro t
    induction t with
    | zero => simpa using hx
    | succ t ih =>
      have := (hGq _ ih).1
      rwa [show x + (t : ℤ) * q + q = x + ((t + 1 : ℕ) : ℤ) * q by push_cast; ring] at this
  have hconst : ∀ t : ℕ, B (x + t * q) = B x := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hy1 : Good (x + ((t + 1 : ℕ) : ℤ) * q) := by
        have h0 : Good (x + (t : ℤ) * q) := hGt t
        have := (hGq _ h0).1
        rwa [show x + (t : ℤ) * q + q = x + ((t + 1 : ℕ) : ℤ) * q by push_cast; ring] at this
      have hs1 : x + ((t + 1 : ℕ) : ℤ) * q + d + e ≡ s [ZMOD q] := by
        have : x + ((t + 1 : ℕ) : ℤ) * q + d + e ≡ x + d + e [ZMOD q] :=
          ((hshift _).add_right d).add_right e
        exact this.trans hs
      have := step _ hy1 hs1
      rw [show x + ((t + 1 : ℕ) : ℤ) * q - q = x + (t : ℤ) * q by push_cast; ring] at this
      rw [this, ih]
  have hsum : ∑ t ∈ Finset.range (p / q), B (x + t * q) = 0 := by
    have h1 : ∀ t : ℕ, B (x + t * q) =
        Φ (x + ((t + 1 : ℕ) : ℤ) * q) d e - Φ (x + (t : ℤ) * q) d e := by
      intro t
      simp only [hB]
      rw [show x + ((t + 1 : ℕ) : ℤ) * q = x + (t : ℤ) * q + q by push_cast; ring]
    simp only [h1]
    rw [Finset.sum_range_sub (fun t : ℕ => Φ (x + (t : ℤ) * q) d e)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [← hpq]
    exact sub_eq_zero.2 (hp1 x d e)
  simp only [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hn : ((p / q : ℕ) : K) ≠ 0 := by
    have : 0 < p / q := Nat.div_pos (Nat.le_of_dvd hp0 hqp) hq
    exact Nat.cast_ne_zero.2 this.ne'
  have := (mul_eq_zero.1 hsum).resolve_left hn
  exact sub_eq_zero.1 this

end SkewRestorationClock.Proper
