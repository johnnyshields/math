/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LeadBridge1.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.FourierLists
import SkewRestorationClock.Domino.SignedBridge1

/-!
# The leading lists as row lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`; `sec:shifts`, `eq:split-leading`): the leading level at degree `-a` as
the row list `Θ_r = Z(0)_{r, r+a}`.

`sZ_neg_eq`: for `a < p` and an integer input `y`, `P_{-a}(y) = Θ_r` with `r = (y - a) mod p`.
`ftz_levelList`: the transform of the list `y ↦ P_{-a}(y)` is `ζ^{u a}` times the level coefficient.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

variable {p : ℕ}

theorem sZ_neg_eq (hp : 0 < p) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {a : ℕ} (ha : a < p)
    (y : ℤ) :
    sZ p P (-(a : ℤ)) y =
      constMat P (((y - a) % (p : ℤ)).toNat) (((y - a) % (p : ℤ)).toNat + a) := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  set n : ℕ := (y % (p : ℤ)).toNat with hn
  have hnZ : (n : ℤ) = y % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hnlt : n < p := by
    have := Int.emod_lt_of_pos y hpZ; omega
  have hy : y = n + p * (y / p) := by
    have := Int.mul_ediv_add_emod y p; rw [hnZ]; linarith
  unfold sZ
  rw [← hn]
  by_cases hle : a ≤ n
  · have hr : ((y - a) % (p : ℤ)).toNat = n - a := by
      have : (y - a) % (p : ℤ) = ((n - a : ℕ) : ℤ) := by
        have e : y - a = ((n - a : ℕ) : ℤ) + p * (y / p) := by
          push_cast [Nat.cast_sub hle]; linarith
        rw [e, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by positivity) (by
          have : n - a < p := by omega
          exact_mod_cast this)
      rw [this, Int.toNat_natCast]
    rw [hr, sLevel_neg P hle hnlt]
    unfold constMat
    have : n - a + a = n := by omega
    rw [this, dif_pos ⟨by omega, hnlt⟩]
  · push Not at hle
    have hr : ((y - a) % (p : ℤ)).toNat = n + p - a := by
      have : (y - a) % (p : ℤ) = ((n + p - a : ℕ) : ℤ) := by
        have e : y - a = ((n + p - a : ℕ) : ℤ) + p * (y / p - 1) := by
          push_cast [Nat.cast_sub (by omega : a ≤ n + p)]; linarith
        rw [e, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by positivity) (by
          have : n + p - a < p := by omega
          exact_mod_cast this)
      rw [this, Int.toNat_natCast]
    rw [hr]
    have h0 : sLevel P (-(a : ℤ)) n = 0 := by
      unfold sLevel
      rw [Nat.mod_eq_of_lt hnlt, if_neg (by omega)]
    rw [h0]
    unfold constMat
    rw [dif_neg (by omega)]

theorem chr_mul_nat {K' : Type*} [Field K'] [NeZero p] {ζ : K'} (hζ : ζ ^ p = 1) (u : ZMod p) (n : ℕ) :
    chr ζ (u * (n : ZMod p)) = ζ ^ (u.val * n) := by
  unfold chr
  rw [ZMod.val_mul, ZMod.val_natCast, pow_eq_pow_mod (u.val * n) hζ]
  congr 1
  rw [Nat.mul_mod u.val n, Nat.mul_mod u.val (n % p), Nat.mod_mod]

theorem ftz_levelList {K' : Type*} [Field K'] [Algebra LambdaField K'] [NeZero p] {ζ : K'}
    (hζ : IsPrimitiveRoot ζ p) (D : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {a : ℕ} (ha : a < p)
    (u : ZMod p) :
    ftz ζ (fun c : ZMod p => sZ p D (-(a : ℤ)) ((c.val : ℕ) : ℤ)) u =
      ζ ^ (u.val * a) * levelCoeff ζ D a u := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hζp : ζ ^ p = 1 := hζ.pow_eq_one
  unfold ftz levelCoeff levelPoly
  rw [sum_zmod_eq_sum_range]
  have hterm : ∀ n ∈ Finset.range p, algebraMap LambdaField K' (sZ p D (-(a : ℤ)) (((n : ZMod p).val : ℕ) : ℤ)) *
      chr ζ (u * (n : ZMod p)) =
      if a ≤ n then algebraMap LambdaField K' (constMat D (n - a) (n - a + a)) *
        ζ ^ (u.val * n) else 0 := by
    intro n hn
    have hn' := Finset.mem_range.mp hn
    have hv : ((n : ZMod p)).val = n := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn']
    rw [hv, chr_mul_nat hζp, sZ_nat hp]
    by_cases hle : a ≤ n
    · rw [if_pos hle, sLevel_neg D hle hn', show n - a + a = n by omega]
      unfold constMat
      rw [dif_pos ⟨by omega, hn'⟩]
    · rw [if_neg hle]
      have : sLevel D (-(a : ℤ)) n = 0 := by
        unfold sLevel; rw [Nat.mod_eq_of_lt hn', if_neg (by omega)]
      rw [this, map_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Finset.range p).filter (fun n => a ≤ n) = Finset.Ico a p := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilt, Finset.sum_Ico_eq_sum_range, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Nat.add_sub_cancel_left,
    show k + a = a + k by ring, ← pow_mul, mul_add, pow_add]
  ring

end SkewRestorationClock.Domino
