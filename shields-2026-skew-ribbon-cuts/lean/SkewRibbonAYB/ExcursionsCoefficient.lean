/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsCoefficient.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.ExcursionsCore

/-!
# A coefficient of the original ribbon

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(`lem:excursion-coefficient`, `eq:excursion`).

The case analysis of the orders of `M ⊎ {E, x}` is `excursion_core` (`ExcursionsCore`), stated for
membership counts in two cut sets; this module translates the cut words of `PrivateData` into
those facts.  It also hosts the general helpers on the cut indicators `bit` and `cutInd` that the
later modules use: `cutInd_natCast_eq_bit`, `cutInd_neg_natCast_eq_bit`, `bit_eq_zero_of_ge`,
`bit_eq_iff`, and periodicity of membership (`mem_add_period_iff`, `mem_add_period_mul_iff`).
Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

lemma cutInd_natCast_eq_bit {N : ℕ} (hN : 0 < N) (S : Finset ℕ) {n : ℕ} (hn : n < N) :
    cutInd N S (n : ZMod N) = bit S n := by
  have : NeZero N := ⟨hN.ne'⟩
  unfold cutInd bit
  rw [ZMod.val_natCast_of_lt hn]

lemma cutInd_neg_natCast_eq_bit {N : ℕ} (hN : 0 < N) (S : Finset ℕ) {n : ℕ} (hn0 : 0 < n)
    (hn : n < N) : cutInd N S (-(n : ZMod N)) = bit S (N - n) := by
  have : NeZero N := ⟨hN.ne'⟩
  unfold cutInd bit
  have hne : (n : ZMod N) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd hn0 h0) (by omega)
  rw [ZMod.neg_val, ite_eq_right hne, ZMod.val_natCast_of_lt hn]

lemma bit_eq_zero_of_ge {N : ℕ} {S : Finset ℕ} (hS : IsCutSet N S) {n : ℕ} (hn : N ≤ n) :
    bit S n = 0 := by
  unfold bit
  have : n ∉ S := fun hmem => by
    have := Finset.mem_Ioo.mp (hS hmem)
    omega
  simp [this]

lemma bit_eq_iff {S : Finset ℕ} {a b : ℕ} : bit S a = bit S b ↔ (a ∈ S ↔ b ∈ S) := by
  unfold bit
  by_cases h1 : a ∈ S <;> by_cases h2 : b ∈ S <;> simp [h1, h2]

/-- One step of periodicity, as a statement about membership in the cut set. -/
lemma mem_add_period_iff {N : ℕ} (hN : 0 < N) {F : Finset ℕ} {T P m : ℕ}
    (hper : CommonPeriodic N F T P) (hm : ¬ T ∣ m) (hlt : m + P < N) :
    m + P ∈ F ↔ m ∈ F := by
  have : NeZero N := ⟨hN.ne'⟩
  have h1 := hper (m : ZMod N) (by rwa [ZMod.val_natCast_of_lt (by omega)])
  rw [← Nat.cast_add, cutInd_natCast_eq_bit hN F hlt,
    cutInd_natCast_eq_bit hN F (by omega)] at h1
  exact bit_eq_iff.mp h1

/-- Periodicity iterated: shifting by a multiple of `P` does not change membership off the
grid. -/
lemma mem_add_period_mul_iff {N : ℕ} (hN : 0 < N) {F : Finset ℕ} {T P n : ℕ}
    (hTP : T ∣ P) (hper : CommonPeriodic N F T P) (hn : ¬ T ∣ n) (k : ℕ)
    (hlt : n + P * k < N) : n + P * k ∈ F ↔ n ∈ F := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt' : n + P * k + P < N := by
      have : P * (k + 1) = P * k + P := by ring
      omega
    have hnT' : ¬ T ∣ n + P * k := by
      intro hdv
      exact hn ((Nat.dvd_add_left (dvd_mul_of_dvd_left hTP k)).mp hdv)
    have e : n + P * (k + 1) = n + P * k + P := by ring
    rw [e]
    exact (mem_add_period_iff hN hper hnT' hlt').trans (ih (by omega))

/-- If `P` divides `N` and the switch `E`, and `E + x + y = N`, then `P ∤ x` gives `P ∤ y`. -/
lemma not_dvd_complement {P N E x y : ℕ} (hPN : P ∣ N) (hPE : P ∣ E) (hxy : E + x + y = N)
    (hPx : ¬ P ∣ x) : ¬ P ∣ y := by
  intro hPy
  apply hPx
  have h1 : P ∣ E + x + y := by rw [hxy]; exact hPN
  exact (Nat.dvd_add_right hPE).mp ((Nat.dvd_add_left hPy).mp h1)

/-- `lem:excursion-coefficient`, `eq:excursion`.  With the common word off `TℤN` of period `P`,
`ℓ ∣ T ∣ P ∣ p`, an actual switch `E`, and `E + x + y = N` with `x, y > 0` multiples of `T` and
`x` not a multiple of `P`, every `T`-primitive `M` of total `y` satisfies
`U_F(M ⊎ {E,x}) - U_H(M ⊎ {E,x}) = a_E (c_{E+x} - c_x) (D_M(x) - D_M(0))`.  That `y` is not a
multiple of `P` follows from `E + x + y = N` (`not_dvd_complement`).  Exchanging `x` and `y` gives
the formula for the exchanged pair, with `E + x + y = N` reassociated to `E + y + x = N`.  The
contrast `a = c - d` of the two cut words is odd (`hodd`; it follows from equality of the unsigned
inventories, as `a_{N-E} = -a_E` is used for the two orders with `E` last). -/
theorem excursion_coefficient {N : ℕ} (hN : 0 < N) {F H : Finset ℕ} (hF : IsCutSet N F)
    (hH : IsCutSet N H) {p ℓ : ℕ} {hp : p ∣ N} {B : ZMod p → ℤ}
    (hd : PrivateData N (cutInd N F) (cutInd N H) p ℓ hp B)
    (hodd : IsOdd (contrA (cutInd N F) (cutInd N H))) {T P : ℕ} (hlT : ℓ ∣ T)
    (hTP : T ∣ P) (hPp : P ∣ p) (hper : CommonPeriodic N F T P) {E x y : ℕ} (hE : 0 < E)
    (hEN : E < N) (hEs : contrA (cutInd N F) (cutInd N H) (E : ZMod N) ≠ 0)
    (hxy : E + x + y = N) (hx : 0 < x) (hy : 0 < y) (hTx : T ∣ x) (hTy : T ∣ y)
    (hPx : ¬ P ∣ x) {M : Multiset ℕ} (hM : PrimitiveMod T M) (hMy : M.sum = y) :
    (orderCount F (M + {E, x}) : ℤ) - orderCount H (M + {E, x}) =
      contrA (cutInd N F) (cutInd N H) (E : ZMod N) *
        (cutInd N F ((E + x : ℕ) : ZMod N) - cutInd N F (x : ZMod N)) *
        ((shiftCount F x M : ℤ) - shiftCount F 0 M) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hxN : x < N := by omega
  have hyN : y < N := by omega
  have hExN : E + x < N := by omega
  have hpE : p ∣ E := hd.dvd_of_contrA_natCast_ne hN hEN hEs
  have hPy : ¬ P ∣ y := not_dvd_complement (dvd_trans hPp hp) (dvd_trans hPp hpE) hxy hPx
  have hpx : ¬ p ∣ x := fun h => hPx (dvd_trans hPp h)
  have hpy : ¬ p ∣ y := fun h => hPy (dvd_trans hPp h)
  have hTp : T ∣ p := dvd_trans hTP hPp
  have hmem : ∀ (S : Finset ℕ) (n : ℕ), n < N → (n ∈ S ↔ bit S n = 1) := by
    intro S n _
    unfold bit
    by_cases h : n ∈ S <;> simp [h]
  have hrefl : ∀ z : ℕ, 0 < z → z < N → ℓ ∣ z → ¬ p ∣ z → (N - z ∈ F ↔ z ∈ F) := by
    intro z hz0 hzN hlz hpz
    have h := hd.refl_grid (z : ZMod N) (by rwa [ZMod.val_natCast_of_lt hzN])
      (by rwa [ZMod.val_natCast_of_lt hzN])
    rw [cutInd_natCast_eq_bit hN F hzN, cutInd_neg_natCast_eq_bit hN F hz0 hzN] at h
    exact (bit_eq_iff.mp h).symm
  have hset : ExcSetting N F H p T P E x y M :=
    { hTP := hTP
      hPp := hPp
      hpN := hp
      hPE := dvd_trans hPp hpE
      hpE := hpE
      hxy := hxy
      hx := hx
      hTx := hTx
      hpx := hpx
      hpy := hpy
      hM := hM
      hMy := hMy
      agree := by
        intro n hn
        by_cases hnN : n < N
        · have := hd.agree (n : ZMod N) (by rwa [ZMod.val_natCast_of_lt hnN])
          rw [cutInd_natCast_eq_bit hN F hnN, cutInd_natCast_eq_bit hN H hnN] at this
          rw [hmem F n hnN, hmem H n hnN, this]
        · have h1 := bit_eq_zero_of_ge hF (not_lt.mp hnN)
          have h2 := bit_eq_zero_of_ge hH (not_lt.mp hnN)
          have h3 : n ∉ F := fun hh => by
            have := Finset.mem_Ioo.mp (hF hh); omega
          have h4 : n ∉ H := fun hh => by
            have := Finset.mem_Ioo.mp (hH hh); omega
          simp [h3, h4]
      per := fun n k hnT hlt => mem_add_period_mul_iff hN hTP hper hnT k hlt
      reflx := hrefl x hx hxN (dvd_trans hlT hTx) hpx
      refly := hrefl y hy hyN (dvd_trans hlT hTy) hpy
      odd := by
        have h1 := hodd (E : ZMod N)
        unfold contrA at h1
        rw [cutInd_neg_natCast_eq_bit hN F hE hEN, cutInd_neg_natCast_eq_bit hN H hE hEN,
          cutInd_natCast_eq_bit hN F hEN, cutInd_natCast_eq_bit hN H hEN] at h1
        exact h1 }
  have hcore := ExcSetting.excursion_core hset
  unfold contrA
  rw [cutInd_natCast_eq_bit hN F hEN, cutInd_natCast_eq_bit hN H hEN,
    cutInd_natCast_eq_bit hN F hExN, cutInd_natCast_eq_bit hN F hxN]
  exact hcore

end SkewRibbonAYB
