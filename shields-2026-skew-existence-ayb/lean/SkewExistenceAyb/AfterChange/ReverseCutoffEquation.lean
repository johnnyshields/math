/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReversePrefix
import SkewExistenceAyb.AfterChange.CountedBands

/-!
# The fitted cutoff at the reverse pulse

The equation is restricted to the actual fitting triple.  Only the products with carrier
cost strictly before the pulse are retained; no truncation of either array is polarized.
-/

namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb

/-- The regular linked cutoff equation at the pulse. -/
theorem reverse_cutoff_regular {X₀ X Y : ℕ → ℕ → HField} {N H δ : ℕ} {d : ℤ}
    (facts : History.ArrayFacts N (N - H) N X₀ X Y) (hδ : δ ≤ H)
    (grid : ∀ a : ℤ, tabC Y N 0 a ≠ 0 → d ∣ a)
    {f : ℤ → HField} (odd : ∀ a, f (δ - a) = -f a)
    (period : ∀ a b, d ∣ a - b → f a = f b) (dN : d ∣ (N : ℤ))
    (profile : ∀ a : ℤ, 0 ≤ a → a ≤ N → tabX X N δ 0 a = f a)
    {i j k : ℤ} (sum : i + j + k = N + δ)
    (i0 : 0 ≤ i) (iN : i ≤ N) (j0 : 0 ≤ j) (jN : j ≤ N)
    (k0 : 0 ≤ k) (kN : k ≤ N) {P : ℤ}
    (prefix_grid : ∀ w < H - δ, ∀ a, tabX X N H w a ≠ 0 → P ∣ (N : ℤ) - a)
    (joff : ¬P ∣ (N : ℤ) - j) (koff : ¬P ∣ (N : ℤ) - k) :
    ∑ w ∈ range (H - δ), tabX X N H w i *
      (tabC Y N (H - δ - w) j + tabC Y N (H - δ - w) k) = 0 := by
  have eq := reverse_prefix_at_pulse facts hδ grid odd period dN profile sum i0 iN j0 jN k0 kN
  have vanish (a b c : ℤ) (ha : ¬P ∣ (N : ℤ) - a) : oldPrefixTerm X Y N H δ 0 a b c = 0 := by
    unfold oldPrefixTerm
    apply sum_eq_zero
    intro w hw
    have hz : tabX X N H w a = 0 := by
      by_contra hn
      exact ha (prefix_grid w (mem_range.mp hw) a hn)
    rw [hz, zero_mul]
  have vj := vanish j k i joff
  have vk := vanish k i j koff
  unfold Terminal.cyc at eq
  rw [vj, vk, add_zero, add_zero] at eq
  simpa only [oldPrefixTerm, Nat.add_zero] using eq

/-- In the mixed case the two gridded legs remain linked; only the off-grid leg vanishes. -/
theorem reverse_cutoff_mixed {X₀ X Y : ℕ → ℕ → HField} {N H δ : ℕ} {d : ℤ}
    (facts : History.ArrayFacts N (N - H) N X₀ X Y) (hδ : δ ≤ H)
    (grid : ∀ a : ℤ, tabC Y N 0 a ≠ 0 → d ∣ a)
    {f : ℤ → HField} (odd : ∀ a, f (δ - a) = -f a)
    (period : ∀ a b, d ∣ a - b → f a = f b) (dN : d ∣ (N : ℤ))
    (profile : ∀ a : ℤ, 0 ≤ a → a ≤ N → tabX X N δ 0 a = f a)
    {i j k : ℤ} (sum : i + j + k = N + δ)
    (i0 : 0 ≤ i) (iN : i ≤ N) (j0 : 0 ≤ j) (jN : j ≤ N)
    (k0 : 0 ≤ k) (kN : k ≤ N) {P : ℤ}
    (prefix_grid : ∀ w < H - δ, ∀ a, tabX X N H w a ≠ 0 → P ∣ (N : ℤ) - a)
    (koff : ¬P ∣ (N : ℤ) - k) :
    oldPrefixTerm X Y N H δ 0 i j k + oldPrefixTerm X Y N H δ 0 j k i = 0 := by
  have eq := reverse_prefix_at_pulse facts hδ grid odd period dN profile sum i0 iN j0 jN k0 kN
  have vk : oldPrefixTerm X Y N H δ 0 k i j = 0 := by
    unfold oldPrefixTerm
    apply sum_eq_zero
    intro w hw
    have hz : tabX X N H w k = 0 := by
      by_contra hn
      exact koff (prefix_grid w (mem_range.mp hw) k hn)
    rw [hz, zero_mul]
  unfold Terminal.cyc at eq
  rwa [vk, add_zero] at eq

/-- The actual counted prefix divisor supplies the grid used by the local cutoff equations.
The calculation is on each retained entry, not on a polarized truncated array. -/
theorem reverse_prefix_grid_of_counted {X : ℕ → ℕ → HField} {N H δ p P : ℕ}
    (hH : H ≤ N)
    (skew : ∀ a b, X a b = -X b a)
    (divisor : directPrefixDivisor X (N - H) p (H - δ) = P) :
    ∀ w < H - δ, ∀ a : ℤ, tabX X N H w a ≠ 0 → (P : ℤ) ∣ (N : ℤ) - a := by
  intro w hw a ne
  unfold tabX zent at ne
  split_ifs at ne with fit
  · have ntot : ((N : ℤ) - a).toNat + (a + w - H).toNat = N - H + w := by omega
    have bound : ((N : ℤ) - a).toNat + (a + w - H).toNat < N - H + (H - δ) := by omega
    have hd := (directPrefixDivisor_grid skew divisor bound ne).1
    have cast : (P : ℤ) ∣ (((N : ℤ) - a).toNat : ℤ) := by exact_mod_cast hd
    rwa [Int.toNat_of_nonneg fit.1] at cast
  · exact (ne rfl).elim

/-- The same local regular equation at a positive overrun.  Its leading homogeneous
product is a separate hypothesis: periodicity of the pulse profile does not cancel
a later carrier layer. -/
theorem reverse_cutoff_regular_overrun {X₀ X Y : ℕ → ℕ → HField} {N H δ U r d : ℕ}
    (facts : History.ArrayFacts N (N - H) N X₀ X Y) (hδ : δ ≤ H)
    (old : U < H - δ) (last : U + r < H) (pulse : H - δ ≤ U + r)
    (_positive : H - δ < U + r) (δd : δ < d) (dN : d ∣ N)
    (grid : ∀ u, 0 < u → u < r → ∀ a b, a + b = N + u → Y a b ≠ 0 → d ∣ a ∧ d ∣ b)
    {i j k : ℤ} (total : i + j + k = N + δ - (U + r - (H - δ) : ℕ))
    (i0 : 0 ≤ i) (iN : i ≤ N) (j0 : 0 ≤ j) (jN : j ≤ N) (k0 : 0 ≤ k) (kN : k ≤ N)
    (homogeneous : Terminal.cyc
      (fun a b c => tabC Y N 0 a *
        (tabX X N δ (U + r - (H - δ)) b + tabX X N δ (U + r - (H - δ)) c)) i j k = 0)
    {P : ℤ} (prefix_grid : ∀ w < H - δ, ∀ a,
      tabX X N H w a ≠ 0 → P ∣ (N : ℤ) - a)
    (joff : ¬P ∣ (N : ℤ) - j) (koff : ¬P ∣ (N : ℤ) - k) :
    ∑ w ∈ range (H - δ), tabX X N H w i *
      (tabC Y N (H - δ + (U + r - (H - δ)) - w) j +
       tabC Y N (H - δ + (U + r - (H - δ)) - w) k) = 0 := by
  have eq := reverse_prefix_of_arrays facts hδ old last pulse δd dN grid total
    i0 iN j0 jN k0 kN homogeneous
  have vanish (a b c : ℤ) (ha : ¬P ∣ (N : ℤ) - a) :
      oldPrefixTerm X Y N H δ (U + r - (H - δ)) a b c = 0 := by
    unfold oldPrefixTerm
    apply sum_eq_zero
    intro w hw
    have hz : tabX X N H w a = 0 := by
      by_contra hn
      exact ha (prefix_grid w (mem_range.mp hw) a hn)
    rw [hz, zero_mul]
  unfold Terminal.cyc at eq
  rw [vanish j k i joff, vanish k i j koff, add_zero, add_zero] at eq
  exact eq

end SkewExistenceAyb.AfterChange
