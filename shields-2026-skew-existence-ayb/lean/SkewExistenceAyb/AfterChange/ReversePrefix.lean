/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Terminal.Start
import SkewExistenceAyb.History.Equation

/-!
# The last old total in the reverse clock

In `subsec:reverse-clock`, the carrier may already have an entry at or beyond the new pulse
at the last tested total. Only its product with the opposite table is removed. Positive
opposite grades through the overrun vanish, and the remaining homogeneous product is
canceled as a cyclic sum. This does not assert grid support of the current carrier layer.
-/

namespace SkewExistenceAyb.AfterChange

open Finset SkewExistenceAyb

variable {K : Type*} [Field K]

/-- The part of the reverse-clock coefficient identity strictly before the carrier pulse. -/
def oldPrefixTerm (X Y : ℕ → ℕ → K) (N H δ s : ℕ) (i j k : ℤ) : K :=
  ∑ w ∈ range (H - δ),
    tabX X N H w i * (tabC Y N (H - δ + s - w) j + tabC Y N (H - δ + s - w) k)

/-- At the last old total, only the leading opposite layer can multiply a carrier term at or
beyond the pulse. If that homogeneous product cancels, the old equation holds on its own. -/
theorem reverse_prefix_of_homogeneous_zero {X Y : ℕ → ℕ → K} {N H δ s : ℕ}
    (hδ : δ ≤ H) (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (lowX : ∀ a b, a + b < N - H → X a b = 0)
    (lowY : ∀ a b, a + b < N → Y a b = 0)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      (∑ t ∈ range (b + 1), X a t * Y (b - t) c + ∑ t ∈ range (a + 1), X t b * Y c (a - t))
        + (∑ t ∈ range (c + 1), X b t * Y (c - t) a + ∑ t ∈ range (b + 1), X t c * Y a (b - t))
        + (∑ t ∈ range (a + 1), X c t * Y (a - t) b + ∑ t ∈ range (c + 1), X t a * Y b (c - t)) = 0)
    {i j k : ℤ} (total : i + j + k = N + δ - s)
    (i0 : 0 ≤ i) (iN : i ≤ N) (j0 : 0 ≤ j) (jN : j ≤ N) (k0 : 0 ≤ k) (kN : k ≤ N)
    (paid : ∀ u, 0 < u → u ≤ s → ∀ z : ℤ, tabC Y N u z = 0)
    (homogeneous : Terminal.cyc
      (fun a b c => tabC Y N 0 a * (tabX X N δ s b + tabX X N δ s c)) i j k = 0) :
    Terminal.cyc (oldPrefixTerm X Y N H δ s) i j k = 0 := by
  have full := Terminal.projected_full (e := 0) skX skY hδ lowX lowY
    (by simpa only [Nat.add_zero] using pol) (by omega) iN (by omega) jN (by omega) kN total
  have front (a b c : ℤ) :
      (∑ u ∈ range (s + 1), tabC Y N u a * (tabX X N δ (s - u) b + tabX X N δ (s - u) c)) =
        tabC Y N 0 a * (tabX X N δ s b + tabX X N δ s c) := by
    rw [sum_eq_single_of_mem 0 (mem_range.2 (by omega)), Nat.sub_zero]
    intro u hu ne
    rw [paid u (Nat.pos_of_ne_zero ne) (by have := mem_range.1 hu; omega), zero_mul]
  dsimp only [Terminal.cyc] at full homogeneous
  rw [front i j k, front j k i, front k i j] at full
  unfold Terminal.cyc oldPrefixTerm
  linear_combination full - homogeneous

/-- On a gridded opposite site, the other two legs of a completed layer are skew partners
modulo the layer period. Thus its homogeneous product vanishes on each cyclic leg. -/
theorem homogeneous_zero_of_periodic_layer (B Z f : ℤ → K) {d total i j k : ℤ}
    (sum : i + j + k = total) (grid : ∀ a, B a ≠ 0 → d ∣ a)
    (odd : ∀ a, f (total - a) = -f a)
    (period : ∀ a b, d ∣ a - b → f a = f b)
    (fit_i : Z i = f i) (fit_j : Z j = f j) (fit_k : Z k = f k) :
    Terminal.cyc (fun a b c => B a * (Z b + Z c)) i j k = 0 := by
  have leg {a b c : ℤ} (sum' : a + b + c = total) (fit_b : Z b = f b) (fit_c : Z c = f c) :
      B a * (Z b + Z c) = 0 := by
    by_cases h : B a = 0
    · rw [h, zero_mul]
    have eq : f c = f (total - b) :=
      period _ _ (by simpa only [show c - (total - b) = -a by omega, dvd_neg] using grid a h)
    rw [fit_b, fit_c, eq, odd, add_neg_cancel, mul_zero]
  dsimp only [Terminal.cyc]
  rw [leg sum fit_j fit_k, leg (by omega) fit_k fit_i, leg (by omega) fit_i fit_j]
  simp only [add_zero]

/-- At exactly the carrier pulse, a completed odd profile cancels the leading product.
The resulting strict-prefix equation requires no previously settled positive grades. -/
theorem reverse_prefix_at_pulse {X₀ X Y : ℕ → ℕ → HField} {N H δ : ℕ} {d : ℤ}
    (facts : History.ArrayFacts N (N - H) N X₀ X Y) (hδ : δ ≤ H)
    (grid : ∀ a : ℤ, tabC Y N 0 a ≠ 0 → d ∣ a)
    {f : ℤ → HField} (odd : ∀ a, f (δ - a) = -f a)
    (period : ∀ a b, d ∣ a - b → f a = f b) (dN : d ∣ (N : ℤ))
    (profile : ∀ a : ℤ, 0 ≤ a → a ≤ N → tabX X N δ 0 a = f a)
    {i j k : ℤ} (sum : i + j + k = N + δ)
    (i0 : 0 ≤ i) (iN : i ≤ N) (j0 : 0 ≤ j) (jN : j ≤ N) (k0 : 0 ≤ k) (kN : k ≤ N) :
    Terminal.cyc (oldPrefixTerm X Y N H δ 0) i j k = 0 := by
  apply reverse_prefix_of_homogeneous_zero hδ facts.X_skew facts.Y_skew facts.X_below facts.Y_below
    (fun a ha b hb c hc => by simpa only [polTerm] using facts.polarized a ha b hb c hc)
    (by simpa only [Nat.cast_zero, sub_zero] using sum) i0 iN j0 jN k0 kN
  · omega
  · refine homogeneous_zero_of_periodic_layer _ _ f sum grid (fun a => ?_) period
      (profile i i0 iN) (profile j j0 jN) (profile k k0 kN)
    rw [period ((N : ℤ) + δ - a) (δ - a) (by convert dN using 1; ring), odd]

/-- The overrun is smaller than both the pulse reach and the current reverse grade.
All earlier totals in this progression lie strictly before the pulse. -/
theorem reverse_prefix_overrun {U r H δ P : ℕ} (hδ : δ ≤ H) (δP : δ < P)
    (old : U < H - δ) (last : U + r < H) (pulse : H - δ ≤ U + r) :
    U + r - (H - δ) < δ ∧ U + r - (H - δ) < r ∧ U + r - P < H - δ := by omega

/-- If the already settled reverse grades are on both axes, every positive overrun
grade vanishes on the true padded reading. -/
theorem reverse_prefix_paid_of_grid {Y : ℕ → ℕ → K} {N d s : ℕ} (dN : d ∣ N) (sd : s < d)
    (grid : ∀ u, 0 < u → u ≤ s → ∀ a b, a + b = N + u → Y a b ≠ 0 → d ∣ a ∧ d ∣ b) :
    ∀ u, 0 < u → u ≤ s → ∀ i : ℤ, tabC Y N u i = 0 := by
  intro u u0 us i
  by_contra ne
  unfold tabC zent at ne
  split_ifs at ne with fit
  · have total : ((N : ℤ) - i).toNat + (i + u).toNat = N + u := by omega
    obtain ⟨da, db⟩ := grid u u0 us _ _ total ne
    have du : d ∣ u := (Nat.dvd_add_right dN).1 (total ▸ dvd_add da db)
    exact (not_le_of_gt (us.trans_lt sd)) (Nat.le_of_dvd u0 du)
  · exact ne rfl

/-- The remaining equation on a normalized reverse-clock comparison after the pulse.
Earlier settled support pays the positive overrun terms. Only the homogeneous product
at the tested total still needs cancellation. -/
theorem reverse_prefix_of_arrays {X₀ X Y : ℕ → ℕ → HField} {N H δ U r d : ℕ}
    (facts : History.ArrayFacts N (N - H) N X₀ X Y) (hδ : δ ≤ H)
    (old : U < H - δ) (last : U + r < H) (pulse : H - δ ≤ U + r)
    (δd : δ < d) (dN : d ∣ N)
    (grid : ∀ u, 0 < u → u < r → ∀ a b, a + b = N + u → Y a b ≠ 0 → d ∣ a ∧ d ∣ b)
    {i j k : ℤ} (total : i + j + k = N + δ - (U + r - (H - δ) : ℕ))
    (i0 : 0 ≤ i) (iN : i ≤ N) (j0 : 0 ≤ j) (jN : j ≤ N) (k0 : 0 ≤ k) (kN : k ≤ N)
    (homogeneous : Terminal.cyc
      (fun a b c => tabC Y N 0 a *
        (tabX X N δ (U + r - (H - δ)) b + tabX X N δ (U + r - (H - δ)) c)) i j k = 0) :
    Terminal.cyc (oldPrefixTerm X Y N H δ (U + r - (H - δ))) i j k = 0 := by
  obtain ⟨sδ, sr, -⟩ := reverse_prefix_overrun hδ δd old last pulse
  apply reverse_prefix_of_homogeneous_zero hδ facts.X_skew facts.Y_skew facts.X_below facts.Y_below
    (fun a ha b hb c hc => by simpa only [polTerm] using facts.polarized a ha b hb c hc)
    total i0 iN j0 jN k0 kN _ homogeneous
  exact reverse_prefix_paid_of_grid dN (sδ.trans δd)
    (fun u u0 us => grid u u0 (us.trans_lt sr))

end SkewExistenceAyb.AfterChange
