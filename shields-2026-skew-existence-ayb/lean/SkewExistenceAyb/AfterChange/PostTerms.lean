/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseData
import SkewExistenceAyb.Terminal.Start
import SkewExistenceAyb.Layers.WholeLayerAnchor

/-!
# The equation on three unexcluded sites

`eq:post-term` in `subsec:after-change`. An older carrier leg would have its complementary
position on the old class and a positive multiple of `P` strictly below that position as
its partner. The first representative of the class is therefore not excluded.
-/

namespace SkewExistenceAyb.AfterChange

open Finset

variable {K : Type*} [Field K]

/-- An unexcluded site has no older carrier term. The other exponent cannot be the zero axis. -/
theorem old_term_eq_zero {X : ℕ → ℕ → K} {N H δ P w : ℕ} {i : ℤ}
    (Pdiff : P ∣ N - H) (HN : H ≤ N) (wold : w < H - δ)
    (old : ∀ a b, a + b < N - δ → X a b ≠ 0 → P ∣ a ∧ P ∣ b)
    (axis : ∀ a, X a 0 = 0) (hi : ¬Excluded P H i) :
    tabX X N H w i = 0 := by
  by_contra ne
  unfold tabX zent at ne
  split_ifs at ne with fits
  · let a := ((N : ℤ) - i).toNat
    let b := (i + w - H).toNat
    have ac : (a : ℤ) = (N : ℤ) - i := Int.toNat_of_nonneg fits.1
    have bc : (b : ℤ) = i + w - H := Int.toNat_of_nonneg fits.2
    change X a b ≠ 0 at ne
    have total : a + b < N - δ := by omega
    obtain ⟨pa, pb⟩ := old a b total ne
    have bp : 0 < b := Nat.pos_of_ne_zero fun eq => ne (by rw [eq]; exact axis a)
    have Pis : (P : ℤ) ∣ i - H := by
      have hm : (P : ℤ) ∣ (N : ℤ) - H := by exact_mod_cast Pdiff
      have ai : (P : ℤ) ∣ (N : ℤ) - i := ac ▸ Int.natCast_dvd_natCast.2 pa
      have e := dvd_sub hm ai
      rwa [show (N : ℤ) - H - (N - i) = i - H by ring] at e
    exact hi ⟨Pis, by have := Nat.le_of_dvd bp pb; omega⟩
  · exact ne rfl

/-- **`eq:post-term`**, in the equivalent sum-of-partners form, in the true box on three
unexcluded sites. `Z` is read at the new total `N - δ`; `W` is read at `N`. -/
theorem post_term_unexcluded {X Y : ℕ → ℕ → K} {N H δ P r : ℕ}
    (Pdiff : P ∣ N - H) (HN : H ≤ N) (hδ : δ ≤ H)
    (hX : ∀ i j, X i j = -X j i) (hY : ∀ i j, Y i j = -Y j i)
    (hXlow : ∀ i j, i + j < N - H → X i j = 0) (hYlow : ∀ i j, i + j < N → Y i j = 0)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      (∑ p ∈ range (b + 1), X a p * Y (b - p) c + ∑ p ∈ range (a + 1), X p b * Y c (a - p))
        + (∑ p ∈ range (c + 1), X b p * Y (c - p) a
          + ∑ p ∈ range (b + 1), X p c * Y a (b - p))
        + (∑ p ∈ range (a + 1), X c p * Y (a - p) b
          + ∑ p ∈ range (c + 1), X p a * Y b (c - p)) = 0)
    (old : ∀ a b, a + b < N - δ → X a b ≠ 0 → P ∣ a ∧ P ∣ b)
    (axis : ∀ a, X a 0 = 0) {i j k : ℤ} (sum : i + j + k = N + δ - r)
    (i0 : 0 ≤ i) (iN : i ≤ N) (j0 : 0 ≤ j) (jN : j ≤ N) (k0 : 0 ≤ k) (kN : k ≤ N)
    (hi : ¬Excluded P H i) (hj : ¬Excluded P H j) (hk : ¬Excluded P H k) :
    ∑ u ∈ range (r + 1), (tabC Y N u i * (tabX X N δ (r - u) j + tabX X N δ (r - u) k)
      + tabC Y N u j * (tabX X N δ (r - u) i + tabX X N δ (r - u) k)
      + tabC Y N u k * (tabX X N δ (r - u) i + tabX X N δ (r - u) j)) = 0 := by
  have e := Terminal.projected_full (e := 0) hX hY hδ hXlow hYlow
    (by simpa only [Nat.add_zero] using pol) (by omega) iN (by omega) jN (by omega) kN sum
  have nz (x y z : ℤ) (hx : ¬Excluded P H x) : ∑ w ∈ range (H - δ),
      tabX X N H w x * (tabC Y N (H - δ + r - w) y + tabC Y N (H - δ + r - w) z) = 0 := by
    refine sum_eq_zero fun w hw => ?_
    rw [old_term_eq_zero Pdiff HN (mem_range.1 hw) old axis hx, zero_mul]
  dsimp only [Terminal.cyc] at e
  rw [nz i j k hi, nz j k i hj, nz k i j hk] at e
  simp only [add_zero] at e
  simpa only [sum_add_distrib, add_comm, add_left_comm, add_assoc] using e

/-- A nonzero post-change term has a positive shift and its landing is the actual skew mate
of the third argument. -/
theorem post_term_fits {X : ℕ → ℕ → K} {N δ r u : ℕ} {i j k : ℤ}
    (axis : ∀ a, X a 0 = 0) (ur : u ≤ r) (total : i + j + k = N + δ - r)
    (active : tabX X N δ u i ≠ 0) :
    0 < i - δ + u ∧ j + (i - δ + u) = (N : ℤ) - (r - u : ℕ) - k := by
  refine ⟨?_, by omega⟩
  unfold tabX zent at active
  split_ifs at active with fit
  · by_contra! notPos
    have zero : i + u - δ = 0 := by omega
    exact active (by rw [zero, Int.toNat_zero, axis])
  · exact (active rfl).elim

/-- The difference form of `eq:post-term` and the sum-of-partners form use the same actual
entries, including at the axis: only reflection, not a cyclic replacement, is used. -/
theorem post_term_eq_difference {X Y : ℕ → ℕ → K} {N δ r u : ℕ} {i j k : ℤ}
    (Y_skew : ∀ a b, Y a b = -Y b a) (ur : u ≤ r) (total : i + j + k = N + δ - r) :
    tabX X N δ u i * (tabC Y N (r - u) j + tabC Y N (r - u) k) =
      tabX X N δ u i * (tabC Y N (r - u) j - tabC Y N (r - u) (j + (i - δ + u))) := by
  have reflected : tabC Y N (r - u) (j + (i - δ + u)) = -tabC Y N (r - u) k := by
    unfold tabC
    rw [zent_skew Y_skew]
    congr 2 <;> omega
  rw [reflected, sub_neg_eq_add]

open SkewGluing in
/-- The unexcluded identity on the coefficients of two words in common normalized variables. -/
theorem post_term_of_words {F G : Diagram} {N H δ P r : ℕ} (h : Coequal F G N)
    {φ : PowerSeries HField} (φ0 : PowerSeries.constantCoeff φ = 0)
    (Pdiff : P ∣ N - H) (HN : H ≤ N) (hδ : δ ≤ H)
    (lowX : ∀ a b, a + b < N - H → ent h.xM a b = 0)
    (lowY : ∀ a b, a + b < N → ent h.turn.xM a b = 0)
    (old : ∀ a b, a + b < N - δ → substXY φ (ent h.xM) a b ≠ 0 → P ∣ a ∧ P ∣ b)
    {i j k : ℤ} (sum : i + j + k = N + δ - r)
    (i0 : 0 ≤ i) (iN : i ≤ N) (j0 : 0 ≤ j) (jN : j ≤ N) (k0 : 0 ≤ k) (kN : k ≤ N)
    (hi : ¬Excluded P H i) (hj : ¬Excluded P H j) (hk : ¬Excluded P H k) :
    let W := tabC (substXY φ (ent h.turn.xM)) N
    let Z := tabX (substXY φ (ent h.xM)) N δ
    ∑ u ∈ range (r + 1), (W u i * (Z (r - u) j + Z (r - u) k)
      + W u j * (Z (r - u) i + Z (r - u) k)
      + W u k * (Z (r - u) i + Z (r - u) j)) = 0 := by
  have row : ∀ j, ent h.xM 0 j = 0 := by
    intro j
    unfold ent
    split_ifs
    · exact h.xM_zero_row _
    · rfl
  have axis : ∀ a, substXY φ (ent h.xM) a 0 = 0 := by
    intro a
    rw [substXY_skew φ h.ent_skew, Layers.substXY_row_zero φ _ row, neg_zero]
  exact post_term_unexcluded Pdiff HN hδ (substXY_skew φ h.ent_skew)
    (substXY_skew φ h.turn.ent_skew) (fun _ _ => substXY_eq_zero lowX)
    (fun _ _ => substXY_eq_zero lowY)
    (fun a ha b hb c hc => polarized_subst φ0 _ _
      (fun _ hu _ hv _ hw => h.polarized hu hv hw) ha hb hc)
    old axis sum i0 iN j0 jN k0 kN hi hj hk

end SkewExistenceAyb.AfterChange
