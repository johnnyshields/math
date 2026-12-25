/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Polarization
import SkewExistenceAyb.Boundary.Pure

/-!
# The equation `eq:minimum-products` on a coefficient box

`subsec:equal-head`, and `subsec:shifted-axis` for the layer at `n`: the cubic `eq:polarized`
restricted to the box of side `B`, read on the lists `x_i^u = X_{B-i, i+u}` and
`W_v(j) = Y_{B-j, j+v}`.  A position is admissible when the carrier has no entry of total below
`B` in its row: the positions off the carrier divisor, and the literal zero.
-/

namespace SkewExistenceAyb.Shifted

open Finset

variable {X Y : ℕ → ℕ → HField} {B : ℕ}

/-- The carrier list `x_i^u = X_{B-i, i+u}`. -/
def carrierList (X : ℕ → ℕ → HField) (B u i : ℕ) : HField := X (B - i) (i + u)

/-- The opposite list `W_v(j) = Y_{B-j, j+v}`. -/
def oppositeList (Y : ℕ → ℕ → HField) (B v j : ℕ) : HField := Y (B - j) (j + v)

/-- No entry of total below `B` in the row of the position `i`. -/
def Admissible (X : ℕ → ℕ → HField) (B i : ℕ) : Prop := ∀ b, B - i + b < B → X (B - i) b = 0

/-- The positions off the carrier divisor, and the literal zero, are admissible when the entries
of total below `B` have both indices on `p` and `p ∣ B`. -/
theorem admissible_of_strict {p i : ℕ}
    (strict : ∀ a b, a + b < B → X a b ≠ 0 → p ∣ a ∧ p ∣ b) (pB : p ∣ B) (iB : i ≤ B)
    (off : i = 0 ∨ ¬p ∣ i) : Admissible X B i := by
  intro b hb
  by_contra ne
  obtain ⟨a, -⟩ := strict _ _ hb ne
  rcases off with rfl | off
  · omega
  · apply off
    have := Nat.dvd_sub pB a
    rwa [Nat.sub_sub_self iB] at this

/-- One half of a cyclic coefficient of `eq:polarized` on admissible positions. -/
private theorem polTerm_box (skX : ∀ i j, X i j = -X j i)
    (vY : ∀ i j, i + j < B → Y i j = 0) {n i j k : ℕ} (hs : i + j + k + n = B)
    (vi : Admissible X B i) (vj : Admissible X B j) :
    polTerm X Y (B - i) (B - j) (B - k)
      = ∑ u ∈ range (n + 1),
          (carrierList X B u i * oppositeList Y B (n - u) (i + j + u)
            - carrierList X B u j * oppositeList Y B (n - u) k) := by
  have cut : ∀ (L s : ℕ) (f : ℕ → HField), s + n ≤ L → (∀ q < s, f q = 0) →
      (∀ q ≤ L, s + n < q → f q = 0) →
      ∑ q ∈ range (L + 1), f q = ∑ u ∈ range (n + 1), f (s + u) := by
    intro L s f hL low high
    have h1 : ∑ q ∈ range (s + (n + 1)), f q = ∑ q ∈ range (L + 1), f q := by
      refine sum_subset (range_mono (by omega)) fun q hq hq' => ?_
      rw [mem_range] at hq hq'
      exact high q (by omega) (by omega)
    rw [← h1, sum_range_add, sum_eq_zero fun q hq => low q (mem_range.1 hq), zero_add]
  rw [polTerm, sum_sub_distrib, sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [cut (B - j) i _ (by omega) (fun q hq => by rw [vi q (by omega), zero_mul])
      (fun q hq h => by rw [vY (B - j - q) (B - k) (by omega), mul_zero])]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    unfold carrierList oppositeList
    congr 2 <;> omega
  · rw [cut (B - i) j _ (by omega)
      (fun q hq => by rw [skX, vj q (by omega), neg_zero, zero_mul])
      (fun q hq h => by rw [vY (B - k) (B - i - q) (by omega), mul_zero])]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    unfold carrierList oppositeList
    rw [skX (j + u), neg_mul]
    congr 3; omega

/-- **`eq:minimum-products`**: on three admissible positions with `i + j + k = B - n`,
`∑_{u ≤ n} ∑_cyc x_i^u (W_{n-u}(j) - W_{n-u}(j + i + u)) = 0`. -/
theorem minimum_products (skX : ∀ i j, X i j = -X j i)
    (pol : ∀ a ≤ B, ∀ b ≤ B, ∀ c ≤ B,
      polTerm X Y a b c + polTerm X Y b c a + polTerm X Y c a b = 0)
    (vY : ∀ i j, i + j < B → Y i j = 0) {n i j k : ℕ} (hs : i + j + k + n = B)
    (vi : Admissible X B i) (vj : Admissible X B j) (vk : Admissible X B k) :
    ∑ u ∈ range (n + 1),
      (carrierList X B u i * (oppositeList Y B (n - u) j - oppositeList Y B (n - u) (j + i + u))
        + carrierList X B u j
            * (oppositeList Y B (n - u) k - oppositeList Y B (n - u) (k + j + u))
        + carrierList X B u k
            * (oppositeList Y B (n - u) i - oppositeList Y B (n - u) (i + k + u))) = 0 := by
  have h := pol (B - i) (by omega) (B - j) (by omega) (B - k) (by omega)
  rw [polTerm_box skX vY (n := n) hs vi vj, polTerm_box skX vY (n := n) (by omega) vj vk,
    polTerm_box skX vY (n := n) (by omega) vk vi, ← sum_add_distrib, ← sum_add_distrib] at h
  rw [← neg_eq_zero, ← sum_neg_distrib, ← h]
  refine sum_congr rfl fun u _ => ?_
  rw [show j + i + u = i + j + u by ring, show k + j + u = j + k + u by ring,
    show i + k + u = k + i + u by ring]
  ring

open SkewGluing in
/-- `eq:minimum-products` for a coequal pair, after any substitution `z + ...`, on every box of
side at most the span. -/
theorem minimum_products_coequal {F G : Diagram} {N : ℕ} (h : Coequal F G N)
    {φ : PowerSeries HField} (hφ : PowerSeries.constantCoeff φ = 0) (BN : B ≤ N)
    (vY : ∀ i j, i + j < B → substXY φ (ent h.turn.xM) i j = 0) {n i j k : ℕ}
    (hs : i + j + k + n = B) (vi : Admissible (substXY φ (ent h.xM)) B i)
    (vj : Admissible (substXY φ (ent h.xM)) B j) (vk : Admissible (substXY φ (ent h.xM)) B k) :
    ∑ u ∈ range (n + 1),
      (carrierList (substXY φ (ent h.xM)) B u i
          * (oppositeList (substXY φ (ent h.turn.xM)) B (n - u) j
              - oppositeList (substXY φ (ent h.turn.xM)) B (n - u) (j + i + u))
        + carrierList (substXY φ (ent h.xM)) B u j
          * (oppositeList (substXY φ (ent h.turn.xM)) B (n - u) k
              - oppositeList (substXY φ (ent h.turn.xM)) B (n - u) (k + j + u))
        + carrierList (substXY φ (ent h.xM)) B u k
          * (oppositeList (substXY φ (ent h.turn.xM)) B (n - u) i
              - oppositeList (substXY φ (ent h.turn.xM)) B (n - u) (i + k + u))) = 0 := by
  refine minimum_products (fun a b => ?_) (fun a ha b hb c hc => ?_) vY hs vi vj vk
  · unfold substXY
    rw [Finset.sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [h.ent_skew p q]
    ring
  · exact polarized_subst (φ := φ) hφ (ent h.xM) (ent h.turn.xM) (N := N)
      (fun a ha b hb c hc => h.polarized ha hb hc) (ha.trans BN) (hb.trans BN) (hc.trans BN)

end SkewExistenceAyb.Shifted
