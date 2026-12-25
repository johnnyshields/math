/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Pure

/-!
# The coefficient tables of `lem:original-stop` and `eq:first-full`

For two connected diagrams with equal cell Schur functions, `X` and `Y` are the difference
matrices of the two headings, and `X'`, `Y'` their coefficients after a common change of variable
`z ↦ φ(z)`.  The tables of `eq:first-lower-data` are

* `C_i^z = Y'_{n-i, i+z}` (`tabC`),
* `Z_i^r = X'_{n-i, i+a+r}` (`tabZ`),
* `X_i(y) = X'_{n-i, i+y-H}` (`tabX`),

an entry with a negative exponent being zero.  `eq:first-full` holds as soon as `X'` vanishes
below the total `n - H` and `Y'` below the total `n`.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K]

/-- The entry of a table at integer exponents, zero at a negative one. -/
def zent (M : ℕ → ℕ → K) (i j : ℤ) : K :=
  if 0 ≤ i ∧ 0 ≤ j then M i.toNat j.toNat else 0

/-- `C_i^z = Y'_{n-i, i+z}`. -/
def tabC (Y : ℕ → ℕ → K) (n z : ℕ) (i : ℤ) : K := zent Y (n - i) (i + z)

/-- `Z_i^r = X'_{n-i, i+a+r}`. -/
def tabZ (X : ℕ → ℕ → K) (n a r : ℕ) (i : ℤ) : K := zent X (n - i) (i + a + r)

/-- `X_i(y) = X'_{n-i, i+y-H}`. -/
def tabX (X : ℕ → ℕ → K) (n H y : ℕ) (i : ℤ) : K := zent X (n - i) (i + y - H)

theorem zent_neg_left (M : ℕ → ℕ → K) {i j : ℤ} (h : i < 0) : zent M i j = 0 :=
  ite_eq_right fun c => absurd c.1 (not_le.2 h)

theorem zent_neg_right (M : ℕ → ℕ → K) {i j : ℤ} (h : j < 0) : zent M i j = 0 :=
  ite_eq_right fun c => absurd c.2 (not_le.2 h)

theorem zent_skew {M : ℕ → ℕ → K} (hM : ∀ i j, M i j = -M j i) (i j : ℤ) :
    zent M i j = -zent M j i := by
  unfold zent
  by_cases h : 0 ≤ i ∧ 0 ≤ j
  · rw [ite_eq_left h, ite_eq_left h.symm, hM]
  · rw [ite_eq_right h, ite_eq_right fun c => h c.symm, neg_zero]

theorem zent_eq_zero {M : ℕ → ℕ → K} {m : ℕ} (hM : ∀ i j, i + j < m → M i j = 0) {i j : ℤ}
    (h : i + j < m) : zent M i j = 0 := by
  unfold zent
  split_ifs with c
  · exact hM _ _ (by omega)
  · rfl

/-- A common substitution preserves skewness. -/
theorem substXY_skew (φ : PowerSeries K) {M : ℕ → ℕ → K} (hM : ∀ i j, M i j = -M j i)
    (i j : ℕ) : substXY φ M i j = -substXY φ M j i := by
  unfold substXY
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [hM p q]
  ring

/-- Sums over two intervals containing the support agree. -/
theorem sum_eq_of_support {f : ℤ → K} {s t : Finset ℤ}
    (h : ∀ u, f u ≠ 0 → u ∈ s ∧ u ∈ t) : ∑ u ∈ s, f u = ∑ u ∈ t, f u := by
  rw [← sum_subset (inter_subset_left : s ∩ t ⊆ s), ← sum_subset (inter_subset_right : s ∩ t ⊆ t)]
  · intro u _ hu
    exact by_contra fun hf => hu (mem_inter.2 (h u hf))
  · intro u _ hu
    exact by_contra fun hf => hu (mem_inter.2 (h u hf))

/-- One cyclic term of `eq:polarized`, gathered at the outer exponent `c` of `Y`. -/
theorem polTerm_eq {X Y : ℕ → ℕ → K} (hY : ∀ i j, Y i j = -Y j i) {N a b c : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) :
    ∑ p ∈ range (b + 1), X a p * Y (b - p) c + ∑ p ∈ range (a + 1), X p b * Y c (a - p)
      = ∑ t ∈ Icc (0 : ℤ) N, zent Y c t * (zent X (a - t) b - zent X a (b - t)) := by
  have key : ∀ (m : ℕ), m ≤ N → ∀ f : ℤ → K, (∀ u, f u ≠ 0 → 0 ≤ u ∧ u ≤ m) →
      ∑ t ∈ Icc (0 : ℤ) N, f t = ∑ p ∈ range (m + 1), f p := by
    intro m hm f hf
    rw [sum_eq_of_support (t := (range (m + 1)).map Nat.castEmbedding) fun u hu => ?_, sum_map]
    · rfl
    obtain ⟨h0, h1⟩ := hf u hu
    refine ⟨mem_Icc.2 ⟨h0, by omega⟩, mem_map.2 ⟨u.toNat, mem_range.2 (by omega), ?_⟩⟩
    change ((u.toNat : ℕ) : ℤ) = u
    omega
  have h1 : ∑ t ∈ Icc (0 : ℤ) N, zent Y c t * zent X (a - t) b
      = ∑ p ∈ range (a + 1), X p b * Y c (a - p) := by
    rw [key a ha _ fun u hu => ?_, ← sum_range_reflect (fun p => X p b * Y c (a - p))]
    · refine sum_congr rfl fun p hp => ?_
      have := mem_range.1 hp
      unfold zent
      rw [ite_eq_left (by omega), ite_eq_left (by omega),
        show ((a : ℤ) - p).toNat = a - p by omega]
      simp only [Int.toNat_natCast]
      rw [show a + 1 - 1 - p = a - p by omega, show a - (a - p) = p by omega, mul_comm]
    · constructor
      · by_contra h
        exact hu (by rw [zent_neg_right Y (by omega), zero_mul])
      · by_contra h
        exact hu (by rw [zent_neg_left X (by omega), mul_zero])
  have h2 : ∑ t ∈ Icc (0 : ℤ) N, zent Y c t * zent X a (b - t)
      = -∑ p ∈ range (b + 1), X a p * Y (b - p) c := by
    rw [key b hb _ fun u hu => ?_, ← sum_range_reflect (fun p => X a p * Y (b - p) c),
      ← sum_neg_distrib]
    · refine sum_congr rfl fun p hp => ?_
      have := mem_range.1 hp
      unfold zent
      rw [ite_eq_left (by omega), ite_eq_left (by omega),
        show ((b : ℤ) - p).toNat = b - p by omega]
      simp only [Int.toNat_natCast]
      rw [show b + 1 - 1 - p = b - p by omega, show b - (b - p) = p by omega, hY p c]
      ring
    · constructor
      · by_contra h
        exact hu (by rw [zent_neg_right Y (by omega), zero_mul])
      · by_contra h
        exact hu (by rw [zent_neg_right X (by omega), mul_zero])
  simp only [mul_sub, sum_sub_distrib]
  rw [h1, h2, sub_neg_eq_add, add_comm]

/-- **The identity at an arbitrary grade.**  For sites with `i + j + l = n + H - w`, the cyclic sum
of `eq:polarized` is the sum of `C_i^z (X_j(w - z) - X_{j+i+z}(w - z))` over `z ≤ w`. -/
theorem graded_identity {X Y : ℕ → ℕ → K} (hX : ∀ i j, X i j = -X j i)
    (hY : ∀ i j, Y i j = -Y j i) {n e H w : ℕ}
    (hXlow : ∀ i j, i + j < n - H → X i j = 0) (hYlow : ∀ i j, i + j < n → Y i j = 0)
    (pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
      (∑ p ∈ range (β + 1), X α p * Y (β - p) γ + ∑ p ∈ range (α + 1), X p β * Y γ (α - p))
        + (∑ p ∈ range (γ + 1), X β p * Y (γ - p) α
          + ∑ p ∈ range (β + 1), X p γ * Y α (β - p))
        + (∑ p ∈ range (α + 1), X γ p * Y (α - p) β
          + ∑ p ∈ range (γ + 1), X p α * Y β (γ - p)) = 0)
    {i j l : ℤ} (hi : -(e : ℤ) ≤ i) (hi' : i ≤ n) (hj : -(e : ℤ) ≤ j) (hj' : j ≤ n)
    (hl : -(e : ℤ) ≤ l) (hl' : l ≤ n) (sum : i + j + l = n + H - w) :
    let new := fun i j : ℤ => ∑ z ∈ range (w + 1),
      tabC Y n z i * (tabX X n H (w - z) j - tabX X n H (w - z) (j + i + z))
    new i j + new j l + new l i = 0 := by
  intro new
  have split : ∀ i j l : ℤ, -(e : ℤ) ≤ i → i ≤ n → i + j + l = n + H - w → j ≤ n → l ≤ n →
      -(e : ℤ) ≤ j → -(e : ℤ) ≤ l →
      ∑ t ∈ Icc (0 : ℤ) (n + e : ℕ), zent Y ((n - i).toNat : ℕ) t
          * (zent X (((n - j).toNat : ℕ) - t) ((n - l).toNat : ℕ)
            - zent X ((n - j).toNat : ℕ) (((n - l).toNat : ℕ) - t))
        = -(new i j) := by
    intro i j l hi hi' hs hj' hl' hj hl
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega)]
    set f : ℤ → K := fun t => zent Y (n - i) t
      * (zent X (n - j - t) (n - l) - zent X (n - j) (n - l - t)) with hf
    have supp : ∀ t, f t ≠ 0 → t ∈ Icc (0 : ℤ) (n + e : ℕ)
        ∧ t ∈ (range (w + 1)).map (Nat.castEmbedding.trans (addLeftEmbedding i)) := by
      intro t ht
      have h0 : 0 ≤ t := by
        by_contra h
        exact ht (by simp only [hf, zent_neg_right Y (show t < 0 by omega), zero_mul])
      have h1 : i ≤ t := by
        by_contra h
        exact ht (by
          simp only [hf]
          rw [zent_eq_zero hYlow (by omega), zero_mul])
      have h2 : t ≤ (n + e : ℕ) := by
        by_contra h
        exact ht (by
          simp only [hf]
          rw [zent_neg_left X (by omega), zent_neg_right X (by omega), sub_zero, mul_zero])
      have h3 : t ≤ i + w := by
        by_contra h
        exact ht (by
          simp only [hf]
          rw [zent_eq_zero hXlow (by omega), zent_eq_zero hXlow (by omega), sub_zero,
            mul_zero])
      refine ⟨mem_Icc.2 ⟨h0, h2⟩, mem_map.2 ⟨(t - i).toNat, mem_range.2 (by omega), ?_⟩⟩
      change i + (((t - i).toNat : ℕ) : ℤ) = t
      omega
    rw [sum_eq_of_support supp, sum_map, ← sum_neg_distrib]
    refine sum_congr rfl fun z hz => ?_
    have := mem_range.1 hz
    change f (i + z) = _
    simp only [hf, tabC, tabX]
    rw [zent_skew hX (n - j - (i + z)) (n - l),
      show (n : ℤ) - j - (i + z) = l + ((w - z : ℕ) : ℤ) - H by omega,
      show (n : ℤ) - l - (i + z) = j + ((w - z : ℕ) : ℤ) - H by omega,
      show (n : ℤ) - (j + i + z) = l + ((w - z : ℕ) : ℤ) - H by omega,
      show j + i + (z : ℤ) + ((w - z : ℕ) : ℤ) - H = n - l by omega,
      zent_skew hX (n - l) (l + ((w - z : ℕ) : ℤ) - H)]
    ring
  have total := pol (n - j).toNat (by omega) (n - l).toNat (by omega) (n - i).toNat (by omega)
  rw [polTerm_eq hY (N := n + e) (by omega) (by omega),
    polTerm_eq hY (N := n + e) (by omega) (by omega),
    polTerm_eq hY (N := n + e) (by omega) (by omega),
    split i j l hi hi' sum hj' hl' hj hl, split j l i hj hj' (by omega) hl' hi' hl hi,
    split l i j hl hl' (by omega) hi' hj' hi hj] at total
  linear_combination -total

/-- **`eq:first-full`** for any two skew tables satisfying `eq:polarized` on the box `N = n + e`,
with `X` vanishing below the total `n - H` and `Y` below the total `n`. -/
theorem first_full_of_polarized {X Y : ℕ → ℕ → K} (hX : ∀ i j, X i j = -X j i)
    (hY : ∀ i j, Y i j = -Y j i) {n e a H r : ℕ}
    (hXlow : ∀ i j, i + j < n - H → X i j = 0) (hYlow : ∀ i j, i + j < n → Y i j = 0)
    (pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
      (∑ p ∈ range (β + 1), X α p * Y (β - p) γ + ∑ p ∈ range (α + 1), X p β * Y γ (α - p))
        + (∑ p ∈ range (γ + 1), X β p * Y (γ - p) α
          + ∑ p ∈ range (β + 1), X p γ * Y α (β - p))
        + (∑ p ∈ range (α + 1), X γ p * Y (α - p) β
          + ∑ p ∈ range (γ + 1), X p α * Y β (γ - p)) = 0)
    {i j l : ℤ} (hi : -(e : ℤ) ≤ i) (hi' : i ≤ n) (hj : -(e : ℤ) ≤ j) (hj' : j ≤ n)
    (hl : -(e : ℤ) ≤ l) (hl' : l ≤ n) (sum : i + j + l = n - (a + r)) :
    let new := fun i j : ℤ => ∑ z ∈ range (r + 1),
      tabC Y n z i * (tabZ X n a (r - z) j - tabZ X n a (r - z) (j + i + z))
    let old := fun i j : ℤ => ∑ y ∈ range (H + a),
      tabX X n H y i
        * (tabC Y n (H + a + r - y) j - tabC Y n (H + a + r - y) (j + i - H + y))
    (new i j + old i j) + (new j l + old j l) + (new l i + old l i) = 0 := by
  intro new old
  -- the older products gathered at the outer exponent of `Y`
  set mid := fun i j l : ℤ => ∑ y ∈ range (H + a),
    tabC Y n (H + a + r - y) i * (tabX X n H y j + tabX X n H y l) with hmid
  have XS := zent_skew hX
  have YS := zent_skew hY
  have split : ∀ i j l : ℤ, -(e : ℤ) ≤ i → i ≤ n → i + j + l = n - (a + r) → j ≤ n → l ≤ n →
      -(e : ℤ) ≤ j → -(e : ℤ) ≤ l →
      ∑ t ∈ Icc (0 : ℤ) (n + e : ℕ), zent Y ((n - i).toNat : ℕ) t
          * (zent X (((n - j).toNat : ℕ) - t) ((n - l).toNat : ℕ)
            - zent X ((n - j).toNat : ℕ) (((n - l).toNat : ℕ) - t))
        = -(new i j) - mid i j l := by
    intro i j l hi hi' hs hj' hl' hj hl
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega)]
    set f : ℤ → K := fun t => zent Y (n - i) t
      * (zent X (n - j - t) (n - l) - zent X (n - j) (n - l - t)) with hf
    have supp : ∀ t, f t ≠ 0 → t ∈ Icc (0 : ℤ) (n + e : ℕ)
        ∧ t ∈ (range (H + a + r + 1)).map
          (Nat.castEmbedding.trans (addLeftEmbedding i)) := by
      intro t ht
      have h0 : 0 ≤ t := by
        by_contra h
        exact ht (by simp only [hf, zent_neg_right Y (show t < 0 by omega), zero_mul])
      have h1 : i ≤ t := by
        by_contra h
        exact ht (by
          simp only [hf]
          rw [zent_eq_zero hYlow (by omega), zero_mul])
      have h2 : t ≤ (n + e : ℕ) := by
        by_contra h
        exact ht (by
          simp only [hf]
          rw [zent_neg_left X (by omega), zent_neg_right X (by omega), sub_zero, mul_zero])
      have h3 : t ≤ i + (H + a + r : ℕ) := by
        by_contra h
        exact ht (by
          simp only [hf]
          rw [zent_eq_zero hXlow (by omega), zent_eq_zero hXlow (by omega), sub_zero,
            mul_zero])
      refine ⟨mem_Icc.2 ⟨h0, h2⟩, mem_map.2 ⟨(t - i).toNat, mem_range.2 (by omega), ?_⟩⟩
      change i + (((t - i).toNat : ℕ) : ℤ) = t
      omega
    rw [sum_eq_of_support supp, sum_map,
      show H + a + r + 1 = (r + 1) + (H + a) by omega, sum_range_add]
    have low : ∑ z ∈ range (r + 1), f (i + z) = -(new i j) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun z hz => ?_
      have := mem_range.1 hz
      simp only [hf, tabC, tabZ]
      rw [show (n : ℤ) - j - (i + z) = n - (j + i + z) by ring,
        show (n : ℤ) - l - (i + z) = j + a + ((r - z : ℕ) : ℤ) by omega,
        show j + i + (z : ℤ) + a + ((r - z : ℕ) : ℤ) = n - l by omega]
      ring
    have high : ∑ y ∈ range (H + a), f (i + ((r + 1 + y : ℕ) : ℤ)) = -(mid i j l) := by
      rw [hmid]
      dsimp only
      rw [← sum_range_reflect (fun y => tabC Y n (H + a + r - y) i
          * (tabX X n H y j + tabX X n H y l)), ← sum_neg_distrib]
      refine sum_congr rfl fun y hy => ?_
      have := mem_range.1 hy
      simp only [hf, tabC, tabX]
      rw [show H + a + r - (H + a - 1 - y) = r + 1 + y by omega,
        show (n : ℤ) - l - (i + ((r + 1 + y : ℕ) : ℤ))
          = j + ((H + a - 1 - y : ℕ) : ℤ) - H by omega,
        XS (n - j - (i + ((r + 1 + y : ℕ) : ℤ))) (n - l),
        show (n : ℤ) - j - (i + ((r + 1 + y : ℕ) : ℤ))
          = l + ((H + a - 1 - y : ℕ) : ℤ) - H by omega]
      ring
    change ∑ z ∈ range (r + 1), f (i + z)
      + ∑ y ∈ range (H + a), f (i + ((r + 1 + y : ℕ) : ℤ)) = _
    rw [low, high, sub_eq_add_neg]
  -- the older products gathered at the outer exponent of `X`
  have partner : ∀ i j l : ℤ, i + j + l = n - (a + r) → ∀ y ∈ range (H + a),
      tabC Y n (H + a + r - y) (j + i - H + y) = -tabC Y n (H + a + r - y) l := by
    intro i j l hs y hy
    have := mem_range.1 hy
    unfold tabC
    rw [YS, show (n : ℤ) - (j + i - H + y) = l + ((H + a + r - y : ℕ) : ℤ) by omega,
      show j + i - H + (y : ℤ) + ((H + a + r - y : ℕ) : ℤ) = n - l by omega]
  have oldeq : ∀ i j l : ℤ, i + j + l = n - (a + r) → old i j
      = ∑ y ∈ range (H + a), tabX X n H y i
        * (tabC Y n (H + a + r - y) j + tabC Y n (H + a + r - y) l) := fun i j l hs =>
    sum_congr rfl fun y hy => by rw [partner i j l hs y hy, sub_neg_eq_add]
  have swap : mid i j l + mid j l i + mid l i j = old i j + old j l + old l i := by
    rw [oldeq i j l sum, oldeq j l i (by omega), oldeq l i j (by omega), hmid]
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  have total := pol (n - j).toNat (by omega) (n - l).toNat (by omega) (n - i).toNat (by omega)
  rw [polTerm_eq hY (N := n + e) (by omega) (by omega),
    polTerm_eq hY (N := n + e) (by omega) (by omega),
    polTerm_eq hY (N := n + e) (by omega) (by omega),
    split i j l hi hi' sum hj' hl' hj hl, split j l i hj hj' (by omega) hl' hi' hl hi,
    split l i j hl hl' (by omega) hi' hj' hi hj] at total
  linear_combination -total - swap

open SkewGluing

variable {F G : Diagram}

/-- **`eq:first-full` from actual words.**  `F`, `G` are connected with equal cell Schur
functions, `φ` is a common change of variable, `X'`, `Y'` the changed differences of the two
headings, with least totals at least `n - H` and `n`. -/
theorem first_full {n e a H r : ℕ} (h : Coequal F G (n + e)) {φ : PowerSeries HField}
    (hφ : PowerSeries.constantCoeff φ = 0)
    (hXlow : ∀ i j, i + j < n - H → substXY φ (ent h.xM) i j = 0)
    (hYlow : ∀ i j, i + j < n → substXY φ (ent h.turn.xM) i j = 0)
    {i j l : ℤ} (hi : -(e : ℤ) ≤ i) (hi' : i ≤ n) (hj : -(e : ℤ) ≤ j) (hj' : j ≤ n)
    (hl : -(e : ℤ) ≤ l) (hl' : l ≤ n) (sum : i + j + l = n - (a + r)) :
    let X' := substXY φ (ent h.xM)
    let Y' := substXY φ (ent h.turn.xM)
    let new := fun i j : ℤ => ∑ z ∈ range (r + 1),
      tabC Y' n z i * (tabZ X' n a (r - z) j - tabZ X' n a (r - z) (j + i + z))
    let old := fun i j : ℤ => ∑ y ∈ range (H + a),
      tabX X' n H y i
        * (tabC Y' n (H + a + r - y) j - tabC Y' n (H + a + r - y) (j + i - H + y))
    (new i j + old i j) + (new j l + old j l) + (new l i + old l i) = 0 := by
  intro X' Y'
  exact first_full_of_polarized (substXY_skew φ h.ent_skew) (substXY_skew φ h.turn.ent_skew)
    hXlow hYlow (fun α hα β hβ γ hγ => polarized_subst hφ (ent h.xM) (ent h.turn.xM)
      (fun a ha b hb c hc => h.polarized ha hb hc) hα hβ hγ) hi hi' hj hj' hl hl' sum

/-- The changed tables of actual words vanish below the total `2`, so the two vanishing
hypotheses of `first_full` hold for every coequal pair when `n ≤ 2`. -/
theorem substXY_ent_low {N : ℕ} (h : Coequal F G N) (φ : PowerSeries HField) {i j : ℕ}
    (hij : i + j < 2) : substXY φ (ent h.xM) i j = 0 := by
  have row : ∀ q, ent h.xM 0 q = 0 := by
    intro q
    unfold ent
    split_ifs
    · exact h.xM_zero_row _
    · rfl
  have col : ∀ p, ent h.xM p 0 = 0 := fun p => by rw [h.ent_skew, row, neg_zero]
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  have := mem_range.1 hp
  have := mem_range.1 hq
  rcases show p = 0 ∨ q = 0 by omega with rfl | rfl
  · rw [row, mul_zero]
  · rw [col, mul_zero]

end SkewExistenceAyb
