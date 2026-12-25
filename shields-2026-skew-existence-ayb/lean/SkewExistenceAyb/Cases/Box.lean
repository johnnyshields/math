/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-existence-ayb/lean/SkewExistenceAyb/Top/Bridge.lean (lists on two arrays)
import SkewExistenceAyb.Top.Bridge


/-!
# The lists `eq:full-lists` on two abstract arrays

`subsec:full-coordinates` for skew arrays `X₀`, `Y₀` satisfying `eq:polarized` on a box of side
`N`: the normalizing substitution and `eq:full-sum`.  The arrays need not come from a coequal
pair of span `N`; `subsec:no-drop` uses the box of the first total.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Matrix Function Finset SkewExistenceAyb.Top
open PowerSeries (coeff X)

variable {N : ℕ} (X₀ Y₀ : ℕ → ℕ → HField)

/-! ## The substitution -/

/-- A substitution `z + O(z^2)` clearing `X'_{N-q,q+u}` for `0 < u < p`. -/
theorem box_normalization (skX : ∀ i j, X₀ i j = -X₀ j i) (vX : VanishesBelow X₀ N N)
    {p q : ℕ} (hq0 : 0 < q) (hqN : q ≤ N) (hpq : p ∣ q) (hpN : p ∣ N)
    (hq : diagList (X₀) N q ≠ 0)
    (grid : ∀ i ≤ N, diagList (X₀) N i ≠ 0 → p ∣ i) :
    ∃ φ : PowerSeries HField, PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      ∀ u, 0 < u → u < p → substXY φ (X₀) (N - q) (q + u) = 0 := by
  have vX' : ∀ i j, i + j < N → X₀ i j = 0 := fun i j hij =>
    vX i j (by omega) (by omega) hij
  have hM : X₀ (N - q) q ≠ 0 := by
    rw [skX, neg_ne_zero]
    rwa [diagList, ite_eq_left hqN] at hq
  -- the entries of total `N` which a change at degree `r + 1` can see vanish
  have hsrc : ∀ r, 0 < r → r < p → r ≤ N - q → X₀ (N - q - r) (q + r) = 0 := by
    intro r hr0 hrp hr
    by_contra c
    have h1 : diagList (X₀) N (N - q - r) ≠ 0 := by
      rw [diagList, ite_eq_left (by omega), show N - (N - q - r) = q + r by omega]
      exact c
    have h2 := grid _ (by omega) h1
    have h3 : p ∣ r := by
      have h4 := Nat.dvd_sub (Nat.dvd_sub hpN hpq) h2
      rwa [show N - q - (N - q - r) = r by omega] at h4
    exact absurd (Nat.le_of_dvd hr0 h3) (by omega)
  have main : ∀ k, ∃ φ : PowerSeries HField, PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      ∀ u, 0 < u → u ≤ k → u < p → substXY φ (X₀) (N - q) (q + u) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨X, PowerSeries.constantCoeff_X, by simp, fun u hu hu' => by omega⟩
    | succ k ih =>
      obtain ⟨φ, h0, h1, hz⟩ := ih
      by_cases hk : k + 1 < p
      swap
      · exact ⟨φ, h0, h1, fun u hu _ hup => hz u hu (by omega) hup⟩
      set δ : HField := -substXY φ (X₀) (N - q) (q + (k + 1))
        / ((q : HField) * X₀ (N - q) q) with hδ
      set ψ : PowerSeries HField := φ + PowerSeries.monomial (k + 2) δ with hψ
      have hcoeff : ∀ j, j ≠ k + 2 → coeff j ψ = coeff j φ := fun j hj => by
        rw [hψ, map_add, PowerSeries.coeff_monomial, ite_eq_right hj, add_zero]
      have hψ0 : PowerSeries.constantCoeff ψ = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff 0 (by omega),
          PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
      have hψ1 : coeff 1 ψ = 1 := by rw [hcoeff 1 (by omega), h1]
      refine ⟨ψ, hψ0, hψ1, fun u hu huk hup => ?_⟩
      rcases lt_or_eq_of_le huk with huk | rfl
      · have := substXY_fresh (φ := ψ) (ψ := φ) hψ0 h0 hψ1 h1 (r := u) hu (δ := 0)
          (fun j hj => hcoeff j (by omega)) (by rw [add_zero, hcoeff _ (by omega)])
          (M := X₀) (m := N) (Q := q) hqN vX' (hsrc u hu hup)
        rw [zero_mul, zero_mul, sub_eq_zero] at this
        rw [this]
        exact hz u hu (by omega) hup
      · have := substXY_fresh (φ := ψ) (ψ := φ) hψ0 h0 hψ1 h1 (r := k + 1) hu (δ := δ)
          (fun j hj => hcoeff j (by omega))
          (by rw [hψ, map_add, PowerSeries.coeff_monomial_same])
          (M := X₀) (m := N) (Q := q) hqN vX' (hsrc _ hu hup)
        have hq' : (q : HField) ≠ 0 := Nat.cast_ne_zero.2 hq0.ne'
        have e : δ * (q : HField) * X₀ (N - q) q
            = -substXY φ (X₀) (N - q) (q + (k + 1)) := by
          rw [mul_assoc, hδ, div_mul_cancel₀ _ (mul_ne_zero hq' hM)]
        rw [e] at this
        linear_combination this
  obtain ⟨φ, h0, h1, hz⟩ := main p
  exact ⟨φ, h0, h1, fun u hu hup => hz u hu hup.le hup⟩

/-! ## The lists -/

/-- `x^u_i = X'_{N-i,i+u}`, zero when an exponent leaves `[0, N]`. -/
noncomputable def boxX (X₀ : ℕ → ℕ → HField) (N : ℕ) (φ : PowerSeries HField) (u : ℕ) (i : ℤ) :
  HField :=
  if 0 ≤ i ∧ i ≤ N ∧ i + u ≤ N then substXY φ (X₀) (N - i).toNat (i + u).toNat else 0

/-- `y^v_i = Y'_{N-i,i+v-H}`, zero when an exponent leaves `[0, N]`. -/
noncomputable def boxY (Y₀ : ℕ → ℕ → HField) (N : ℕ) (φ : PowerSeries HField) (H v : ℕ) (i : ℤ)
  : HField :=
  if 0 ≤ i ∧ i ≤ N ∧ (H : ℤ) ≤ i + v ∧ i + v - H ≤ N then
    substXY φ (Y₀) (N - i).toNat (i + v - H).toNat
  else 0

/-- A substitution of a skew array is skew. -/
private theorem substXY_skew {φ : PowerSeries HField} {M : ℕ → ℕ → HField}
    (hM : ∀ i j, M i j = -M j i) (i j : ℕ) : substXY φ M i j = -substXY φ M j i := by
  rw [substXY, substXY, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [hM]
  ring

/-- Vanishing rows of `M` below `q` stay vanishing. -/
theorem substXY_row {φ : PowerSeries HField} {M : ℕ → ℕ → HField} {q : ℕ}
    (hM : ∀ i < q, ∀ j, M i j = 0) {i : ℕ} (hi : i < q) (j : ℕ) : substXY φ M i j = 0 :=
  sum_eq_zero fun a ha => sum_eq_zero fun b _ => by
    have := mem_range.1 ha
    rw [hM a (by omega), mul_zero]

theorem boxX_skew (skX : ∀ i j, X₀ i j = -X₀ j i) (φ : PowerSeries HField) (u : ℕ) (i : ℤ) :
    boxX X₀ N φ u (N - u - i) = -boxX X₀ N φ u i := by
  unfold boxX
  by_cases hc : 0 ≤ i ∧ i ≤ N ∧ i + u ≤ N
  · rw [ite_eq_left (by omega), ite_eq_left hc, substXY_skew skX]
    congr 3 <;> omega
  · rw [ite_eq_right (by omega), ite_eq_right hc, neg_zero]

theorem boxY_skew (skY : ∀ i j, Y₀ i j = -Y₀ j i) (φ : PowerSeries HField) (H v : ℕ) (i : ℤ) :
    boxY Y₀ N φ H v (N + H - v - i) = -boxY Y₀ N φ H v i := by
  unfold boxY
  by_cases hc : 0 ≤ i ∧ i ≤ N ∧ (H : ℤ) ≤ i + v ∧ i + v - H ≤ N
  · rw [ite_eq_left (by omega), ite_eq_left hc, substXY_skew skY]
    congr 3 <;> omega
  · rw [ite_eq_right (by omega), ite_eq_right hc, neg_zero]

/-- One half of a cyclic coefficient of `eq:polarized`, in the lists. -/
private theorem polTerm_lists (skX : ∀ i j, X₀ i j = -X₀ j i) {φ : PowerSeries HField} {n H : ℕ}
    (hH : n + H = N) (vX : ∀ i j, i + j < N → substXY φ (X₀) i j = 0)
    (vY : ∀ i j, i + j < n → substXY φ (Y₀) i j = 0)
    {r a j k : ℕ} (ha : a ≤ N) (hj : j ≤ N) (hk : k ≤ N) (hsum : a + j + k + r = N + H) :
    polTerm (substXY φ (X₀)) (substXY φ (Y₀)) (N - a) (N - j) (N - k)
      = ∑ u ∈ range (r + 1),
          (boxX X₀ N φ u a * boxY Y₀ N φ H (r - u) (j + a + u)
            - boxX X₀ N φ u j * boxY Y₀ N φ H (r - u) k) := by
  set X' := substXY φ (X₀) with hX'
  set Y' := substXY φ (Y₀) with hY'
  rw [sum_sub_distrib, sub_eq_add_neg, polTerm]
  have key : ∀ (L s : ℕ) (g f : ℕ → HField), L + 1 ≤ s + (N + r + 1) → (∀ p < s, g p = 0) →
      (∀ u ≤ r, f u = if s + u ≤ L then g (s + u) else 0) →
      (∀ u, r < u → s + u ≤ L → g (s + u) = 0) →
      ∑ p ∈ range (L + 1), g p = ∑ u ∈ range (r + 1), f u := by
    intro L s g f hL hg hf hg0
    have h1 : ∑ p ∈ range (L + 1), g p
        = ∑ p ∈ range (s + (N + r + 1)), if p ≤ L then g p else 0 := by
      rw [← sum_subset (range_mono hL)]
      · exact sum_congr rfl fun p hp => (ite_eq_left (by have := mem_range.1 hp; omega)).symm
      · intro p _ hp
        rw [mem_range] at hp
        exact ite_eq_right (by omega)
    have h2 : ∑ p ∈ range s, (if p ≤ L then g p else 0) = 0 :=
      sum_eq_zero fun p hp => by rw [hg p (mem_range.1 hp), ite_self]
    have h3 : ∑ u ∈ range (r + 1), f u
        = ∑ u ∈ range (r + 1), if s + u ≤ L then g (s + u) else 0 :=
      sum_congr rfl fun u hu => hf u (by have := mem_range.1 hu; omega)
    rw [h1, sum_range_add, h2, zero_add, h3]
    symm
    refine sum_subset (range_mono (by omega)) fun u _ hu => ?_
    rw [mem_range] at hu
    split_ifs with hc
    · exact hg0 u (by omega) hc
    · rfl
  congr 1
  · refine key (N - j) a (fun p => X' (N - a) p * Y' (N - j - p) (N - k))
      (fun u => boxX X₀ N φ u a * boxY Y₀ N φ H (r - u) (j + a + u)) (by omega)
      (fun p hp => by rw [vX _ _ (by omega), zero_mul]) (fun u hu => ?_) (fun u hu hc => ?_)
    · unfold boxX boxY
      rw [← hX', ← hY']
      by_cases hc : a + u ≤ N - j
      · rw [ite_eq_left hc, ite_eq_left (by omega), ite_eq_left (by omega)]
        congr 2 <;> omega
      · rw [ite_eq_right hc]
        refine mul_eq_zero_of_right _ (ite_eq_right (by omega))
    · exact mul_eq_zero_of_right _ (vY _ _ (by omega))
  · rw [← sum_neg_distrib]
    refine key (N - a) j (fun p => X' p (N - j) * Y' (N - k) (N - a - p))
      (fun u => -(boxX X₀ N φ u j * boxY Y₀ N φ H (r - u) k)) (by omega)
      (fun p hp => by rw [vX _ _ (by omega), zero_mul]) (fun u hu => ?_) (fun u hu hc => ?_)
    · unfold boxX boxY
      rw [← hX', ← hY']
      by_cases hc : j + u ≤ N - a
      · rw [ite_eq_left hc, ite_eq_left (by omega), ite_eq_left (by omega), hX',
          substXY_skew skX (j + u), neg_mul]
        congr 4 <;> omega
      · rw [ite_eq_right hc, neg_eq_zero]
        refine mul_eq_zero_of_right _ (ite_eq_right (by omega))
    · exact mul_eq_zero_of_right _ (vY _ _ (by omega))

/-- **`eq:full-sum`.** -/
theorem box_full_sum (skX : ∀ i j, X₀ i j = -X₀ j i)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ e ≤ N,
      polTerm X₀ Y₀ a b e + polTerm X₀ Y₀ b e a + polTerm X₀ Y₀ e a b = 0)
    {φ : PowerSeries HField}
    (hφ : PowerSeries.constantCoeff φ = 0) {n H : ℕ} (hH : n + H = N)
    (vX : ∀ i j, i + j < N → substXY φ (X₀) i j = 0)
    (vY : ∀ i j, i + j < n → substXY φ (Y₀) i j = 0)
    {r : ℕ} {a j k : ℤ} (ha0 : 0 ≤ a) (ha : a ≤ N) (hj0 : 0 ≤ j) (hj : j ≤ N) (hk0 : 0 ≤ k)
    (hk : k ≤ N) (hsum : a + j + k = N + H - r) :
    ∑ u ∈ range (r + 1),
      (boxX X₀ N φ u a * (boxY Y₀ N φ H (r - u) j - boxY Y₀ N φ H (r - u) (j + a + u))
        + boxX X₀ N φ u j * (boxY Y₀ N φ H (r - u) k - boxY Y₀ N φ H (r - u) (k + j + u))
        + boxX X₀ N φ u k * (boxY Y₀ N φ H (r - u) a - boxY Y₀ N φ H (r - u) (a + k + u))) = 0 := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  have ha' : a ≤ N := by omega
  have hj' : j ≤ N := by omega
  have hk' : k ≤ N := by omega
  have hpol := polarized_subst (φ := φ) hφ (X₀) (Y₀) (N := N)
    pol
    (a := N - a) (b := N - j) (c := N - k) (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _)
  change polTerm (substXY φ (X₀)) (substXY φ (Y₀)) (N - a) (N - j) (N - k)
    + polTerm (substXY φ (X₀)) (substXY φ (Y₀)) (N - j) (N - k) (N - a)
    + polTerm (substXY φ (X₀)) (substXY φ (Y₀)) (N - k) (N - a) (N - j)
    = 0 at hpol
  rw [polTerm_lists X₀ Y₀ skX hH vX vY (r := r) ha' hj' hk' (by omega),
    polTerm_lists X₀ Y₀ skX hH vX vY (r := r) hj' hk' ha' (by omega),
    polTerm_lists X₀ Y₀ skX hH vX vY (r := r) hk' ha' hj' (by omega),
    ← sum_add_distrib, ← sum_add_distrib] at hpol
  rw [← neg_eq_zero, ← sum_neg_distrib, ← hpol]
  exact sum_congr rfl fun u _ => by ring

end SkewExistenceAyb.Induction
