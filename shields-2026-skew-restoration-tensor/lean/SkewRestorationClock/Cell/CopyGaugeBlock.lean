/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyGaugeBlock.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyGauge
import SkewRestorationClock.Operators.HeadBlocks

/-!
# The gauge of the head blocks of a cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal
head» (`lem:cell-blocks`, `eq:free-first`).

* `head_block_gauge_free`: a head with both cuts, `w < p`, has the same principal block of
  `M_{1/U} L M_{HU}` for every input `U` with the same coefficients through `w`; in particular for
  the board input `U` and the cell input `U_A` when they agree below `p` (first-window equality).
* `properP_terminal_entry`: the terminal block of the board-gauge projection `properP` of a cell
  `[g, y]`, `y = g + p + w`, `w < p`, is that of the cell-gauge projection `pCell` plus
  `sum_{m <= i} d_m P_A[g + i - m, g + p + j]`, `d_m = [z^{p+m}] U_A / U`; the correction is
  `d * cross`, `cross` the first-head rows against the last-head columns of `pCell`.
* `terminal_gauge_vec`, `cross_conv_zero`: on a vector `u`, if the two terminal blocks act alike
  then `sum_{m <= i} d_m cross(u)_{i-m} = 0` for every `i`; `cross_zero_of_d0` concludes
  `cross(u) = 0` when `d_0 != 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {n : ℕ}

/-- **A head with both cuts is gauge free.** -/
theorem head_block_gauge_free {m a w : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U V : K⟦X⟧)
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (hag : ∀ k ≤ w, coeff k U = coeff k V) (hU0 : constantCoeff U ≠ 0)
    (hV0 : constantCoeff V ≠ 0) :
    Operators.blk (projOpOf L H U) a a (w + 1) = Operators.blk (projOpOf L H V) a a (w + 1) := by
  rw [blk_projOpOf_local L H U hw hc1 hc2 V hag hU0,
    blk_projOpOf_local L H V hw hc1 hc2 V (fun _ _ => rfl) hV0]

/-- Left multiplication by `T(Q)` on the rows `g + p + i`, `i < p`, when `Q ≡ Q_0` below `p`. -/
theorem toep_mul_blockrow (Q : K⟦X⟧) (X : Matrix (Fin n) (Fin n) K) {g p i : ℕ}
    (hr : g + p + i < n) (hQ : ∀ k, 1 ≤ k → k < p → coeff k Q = 0) (hip : i < p)
    (hX : ∀ a : Fin n, (a : ℕ) ≤ g → ∀ c, X a c = 0) (c : Fin n) :
    (toep n Q * X) ⟨g + p + i, hr⟩ c =
      coeff 0 Q * X ⟨g + p + i, hr⟩ c +
        ∑ m ∈ range (i + 1), coeff (p + m) Q * (if h : g + i - m < n then X ⟨g + i - m, h⟩ c else 0) := by
  rw [Matrix.mul_apply]
  set r := g + p + i with hrdef
  let Xe : ℕ → K := fun t => if h : t < n then X ⟨t, h⟩ c else 0
  let G : ℕ → K := fun t => (if t ≤ r then coeff (r - t) Q else 0) * Xe t
  have hsum : ∑ j : Fin n, toep n Q ⟨r, hr⟩ j * X j c = ∑ t ∈ range n, G t := by
    rw [← Fin.sum_univ_eq_sum_range G n]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toep_apply]
    simp only [G, Xe, dif_pos j.2, Fin.val_mk]
  rw [hsum]
  let S : Finset ℕ := insert r ((range (i + 1)).image fun m => g + i - m)
  have hSsub : S ⊆ range n := by
    intro t ht
    simp only [S, mem_insert, mem_image, mem_range] at ht
    rcases ht with rfl | ⟨m, hm, rfl⟩ <;> rw [mem_range] <;> omega
  have hzero : ∀ t ∈ range n, t ∉ S → G t = 0 := by
    intro t ht hS
    by_cases h1 : t ≤ r
    · by_cases h2 : t ≤ g
      · have : Xe t = 0 := by
          simp only [Xe, dif_pos (mem_range.mp ht)]
          exact hX _ h2 c
        simp [G, this]
      · have htr : t < r := lt_of_le_of_ne h1 (fun h => hS (h ▸ mem_insert_self _ _))
        simp only [G, if_pos h1]
        have : coeff (r - t) Q = 0 := by
          by_cases hk : r - t < p
          · exact hQ _ (by omega) hk
          · exfalso
            apply hS
            apply mem_insert_of_mem
            rw [mem_image]
            exact ⟨r - t - p, mem_range.mpr (by omega), by omega⟩
        rw [this, zero_mul]
    · simp [G, if_neg h1]
  rw [← Finset.sum_subset hSsub hzero]
  have hrS : r ∉ (range (i + 1)).image fun m => g + i - m := by
    intro hm
    rw [mem_image] at hm
    obtain ⟨m, hm, hmr⟩ := hm
    omega
  have hinj : Set.InjOn (fun m => g + i - m) (range (i + 1) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    simp only at hab
    omega
  rw [Finset.sum_insert hrS, Finset.sum_image hinj]
  congr 1
  · simp only [G, Xe, le_refl, if_true, Nat.sub_self, dif_pos hr]
    rfl
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    have h1 : g + i - m ≤ r := by omega
    have h2 : r - (g + i - m) = p + m := by omega
    simp only [G, Xe, if_pos h1, h2]

/-- Right multiplication by `T(Q_i)` on a column `c`, when the entries beyond `c + p` vanish. -/
theorem mul_toep_col (Qi : K⟦X⟧) (X : Matrix (Fin n) (Fin n) K) {c p : ℕ} (hc : c < n)
    (hQ : ∀ k, 1 ≤ k → k < p → coeff k Qi = 0)
    (hX : ∀ (a k : Fin n), c + p ≤ (k : ℕ) → X a k = 0) (a : Fin n) :
    (X * toep n Qi) a ⟨c, hc⟩ = X a ⟨c, hc⟩ * coeff 0 Qi := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨c, hc⟩]
  · rw [toep_apply]; simp
  · intro k _ hk
    rw [toep_apply]
    by_cases h : c ≤ (k : ℕ)
    · have hne : (k : ℕ) ≠ c := fun e => hk (Fin.ext e)
      simp only [Fin.val_mk, if_pos h]
      by_cases hkp : (k : ℕ) - c < p
      · rw [hQ _ (by omega) hkp, mul_zero]
      · rw [hX a k (by omega), zero_mul]
    · simp only [Fin.val_mk, if_neg h, mul_zero]
  · intro h; exact absurd (mem_univ _) h

variable [NeZero n]

theorem pCell_row_zero {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    {g y : Fin n} (h : CompData (toep n H) L C I g y) {a : Fin n} (ha : a ≤ g) (c : Fin n) :
    pCell H L g y a c = 0 := by
  unfold pCell
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [lower_mul_zero_row (isLower_toep' _) ha (fun a' ha' b => h.compInv_row_le ha' b) k, zero_mul]

theorem pCell_col_zero {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    {g y : Fin n} (h : CompData (toep n H) L C I g y) {k : Fin n} (hk : y ≤ k) (a : Fin n) :
    pCell H L g y a k = 0 := by
  unfold pCell
  exact mul_lower_zero_col (isLower_toep' _) hk (fun a' b hb => by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [h.compInv_col_ge hb c, mul_zero]) a

/-- The quotients `Q = U_A / U` and `Q⁻¹` are `1` below `p`, from the agreement of the inputs. -/
theorem gauge_coeffs {A U : K⟦X⟧} {p : ℕ} (hA : constantCoeff A ≠ 0) (hU : constantCoeff U ≠ 0)
    (hag : ∀ k, k < p → coeff k A = coeff k U) :
    (∀ k, k < p → coeff k (A * U⁻¹) = coeff k 1) ∧ (∀ k, k < p → coeff k (U * A⁻¹) = coeff k 1) := by
  have hd : (X : K⟦X⟧) ^ p ∣ A - U := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hag m hm, sub_self]
  have hUU : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hU
  have hAA : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hA
  constructor
  · intro k hk
    have h1 : A * U⁻¹ - 1 = U⁻¹ * (A - U) := by linear_combination hUU
    have h2 := (PowerSeries.X_pow_dvd_iff.mp (hd.mul_left (U⁻¹))) k hk
    rw [← h1, map_sub, sub_eq_zero] at h2
    exact h2
  · intro k hk
    have h1 : U * A⁻¹ - 1 = A⁻¹ * (U - A) := by linear_combination hAA
    have hd' : (X : K⟦X⟧) ^ p ∣ U - A := by
      have := hd.neg_right
      simpa using this
    have h2 := (PowerSeries.X_pow_dvd_iff.mp (hd'.mul_left (A⁻¹))) k hk
    rw [← h1, map_sub, sub_eq_zero] at h2
    exact h2

/-- **The terminal block in the two gauges.** -/
theorem properP_terminal_entry {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    {g y : Fin n} (h : CompData (toep n H) L C I g y) {p w : ℕ} (hy : (y : ℕ) = g + p + w)
    (hwp : w < p) (hag : ∀ k, k < p → coeff k (compU H L g y) = coeff k (uSer H L))
    (hU : constantCoeff (uSer H L) = 1) {i j : ℕ} (hi : i ≤ w) (hj : j ≤ w) :
    properP H L g y ⟨g + p + i, by have := y.2; omega⟩ ⟨g + p + j, by have := y.2; omega⟩ =
      pCell H L g y ⟨g + p + i, by have := y.2; omega⟩ ⟨g + p + j, by have := y.2; omega⟩ +
        ∑ m ∈ range (i + 1), coeff (p + m) (compU H L g y * (uSer H L)⁻¹) *
          (if h' : g + i - m < n then pCell H L g y ⟨g + i - m, h'⟩ ⟨g + p + j, by have := y.2; omega⟩
            else 0) := by
  have hA : constantCoeff (compU H L g y) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_compU_zero h]; exact one_ne_zero
  have hU' : constantCoeff (uSer H L) ≠ 0 := by rw [hU]; exact one_ne_zero
  obtain ⟨hQ, hQi⟩ := gauge_coeffs hA hU' hag
  have hQ' : ∀ k, 1 ≤ k → k < p → coeff k (compU H L g y * (uSer H L)⁻¹) = 0 := fun k h1 h2 => by
    rw [hQ k h2, coeff_one, if_neg (by omega)]
  have hQi' : ∀ k, 1 ≤ k → k < p → coeff k (uSer H L * (compU H L g y)⁻¹) = 0 := fun k h1 h2 => by
    rw [hQi k h2, coeff_one, if_neg (by omega)]
  have hQ0 : coeff 0 (compU H L g y * (uSer H L)⁻¹) = 1 := by
    rw [hQ 0 (by omega), coeff_one, if_pos rfl]
  have hQi0 : coeff 0 (uSer H L * (compU H L g y)⁻¹) = 1 := by
    rw [hQi 0 (by omega), coeff_one, if_pos rfl]
  have hyn := y.2
  have hr : g + p + i < n := by omega
  have hc : g + p + j < n := by omega
  rw [properP_gauge h, Matrix.mul_assoc]
  have hXrow : ∀ a : Fin n, (a : ℕ) ≤ g → ∀ c,
      (pCell H L g y * toep n (uSer H L * (compU H L g y)⁻¹)) a c = 0 := by
    intro a ha c
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [pCell_row_zero h (Fin.le_def.mpr ha) k, zero_mul]
  rw [toep_mul_blockrow _ _ hr hQ' (by omega) hXrow, hQ0, one_mul]
  have hcol : ∀ a : Fin n, (pCell H L g y * toep n (uSer H L * (compU H L g y)⁻¹)) a
      ⟨g + p + j, hc⟩ = pCell H L g y a ⟨g + p + j, hc⟩ := by
    intro a
    rw [mul_toep_col _ _ hc hQi' (fun a' k hk => pCell_col_zero h
      (Fin.le_def.mpr (by omega)) a') a, hQi0, mul_one]
  rw [hcol]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  have : g + i - m < n := by omega
  simp only [dif_pos this]
  rw [hcol]

/-- The first-head rows of `pCell` against the last-head columns, applied to `u`, at the row
`g + r`. -/
noncomputable def crossVec (H : K⟦X⟧) (L : Matrix (Fin n) (Fin n) K) (g y : Fin n) {p w : ℕ}
    (hs : (g : ℕ) + p + w < n) (u : Fin (w + 1) → K) (r : ℕ) : K :=
  if h : r < w + 1 then
    ∑ j : Fin (w + 1), pCell H L g y ⟨g + r, by omega⟩ ⟨g + p + j, by have := j.2; omega⟩ * u j
  else 0

/-- **The terminal block acts, in the two gauges, up to `d * cross`.** -/
theorem terminal_gauge_vec {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    {g y : Fin n} (h : CompData (toep n H) L C I g y) {p w : ℕ} (hy : (y : ℕ) = g + p + w)
    (hwp : w < p) (hag : ∀ k, k < p → coeff k (compU H L g y) = coeff k (uSer H L))
    (hU : constantCoeff (uSer H L) = 1) (hs : (g : ℕ) + p + w < n) (u : Fin (w + 1) → K)
    (i : Fin (w + 1)) :
    (blk (properP H L g y) ((g : ℕ) + p) hs *ᵥ u) i =
      (blk (pCell H L g y) ((g : ℕ) + p) hs *ᵥ u) i +
        ∑ m ∈ range (i + 1), coeff (p + m) (compU H L g y * (uSer H L)⁻¹) *
          crossVec H L g y hs u ((i : ℕ) - m) := by
  have hi := i.2
  simp only [Matrix.mulVec, dotProduct, blk, Matrix.of_apply]
  have hrow : ∀ j : Fin (w + 1),
      properP H L g y ⟨(g : ℕ) + p + i, by omega⟩ ⟨(g : ℕ) + p + j, by have := j.2; omega⟩ * u j =
        pCell H L g y ⟨(g : ℕ) + p + i, by omega⟩ ⟨(g : ℕ) + p + j, by have := j.2; omega⟩ * u j +
          ∑ m ∈ range ((i : ℕ) + 1), coeff (p + m) (compU H L g y * (uSer H L)⁻¹) *
            ((if h' : (g : ℕ) + i - m < n then
              pCell H L g y ⟨(g : ℕ) + i - m, h'⟩ ⟨(g : ℕ) + p + j, by have := j.2; omega⟩ else 0) *
              u j) := by
    intro j
    rw [properP_terminal_entry h hy hwp hag hU (by omega) (by have := j.2; omega), add_mul,
      Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl fun j _ => hrow j, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [mem_range] at hm
  unfold crossVec
  have hlt : (i : ℕ) - m < w + 1 := by omega
  rw [dif_pos hlt]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hgn : (g : ℕ) + i - m < n := by omega
  rw [dif_pos hgn]
  have e1 : (⟨(g : ℕ) + i - m, hgn⟩ : Fin n) = ⟨(g : ℕ) + ((i : ℕ) - m), by omega⟩ :=
    Fin.ext (by simp only; omega)
  rw [e1]

/-- **If the two terminal blocks act alike on `u`, then `d * cross(u) = 0`.** -/
theorem cross_conv_zero {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    {g y : Fin n} (h : CompData (toep n H) L C I g y) {p w : ℕ} (hy : (y : ℕ) = g + p + w)
    (hwp : w < p) (hag : ∀ k, k < p → coeff k (compU H L g y) = coeff k (uSer H L))
    (hU : constantCoeff (uSer H L) = 1) (hs : (g : ℕ) + p + w < n) (u : Fin (w + 1) → K)
    (hu : blk (properP H L g y) ((g : ℕ) + p) hs *ᵥ u = blk (pCell H L g y) ((g : ℕ) + p) hs *ᵥ u)
    (i : Fin (w + 1)) :
    ∑ m ∈ range (i + 1), coeff (p + m) (compU H L g y * (uSer H L)⁻¹) *
      crossVec H L g y hs u ((i : ℕ) - m) = 0 := by
  have := terminal_gauge_vec h hy hwp hag hU hs u i
  rw [hu] at this
  exact add_eq_left.mp this.symm

/-- **`cross(u) = 0` when `d_0 != 0`.** -/
theorem cross_zero_of_d0 {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    {g y : Fin n} (h : CompData (toep n H) L C I g y) {p w : ℕ} (hy : (y : ℕ) = g + p + w)
    (hwp : w < p) (hag : ∀ k, k < p → coeff k (compU H L g y) = coeff k (uSer H L))
    (hU : constantCoeff (uSer H L) = 1) (hs : (g : ℕ) + p + w < n) (u : Fin (w + 1) → K)
    (hu : blk (properP H L g y) ((g : ℕ) + p) hs *ᵥ u = blk (pCell H L g y) ((g : ℕ) + p) hs *ᵥ u)
    (hd0 : coeff p (compU H L g y * (uSer H L)⁻¹) ≠ 0) (r : ℕ) (hr : r < w + 1) :
    crossVec H L g y hs u r = 0 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have h1 := cross_conv_zero h hy hwp hag hU hs u hu ⟨r, hr⟩
    simp only at h1
    rw [Finset.sum_range_succ'] at h1
    have h2 : ∑ m ∈ range r, coeff (p + (m + 1)) (compU H L g y * (uSer H L)⁻¹) *
        crossVec H L g y hs u (r - (m + 1)) = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rw [mem_range] at hm
        rw [ih (r - (m + 1)) (by omega) (by omega), mul_zero]
    rw [h2, zero_add, Nat.sub_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hd0

end SkewRestorationClock.Cell
