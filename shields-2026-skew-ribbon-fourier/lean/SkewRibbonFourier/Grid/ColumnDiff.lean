/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Grid.ColumnComparison
import SkewRibbonFourier.Grid.Data

/-!
# The bit change at a minimal shift is constant along a column

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:columns`
(`lem:column-comparison`, `eq:first-diagonal`, the proof of `prop:column-period` up to the
hypothesis `hconst`).

`column_diff_constant` is the statement `prop:column-period` consumes: at a supported shift `k`
below which every supported shift preserves every column on its overlap, the difference
`c_{u + d(j + k)} - c_{u + d j}` does not depend on `j`, for every column `0 < u < d`.  An active
column is constant.  For a neutral column `u` with a partner `v`, either the destination
`r = u + v` is active, and `lem:column-comparison` gives `D_u = 0`, or it is neutral, and
`eq:cross` equates the `k`th diagonals of `D_r` and `D_u`.  The partner of `d - u` is handled
through the row reversal of the column.

Sorry-free.
-/

namespace SkewRibbonFourier

namespace Grid

open SkewRibbonCoarsenings Finset

variable {N d m : ℕ} {F H : Finset ℕ} {bt : ZMod N → ℤ}

/-! ### The column data in `K` -/

/-- The four words at an active residue: constant bits `γ, γ' ∈ {0, 1}` with `γ - γ' = b̃(t)`. -/
theorem active_data (hg : GridData N d m F H bt) {t : ℕ} (ht0 : 0 < t) (htd : t < d)
    (hbt : bt (t : ZMod N) ≠ 0) :
    ∃ γ γ' : K, (∀ j < m, colK d F t j = γ) ∧ (∀ j < m, colK d H t j = γ) ∧
      (∀ j < m, colK d (revCuts N H) t j = γ') ∧ (∀ j < m, colK d (revCuts N F) t j = γ') ∧
      (γ = 0 ∨ γ = 1) ∧ (γ' = 0 ∨ γ' = 1) ∧ γ - γ' = ((bt (t : ZMod N) : ℤ) : K) := by
  have hm : 0 < m := by have := hg.three_m; omega
  have hc := (column_classes hg ht0 htd).1 hbt
  refine ⟨colK d F t 0, colK d (revCuts N F) t 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; simp only [colK]; rw [hc j 0 hj hm]
  · intro j hj; simp only [colK]; rw [col_H hg ht0 htd hj, hc j 0 hj hm]
  · intro j hj
    have h1 := col_diff hg ht0 htd hj
    have h2 := col_diff hg ht0 htd hm
    rw [hc j 0 hj hm] at h1
    have : colBit d (revCuts N H) t j = colBit d (revCuts N F) t 0 := by
      rw [col_revH hg ht0 htd hj]; omega
    simp only [colK]; rw [this]
  · intro j hj
    have h1 := col_diff hg ht0 htd hj
    have h2 := col_diff hg ht0 htd hm
    rw [hc j 0 hj hm] at h1
    have : colBit d (revCuts N F) t j = colBit d (revCuts N F) t 0 := by omega
    simp only [colK]; rw [this]
  · exact colK_zero_or_one d F t 0
  · exact colK_zero_or_one d (revCuts N F) t 0
  · have h2 := col_diff hg ht0 htd hm
    simp only [colK]
    rw [← Int.cast_sub, h2]

/-- The four words at a neutral residue have the same column. -/
theorem neutral_data (hg : GridData N d m F H bt) {t : ℕ} (ht0 : 0 < t) (htd : t < d)
    (hbt : bt (t : ZMod N) = 0) :
    (∀ j < m, colK d H t j = colK d F t j) ∧
      (∀ j < m, colK d (revCuts N H) t j = colK d F t j) ∧
      (∀ j < m, colK d (revCuts N F) t j = colK d F t j) := by
  have hc := (column_classes hg ht0 htd).2 hbt
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [colK]; rw [(hc j hj).1]
  · simp only [colK]; rw [(hc j hj).2.1]
  · simp only [colK]; rw [(hc j hj).2.2.1]

/-- The series `R = V_F / V_H` has the coefficients `Rcoef d F H`. -/
theorem Vk_eq_mul_Rcoef (d : ℕ) (F H : Finset ℕ) :
    Vk d F = PowerSeries.mk (Rcoef d F H) * Vk d H := by
  refine PowerSeries.ext fun j => ?_
  rw [coeff_mul_range, Vk, PowerSeries.coeff_mk]
  have := Rcoef_spec d F H j
  unfold conv at this
  rw [← this]
  refine sum_congr rfl fun x _ => ?_
  simp [Vk]

/-- The `colK` form of the minimality hypothesis. -/
theorem hmin_K {k : ℕ}
    (hmin : ∀ i, 0 < i → i < k → Rcoef d F H i ≠ 0 → ∀ u j, 0 < u → u < d → j + i < m →
      colBit d F u (j + i) = colBit d F u j) {u : ℕ} (hu0 : 0 < u) (hu : u < d) :
    ∀ i j : ℕ, i < k → j + i < m →
      PowerSeries.coeff i (PowerSeries.mk (Rcoef d F H)) *
        (colK d F u (j + i) - colK d F u j) = 0 := by
  intro i j hik hji
  rw [PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  by_cases hR : Rcoef d F H i = 0
  · rw [hR, zero_mul]
  · have := hmin i hi0 hik hR u j hu0 hu hji
    simp only [colK]
    rw [this, sub_self, mul_zero]

/-- The column `u` is neutral with an active partner `v`: the bit change at the minimal shift `k` is
the same in every row. -/
theorem diff_const_col (hg : GridData N d m F H bt) {k : ℕ} (hRk : Rcoef d F H k ≠ 0)
    (hmin : ∀ i, 0 < i → i < k → Rcoef d F H i ≠ 0 → ∀ u j, 0 < u → u < d → j + i < m →
      colBit d F u (j + i) = colBit d F u j)
    {u v : ℕ} (hu0 : 0 < u) (hu : u < d) (hbu : bt (u : ZMod N) = 0) (hv0 : 0 < v) (hv : v < d)
    (hbv : bt (v : ZMod N) ≠ 0) (hr : u + v < d)
    (hne : bt ((u + v : ℕ) : ZMod N) ≠ bt (v : ZMod N)) {j : ℕ} (hj : j + k < m) :
    colK d F u (j + k) - colK d F u j = colK d F u (0 + k) - colK d F u 0 := by
  have hd3 := hg.three_d
  have hN := hg.N_eq
  have hM := markedFour_of_markedIdentity hg.marked
  have huv : u ≠ v := fun h => hbv (h ▸ hbu)
  obtain ⟨γ, γ', h1, h2, h3, h4, b, b', hγ⟩ := active_data hg hv0 hv hbv
  have hR0 : PowerSeries.constantCoeff (PowerSeries.mk (Rcoef d F H)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, Rcoef_zero]
  have hRk' : PowerSeries.coeff k (PowerSeries.mk (Rcoef d F H)) ≠ 0 := by
    rwa [PowerSeries.coeff_mk]
  have hV := Vk_eq_mul_Rcoef d F H
  have hminu := hmin_K hmin hu0 hu
  have hminr := hmin_K hmin (show 0 < u + v by omega) hr
  obtain ⟨hu12, hu13, -⟩ := neutral_data hg hu0 hu hbu
  by_cases hrn : bt ((u + v : ℕ) : ZMod N) = 0
  · obtain ⟨hr12, hr13, -⟩ := neutral_data hg (show 0 < u + v by omega) hr hrn
    have hβ : γ - γ' ≠ 0 := by
      rw [hγ]; exact Int.cast_ne_zero.mpr hbv
    exact diff_const_of_neutral hd3 hN hM hu0 hu hv0 hv huv hr h1 h2 h3 h4 b b' hβ hR0 hV hRk'
      hu12 hu13 hr12 hr13 hminu hminr hj
  · obtain ⟨δ, δ', k1, k2, k3, k4, c, c', hδ⟩ := active_data hg (show 0 < u + v by omega) hr hrn
    have hβ : (δ - δ') - (γ - γ') ≠ 0 := by
      rw [hδ, hγ, ← Int.cast_sub]; exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
    have z := fun j' (hj' : j' + k < m) =>
      diff_zero_of_active hd3 hN hM hu0 hu hv0 hv huv hr h1 h2 h3 h4 b b' k1 k2 k3 k4 c c' hβ hR0
        hV hRk' hu12 hminu hj'
    rw [z j hj, z 0 (by omega)]
    simp

/-- `diff_const_col` in `ℤ`, for any two rows. -/
theorem diff_const_col_int (hg : GridData N d m F H bt) {k : ℕ} (hRk : Rcoef d F H k ≠ 0)
    (hmin : ∀ i, 0 < i → i < k → Rcoef d F H i ≠ 0 → ∀ u j, 0 < u → u < d → j + i < m →
      colBit d F u (j + i) = colBit d F u j)
    {u v : ℕ} (hu0 : 0 < u) (hu : u < d) (hbu : bt (u : ZMod N) = 0) (hv0 : 0 < v) (hv : v < d)
    (hbv : bt (v : ZMod N) ≠ 0) (hr : u + v < d)
    (hne : bt ((u + v : ℕ) : ZMod N) ≠ bt (v : ZMod N)) {j j' : ℕ} (hj : j + k < m)
    (hj' : j' + k < m) :
    colBit d F u (j + k) - colBit d F u j = colBit d F u (j' + k) - colBit d F u j' := by
  have e1 := diff_const_col hg hRk hmin hu0 hu hbu hv0 hv hbv hr hne hj
  have e2 := diff_const_col hg hRk hmin hu0 hu hbu hv0 hv hbv hr hne hj'
  have := e1.trans e2.symm
  simp only [colK] at this
  exact_mod_cast this

/-- The bit change at a minimal shift is constant along every column (`lem:column-comparison`
with `eq:first-diagonal`): the hypothesis `hconst` of `column_period`. -/
theorem column_diff_constant (hg : GridData N d m F H bt) {k : ℕ} (_hk0 : 0 < k) (_hkm : k < m)
    (hRk : Rcoef d F H k ≠ 0)
    (hmin : ∀ i, 0 < i → i < k → Rcoef d F H i ≠ 0 → ∀ u j, 0 < u → u < d → j + i < m →
      colBit d F u (j + i) = colBit d F u j) :
    ∀ u j j', 0 < u → u < d → j + k < m → j' + k < m →
      colBit d F u (j + k) - colBit d F u j = colBit d F u (j' + k) - colBit d F u j' := by
  intro u j j' hu0 hu hj hj'
  by_cases hbu : bt (u : ZMod N) = 0
  · rcases exists_partner hg hu0 hu hbu with ⟨v, hv0, hv, hbv, hr, hne⟩ | ⟨v, hv0, hv, hbv, hr, hne⟩
    · exact diff_const_col_int hg hRk hmin hu0 hu hbu hv0 hv hbv hr hne hj hj'
    · -- the partner is for `d - u`; the column at `d - u` is the reversal of the one at `u`
      have hu'0 : 0 < d - u := by omega
      have hu' : d - u < d := by omega
      have hbu' : bt ((d - u : ℕ) : ZMod N) = 0 := by
        have hper : IsPeriod bt d := hg.bt_least.1.2
        have : ((d - u : ℕ) : ZMod N) = -(u : ZMod N) + (d : ZMod N) := by
          rw [Nat.cast_sub hu.le]; ring
        rw [this, hper, hg.bt_odd, hbu, neg_zero]
      have rev : ∀ i, i < m → colBit d F (d - u) (m - 1 - i) = colBit d F u i :=
        fun i hi => ((column_classes hg hu0 hu).2 hbu i hi).2.2.2
      have key : ∀ i, i + k < m → colBit d F u (i + k) - colBit d F u i =
          -(colBit d F (d - u) (m - 1 - (i + k) + k) - colBit d F (d - u) (m - 1 - (i + k))) := by
        intro i hi
        have e : m - 1 - (i + k) + k = m - 1 - i := by omega
        rw [e, rev i (by omega), ← rev (i + k) hi]
        ring
      rw [key j hj, key j' hj']
      have := diff_const_col_int hg hRk hmin hu'0 hu' hbu' hv0 hv hbv hr hne
        (j := m - 1 - (j + k)) (j' := m - 1 - (j' + k)) (by omega) (by omega)
      rw [this]
  · have hc := (column_classes hg hu0 hu).1 hbu
    rw [hc (j + k) j (by omega) (by omega), hc (j' + k) j' (by omega) (by omega)]
    simp

end Grid

end SkewRibbonFourier
