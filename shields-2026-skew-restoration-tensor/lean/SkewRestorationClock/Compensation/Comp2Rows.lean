/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2Rows.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.RunRowTest

/-!
# The first differing row of two padded inverses

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:last-column`): "The first nonzero output row `r` of `X` has a nonzero
entry at a column at least `r`.  Undo the common lower triangular gauges of the two actual weak
squares."

Let `M` be lower triangular (`M i c = 0` for `i < c`) and let `L₁`, `L₂` be padded inverses of
`M` on two selections `(C₁, I₁)`, `(C₂, I₂)` (`IsPaddedInverse`).  If the rows of `L₁` and `L₂`
below `r` agree and the rows `r` agree from the column `r` on, then the rows `r` agree
(`row_eq_of_upper_eq`).  Hence the first row in which `L₁ - L₂` is nonzero has a nonzero entry at a
column at least `r` (`first_diff_reach`).  The argument uses the flags `(L M)_{jj} = [j ∈ C]` and
`(M L)_{jj} = [j ∈ I]` to see that the selections agree below `r`, and the invertibility of the
selected square: the difference of the two rows is supported on `I₁` and killed by the selected
columns of `M`.

The test is invariant under lower triangular gauges with nonzero diagonal on either side
(`firstRowReach_gauged`): `FirstRowReach (mulMat a * (L₁ - L₂) * mulMat b)` for series `a`, `b` with
nonzero constant term.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

section Padded

variable {R : Type*} [CommRing R] [Nontrivial R] {w : ℕ}
  {M L₁ L₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) R} {C₁ I₁ C₂ I₂ : Finset (Fin (w + 1))}

omit [Nontrivial R] in
/-- `(L M)_{jj}` involves only the entries `L j k` with `k ≥ j` when `M` is lower triangular. -/
theorem flagL_eq_sum (hM : ∀ i c : Fin (w + 1), i < c → M i c = 0)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) R) (j : Fin (w + 1)) :
    (L * M) j j = ∑ k ∈ Finset.univ.filter (fun k : Fin (w + 1) => j ≤ k), L j k * M k j := by
  rw [Matrix.mul_apply]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k _ hk
  have : k < j := by simpa using hk
  rw [hM k j this, mul_zero]

omit [Nontrivial R] in
/-- `(M L)_{jj}` involves only the entries `L k j` with `k ≤ j` when `M` is lower triangular. -/
theorem flagR_eq_sum (hM : ∀ i c : Fin (w + 1), i < c → M i c = 0)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) R) (j : Fin (w + 1)) :
    (M * L) j j = ∑ k ∈ Finset.univ.filter (fun k : Fin (w + 1) => k ≤ j), M j k * L k j := by
  rw [Matrix.mul_apply]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k _ hk
  have : j < k := by simpa using hk
  rw [hM j k this, zero_mul]

theorem mem_iff_of_flag {C C' : Finset (Fin (w + 1))} {j : Fin (w + 1)}
    (h : (if j ∈ C then (1 : R) else 0) = if j ∈ C' then 1 else 0) : j ∈ C ↔ j ∈ C' := by
  by_cases h1 : j ∈ C <;> by_cases h2 : j ∈ C' <;> simp_all

/-- The selected columns of two boards agree below `r` when their rows below `r` agree. -/
theorem cols_iff_of_rows (hM : ∀ i c : Fin (w + 1), i < c → M i c = 0)
    (h1 : IsPaddedInverse M L₁ C₁ I₁) (h2 : IsPaddedInverse M L₂ C₂ I₂) (r : Fin (w + 1))
    (hrows : ∀ r' : Fin (w + 1), r' < r → ∀ c, L₁ r' c = L₂ r' c) (j : Fin (w + 1))
    (hj : j < r) : j ∈ C₁ ↔ j ∈ C₂ := by
  have e1 := h1.flags_left j
  have e2 := h2.flags_left j
  rw [flagL_eq_sum hM] at e1 e2
  have : (L₁ * M) j j = (L₂ * M) j j := by
    rw [flagL_eq_sum hM, flagL_eq_sum hM]
    exact Finset.sum_congr rfl fun k _ => by rw [hrows j hj k]
  exact mem_iff_of_flag (by rw [← h1.flags_left, this, h2.flags_left])

/-- The selected rows of two boards agree up to `r` when their rows below `r` agree and their rows
`r` agree from the column `r` on. -/
theorem rows_iff_of_rows (hM : ∀ i c : Fin (w + 1), i < c → M i c = 0)
    (h1 : IsPaddedInverse M L₁ C₁ I₁) (h2 : IsPaddedInverse M L₂ C₂ I₂) (r : Fin (w + 1))
    (hrows : ∀ r' : Fin (w + 1), r' < r → ∀ c, L₁ r' c = L₂ r' c)
    (hup : ∀ c, r ≤ c → L₁ r c = L₂ r c) (j : Fin (w + 1)) (hj : j ≤ r) : j ∈ I₁ ↔ j ∈ I₂ := by
  have : (M * L₁) j j = (M * L₂) j j := by
    rw [flagR_eq_sum hM, flagR_eq_sum hM]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≤ j := by simpa using hk
    rcases lt_or_eq_of_le (hkj.trans hj) with hkr | hkr
    · rw [hrows k hkr j]
    · have hjr : j = r := le_antisymm hj (by rw [← hkr]; exact hkj)
      rw [hkr, hjr]
      exact congrArg (M r r * ·) (hup r le_rfl)
  exact mem_iff_of_flag (by rw [← h1.flags_right, this, h2.flags_right])

/-- **Rows of two padded inverses.**  If the rows below `r` agree and the rows `r` agree from
column `r` on, then the rows `r` agree. -/
theorem row_eq_of_upper_eq (hM : ∀ i c : Fin (w + 1), i < c → M i c = 0)
    (h1 : IsPaddedInverse M L₁ C₁ I₁) (h2 : IsPaddedInverse M L₂ C₂ I₂) (r : Fin (w + 1))
    (hrows : ∀ r' : Fin (w + 1), r' < r → ∀ c, L₁ r' c = L₂ r' c)
    (hup : ∀ c, r ≤ c → L₁ r c = L₂ r c) : ∀ c, L₁ r c = L₂ r c := by
  classical
  set d : Fin (w + 1) → R := fun j => L₁ r j - L₂ r j with hd
  -- `d` vanishes from column `r` on and is supported on `I₁`
  have hd_up : ∀ j, r ≤ j → d j = 0 := fun j hj => by rw [hd]; simp only [hup j hj, sub_self]
  have hd_supp : ∀ j, j ∉ I₁ → d j = 0 := by
    intro j hj
    by_cases hjr : r ≤ j
    · exact hd_up j hjr
    · have hjr' : j < r := lt_of_not_ge hjr
      have hj2 : j ∉ I₂ := fun h => hj ((rows_iff_of_rows hM h1 h2 r hrows hup j hjr'.le).mpr h)
      simp only [hd, h1.col_eq_zero r j hj, h2.col_eq_zero r j hj2, sub_self]
  -- `d M` vanishes on the selected columns of the first board
  have hdM : ∀ c ∈ C₁, ∑ j, d j * M j c = 0 := by
    intro c hc
    by_cases hcr : c < r
    · have hc2 : c ∈ C₂ := (cols_iff_of_rows hM h1 h2 r hrows c hcr).mp hc
      have z1 : (L₁ * M) r c = 0 := by
        rw [Matrix.mul_apply]
        by_cases hr : r ∈ C₁
        · have := h1.left r hr c hc
          rw [if_neg (ne_of_gt hcr)] at this
          rw [← this]
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          rw [h1.col_eq_zero r i hi, zero_mul]
        · exact Finset.sum_eq_zero fun i _ => by rw [h1.row_eq_zero r hr i, zero_mul]
      have z2 : (L₂ * M) r c = 0 := by
        rw [Matrix.mul_apply]
        by_cases hr : r ∈ C₂
        · have := h2.left r hr c hc2
          rw [if_neg (ne_of_gt hcr)] at this
          rw [← this]
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          rw [h2.col_eq_zero r i hi, zero_mul]
        · exact Finset.sum_eq_zero fun i _ => by rw [h2.row_eq_zero r hr i, zero_mul]
      have : ∑ j, d j * M j c = (L₁ * M) r c - (L₂ * M) r c := by
        simp only [hd, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply]
      rw [this, z1, z2, sub_self]
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjr : r ≤ j
      · rw [hd_up j hjr, zero_mul]
      · have : j < c := lt_of_lt_of_le (lt_of_not_ge hjr) (le_of_not_gt hcr)
        rw [hM j c this, mul_zero]
  -- hence `d = 0`
  have hd0 : ∀ i', d i' = 0 := by
    intro i'
    have key : ∑ c ∈ C₁, (∑ j, d j * M j c) * L₁ c i' = d i' := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ j, ∑ c ∈ C₁, d j * M j c * L₁ c i' = d j * (M * L₁) j i' := by
        intro j
        rw [h1.mul_apply_right, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      simp only [this]
      by_cases hi' : i' ∈ I₁
      · rw [Finset.sum_eq_single i']
        · rw [h1.mul_apply_right, h1.right i' hi' i' hi', if_pos rfl, mul_one]
        · intro j _ hj
          by_cases hjI : j ∈ I₁
          · rw [h1.mul_apply_right, h1.right j hjI i' hi', if_neg hj, mul_zero]
          · rw [hd_supp j hjI, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hd_supp i' hi']
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [h1.mul_apply_right, Finset.sum_eq_zero, mul_zero]
        intro c _
        rw [h1.col_eq_zero c i' hi', mul_zero]
    rw [← key]
    exact Finset.sum_eq_zero fun c hc => by rw [hdM c hc, zero_mul]
  intro c
  exact sub_eq_zero.mp (hd0 c)

/-- **The first differing row reaches the diagonal.**  If `L₁` and `L₂` agree in the rows below `r`
and differ in the row `r`, they differ at a column at least `r`. -/
theorem first_diff_reach (hM : ∀ i c : Fin (w + 1), i < c → M i c = 0)
    (h1 : IsPaddedInverse M L₁ C₁ I₁) (h2 : IsPaddedInverse M L₂ C₂ I₂) (r : Fin (w + 1))
    (hrows : ∀ r' : Fin (w + 1), r' < r → ∀ c, L₁ r' c = L₂ r' c)
    (hne : ∃ c, L₁ r c ≠ L₂ r c) : ∃ c, r ≤ c ∧ L₁ r c ≠ L₂ r c := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨c, hc⟩ := hne
  exact hc (row_eq_of_upper_eq hM h1 h2 r hrows (fun c' hc' => hcon c' hc') c)

end Padded

section Gauge

variable {K : Type*} [Field K] {w : ℕ}

/-- Rows below `r` vanish after multiplying on the left by a lower triangular matrix. -/
theorem rows_zero_mul_left (G Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hG : ∀ a b : Fin (w + 1), a < b → G a b = 0) (r : Fin (w + 1))
    (hY : ∀ r' : Fin (w + 1), r' < r → ∀ c, Y r' c = 0) :
    ∀ r' : Fin (w + 1), r' < r → ∀ c, (G * Y) r' c = 0 := by
  intro r' hr' c
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ≤ r'
  · rw [hY k (lt_of_le_of_lt hk hr') c, mul_zero]
  · rw [hG r' k (lt_of_not_ge hk), zero_mul]

theorem rows_zero_mul_right (G Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (r : Fin (w + 1))
    (hY : ∀ r' : Fin (w + 1), r' < r → ∀ c, Y r' c = 0) :
    ∀ r' : Fin (w + 1), r' < r → ∀ c, (Y * G) r' c = 0 := by
  intro r' hr' c
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [hY r' hr' k, zero_mul]

/-- **`FirstRowReach` is invariant under lower triangular gauges.**  If `Δ` has the property
`FirstRowReach` then so has `mulMat a * Δ * mulMat b` for series `a`, `b` with nonzero constant
term. -/
theorem firstRowReach_gauged {a b : K⟦X⟧} (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0)
    (Δ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hΔ : FirstRowReach Δ) :
    FirstRowReach (mulMat w a * Δ * mulMat w b) := by
  intro r hrows hne
  set Z := mulMat w a * Δ * mulMat w b with hZ
  have hlow : ∀ (g : K⟦X⟧) (x y : Fin (w + 1)), x < y → mulMat w g x y = 0 := by
    intro g x y h
    have : ¬ ((y : Fin (w + 1)) : ℕ) ≤ (x : ℕ) := by
      have := Fin.lt_def.mp h
      omega
    simp [mulMat_apply, this]
  have hdiag : ∀ (g : K⟦X⟧) (x : Fin (w + 1)), mulMat w g x x = constantCoeff g := by
    intro g x
    simp [mulMat_apply, coeff_zero_eq_constantCoeff_apply]
  -- `Δ = a⁻¹ Z b⁻¹`
  have hΔZ : Δ = mulMat w a⁻¹ * Z * mulMat w b⁻¹ := by
    rw [hZ]
    calc Δ = (mulMat w a⁻¹ * mulMat w a) * Δ * (mulMat w b * mulMat w b⁻¹) := by
          rw [mulMat_inv_mul ha, mulMat_mul_inv hb]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have hΔrows : ∀ r' : Fin (w + 1), r' < r → ∀ c, Δ r' c = 0 := by
    rw [hΔZ]
    exact rows_zero_mul_right _ _ r (rows_zero_mul_left _ _ (hlow _) r hrows)
  -- row `r` of `Z` is `a(0)` times row `r` of `Δ b`
  have hZr : ∀ c, Z r c = constantCoeff a * (Δ * mulMat w b) r c := by
    intro c
    rw [hZ, Matrix.mul_assoc, Matrix.mul_apply]
    rw [Finset.sum_eq_single r]
    · rw [hdiag]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hkr | hkr
      · have : (Δ * mulMat w b) k c = 0 := rows_zero_mul_right _ _ r hΔrows k hkr c
        rw [this, mul_zero]
      · rw [hlow a r k hkr, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hΔne : ∃ c, Δ r c ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, hc⟩ := hne
    apply hc
    rw [hZr c, Matrix.mul_apply]
    rw [Finset.sum_eq_zero fun k _ => by rw [hcon k, zero_mul], mul_zero]
  obtain ⟨c0, hc0r, hc0⟩ := hΔ r hΔrows hΔne
  -- the last nonzero column of row `r` of `Δ`
  classical
  let S : Finset (Fin (w + 1)) := Finset.univ.filter fun c => Δ r c ≠ 0
  have hSne : S.Nonempty := ⟨c0, by simp [S, hc0]⟩
  set cs := S.max' hSne with hcs
  have hcsS : cs ∈ S := Finset.max'_mem S hSne
  have hcs_ne : Δ r cs ≠ 0 := by simpa [S] using hcsS
  have hc0cs : c0 ≤ cs := Finset.le_max' S c0 (by simp [S, hc0])
  refine ⟨cs, hc0r.trans hc0cs, ?_⟩
  rw [hZr cs, Matrix.mul_apply]
  have : ∑ k, Δ r k * mulMat w b k cs = Δ r cs * constantCoeff b := by
    rw [Finset.sum_eq_single cs]
    · rw [hdiag]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hkc | hkc
      · rw [hlow b k cs hkc, mul_zero]
      · have : Δ r k = 0 := by
          by_contra hne'
          have hkS : k ∈ S := by simp [S, hne']
          exact absurd (Finset.le_max' S k hkS) (not_le_of_gt hkc)
        rw [this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [this]
  exact mul_ne_zero ha (mul_ne_zero hcs_ne hb)

end Gauge

end SkewRestorationClock.Compensation
