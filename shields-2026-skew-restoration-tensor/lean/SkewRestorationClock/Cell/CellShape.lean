/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CellShape.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Windows.BordersLocality
import SkewRestorationClock.Cell.CopyInstance
import SkewRestorationClock.Cell.CopyPair
import SkewRestorationClock.Cell.CopyHeadAction
import SkewRestorationClock.Cell.CopyBoard
import SkewRestorationClock.Cell.CopyBlocks

/-!
# The cell of window length five and the unit below `p = 3`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

`cell_window`: for a padded inverse `L` of the Toeplitz matrix of `H` with `h_0 = 1`, cuts at `g`
and `g + 5`, selected columns `g, …, g + 3` and rows `g + 1, …, g + 4` in the window `[g, g + 4]`
(the column `g + 4` need not be selected, the row `g` is not), the corner `L[g, g + 4]` is nonzero
and the entries `L[g + 1, g + 4]`, `L[g + 2, g + 4]` of the same column are `-h_1` and
`h_1² - h_2` times it.  `unit_prefix`: if the columns and rows `1, 2` are selected, the row `0` is
not a row and there is a cut at `3`, the unit `U = 1 - L H` has the coefficients `1`, `-h_1`,
`h_1² - h_2`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators Matrix PowerSeries

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧}

theorem mulMat_entry (i c : Fin (m + 1)) :
    mulMat m H i c = if (c : ℕ) ≤ i then coeff ((i : ℕ) - c) H else 0 := rfl

theorem cell_window {g : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hs : g + 4 < m + 1) (h0 : coeff 0 H = 1)
    (hinv : IsPaddedInverse (mulMat m H) L C I) (hcL : IsCut L g) (hcR : IsCut L (g + 5))
    (hC : ∀ i, i ≤ 3 → ∀ x : Fin (m + 1), (x : ℕ) = g + i → x ∈ C)
    (hI : ∀ i, 1 ≤ i → i ≤ 4 → ∀ x : Fin (m + 1), (x : ℕ) = g + i → x ∈ I)
    (hI0 : ∀ x : Fin (m + 1), (x : ℕ) = g → x ∉ I) :
    ext L g (g + 4) ≠ 0 ∧ ext L (g + 1) (g + 4) = -coeff 1 H * ext L g (g + 4) ∧
      ext L (g + 2) (g + 4) = (coeff 1 H ^ 2 - coeff 2 H) * ext L g (g + 4) := by
  have mk : ∀ i, i ≤ 4 → ∃ x : Fin (m + 1), (x : ℕ) = g + i := fun i hi => ⟨⟨g + i, by omega⟩, rfl⟩
  obtain ⟨F0, h0'⟩ := mk 0 (by omega)
  obtain ⟨F1, h1'⟩ := mk 1 (by omega)
  obtain ⟨F2, h2'⟩ := mk 2 (by omega)
  obtain ⟨F3, h3'⟩ := mk 3 (by omega)
  obtain ⟨F4, h4'⟩ := mk 4 (by omega)
  have eL : ∀ (x y : Fin (m + 1)) (a b : ℕ), (x : ℕ) = a → (y : ℕ) = b → ext L a b = L x y := by
    intro x y a b ha hb; subst ha hb; exact ext_fin L x y
  have hF0 : (F0 : ℕ) = g := by simpa using h0'
  have hL : ∀ (j : ℕ) (Fj : Fin (m + 1)), j ≤ 3 → (Fj : ℕ) = g + j →
      ∑ i ∈ I, L F0 i * mulMat m H i Fj =
        L F0 F1 * mulMat m H F1 Fj + (L F0 F2 * mulMat m H F2 Fj +
          (L F0 F3 * mulMat m H F3 Fj + L F0 F4 * mulMat m H F4 Fj)) := by
    intro j Fj hj hFj
    have hsub : ({F1, F2, F3, F4} : Finset (Fin (m + 1))) ⊆ I := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hI 1 le_rfl (by omega) _ h1'
      · exact hI 2 (by omega) (by omega) _ h2'
      · exact hI 3 (by omega) (by omega) _ h3'
      · exact hI 4 (by omega) le_rfl _ h4'
    have hz : ∀ x ∈ I, x ∉ ({F1, F2, F3, F4} : Finset (Fin (m + 1))) →
        L F0 x * mulMat m H x Fj = 0 := by
      intro x hxI hxS
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, h1', h2', h3', h4',
        not_or] at hxS
      by_cases hlt : (x : ℕ) < g + j
      · rw [mulMat_entry, if_neg (by omega), mul_zero]
      · by_cases hx5 : g + 5 ≤ (x : ℕ)
        · have := hcR g x (by omega) hx5
          rw [eL F0 x g x hF0 rfl] at this
          rw [this, zero_mul]
        · exfalso
          by_cases hxg : (x : ℕ) = g
          · exact hI0 x hxg hxI
          · omega
    have := Finset.sum_subset hsub hz
    rw [← this]
    have n1 : F1 ∉ ({F2, F3, F4} : Finset (Fin (m + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, h1', h2', h3', h4']
      omega
    have n2 : F2 ∉ ({F3, F4} : Finset (Fin (m + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, h2', h3', h4']
      omega
    have n3 : F3 ∉ ({F4} : Finset (Fin (m + 1))) := by
      simp only [Finset.mem_singleton, Fin.ext_iff, h3', h4']
      omega
    rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3, Finset.sum_singleton]
  have hC' : ∀ (j : ℕ) (Fj : Fin (m + 1)), j ≤ 3 → (Fj : ℕ) = g + j → Fj ∈ C :=
    fun j Fj hj hFj => hC j hj Fj hFj
  have e0 := hinv.left F0 (hC' 0 F0 (by omega) h0') F0 (hC' 0 F0 (by omega) h0')
  have e1 := hinv.left F0 (hC' 0 F0 (by omega) h0') F1 (hC' 1 F1 (by omega) h1')
  have e2 := hinv.left F0 (hC' 0 F0 (by omega) h0') F2 (hC' 2 F2 (by omega) h2')
  have e3 := hinv.left F0 (hC' 0 F0 (by omega) h0') F3 (hC' 3 F3 (by omega) h3')
  rw [hL 0 F0 (by omega) h0'] at e0
  rw [hL 1 F1 (by omega) h1'] at e1
  rw [hL 2 F2 (by omega) h2'] at e2
  rw [hL 3 F3 (by omega) h3'] at e3
  simp only [mulMat_entry, h0', h1', h2', h3', h4'] at e0 e1 e2 e3
  have d1 : F0 ≠ F1 := fun h => by have := congrArg Fin.val h; omega
  have d2 : F0 ≠ F2 := fun h => by have := congrArg Fin.val h; omega
  have d3 : F0 ≠ F3 := fun h => by have := congrArg Fin.val h; omega
  norm_num [d1, d2, d3, h0] at e0 e1 e2 e3
  have hR1 : ∑ c ∈ C, mulMat m H F1 c * L c F4 =
      mulMat m H F1 F0 * L F0 F4 + mulMat m H F1 F1 * L F1 F4 := by
    have hsub : ({F0, F1} : Finset (Fin (m + 1))) ⊆ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hC 0 (by omega) _ h0'
      · exact hC 1 (by omega) _ h1'
    have hz : ∀ x ∈ C, x ∉ ({F0, F1} : Finset (Fin (m + 1))) →
        mulMat m H F1 x * L x F4 = 0 := by
      intro x hxC hxS
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hF0, h1', not_or] at hxS
      by_cases hlt : (x : ℕ) < g
      · have := hcL x F4 hlt (by omega)
        rw [eL x F4 _ _ rfl rfl] at this
        rw [this, mul_zero]
      · rw [mulMat_entry, if_neg (by omega), zero_mul]
    rw [← Finset.sum_subset hsub hz, Finset.sum_insert (by
      simp only [Finset.mem_singleton, Fin.ext_iff, hF0, h1']; omega), Finset.sum_singleton]
  have hR2 : ∑ c ∈ C, mulMat m H F2 c * L c F4 =
      mulMat m H F2 F0 * L F0 F4 + (mulMat m H F2 F1 * L F1 F4 + mulMat m H F2 F2 * L F2 F4) := by
    have hsub : ({F0, F1, F2} : Finset (Fin (m + 1))) ⊆ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hC 0 (by omega) _ h0'
      · exact hC 1 (by omega) _ h1'
      · exact hC 2 (by omega) _ h2'
    have hz : ∀ x ∈ C, x ∉ ({F0, F1, F2} : Finset (Fin (m + 1))) →
        mulMat m H F2 x * L x F4 = 0 := by
      intro x hxC hxS
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hF0, h1', h2',
        not_or] at hxS
      by_cases hlt : (x : ℕ) < g
      · have := hcL x F4 hlt (by omega)
        rw [eL x F4 _ _ rfl rfl] at this
        rw [this, mul_zero]
      · rw [mulMat_entry, if_neg (by omega), zero_mul]
    have n0 : F0 ∉ ({F1, F2} : Finset (Fin (m + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hF0, h1', h2']
      omega
    have n1 : F1 ∉ ({F2} : Finset (Fin (m + 1))) := by
      simp only [Finset.mem_singleton, Fin.ext_iff, h1', h2']
      omega
    rw [← Finset.sum_subset hsub hz, Finset.sum_insert n0, Finset.sum_insert n1,
      Finset.sum_singleton]
  have r1 := hinv.right F1 (hI 1 le_rfl (by omega) _ h1') F4 (hI 4 (by omega) le_rfl _ h4')
  have r2 := hinv.right F2 (hI 2 (by omega) (by omega) _ h2') F4 (hI 4 (by omega) le_rfl _ h4')
  rw [hR1] at r1
  rw [hR2] at r2
  have d14 : F1 ≠ F4 := fun h => by have := congrArg Fin.val h; omega
  have d24 : F2 ≠ F4 := fun h => by have := congrArg Fin.val h; omega
  simp only [mulMat_entry, h0', h1', h2', d14, d24] at r1 r2
  norm_num [h0] at r1 r2
  rw [eL F0 F4 g (g + 4) hF0 h4', eL F1 F4 (g + 1) (g + 4) h1' h4',
    eL F2 F4 (g + 2) (g + 4) h2' h4']
  refine ⟨?_, ?_, ?_⟩
  · intro h4
    have a3 : L F0 F3 = 0 := by linear_combination e3 - coeff 1 H * h4
    have a2 : L F0 F2 = 0 := by linear_combination e2 - coeff 1 H * a3 - coeff 2 H * h4
    have a1 : L F0 F1 = 0 := by
      linear_combination e1 - coeff 1 H * a2 - coeff 2 H * a3 - coeff 3 H * h4
    have : (0 : K) = 1 := by
      linear_combination e0 - coeff 1 H * a1 - coeff 2 H * a2 - coeff 3 H * a3 - coeff 4 H * h4
    exact zero_ne_one this
  · linear_combination r1
  · linear_combination r2 - coeff 1 H * r1

theorem coeff_unitU_fin (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (c : Fin (m + 1)) :
    coeff (c : ℕ) (unitU m L H) =
      (if (c : ℕ) = 0 then 1 else 0) - ∑ j : Fin (m + 1), L c j * coeff (j : ℕ) H := by
  unfold unitU
  rw [map_sub, coeff_one, coeff_ofVec_of_lt _ c.2]
  simp [Matrix.mulVec, dotProduct]

/-- **The unit below `p = 3`.**  For a padded inverse of the Toeplitz matrix of `H` (`h_0 = 1`) with
a cut at `3`, the columns and rows `1, 2` selected and the position `0` neither: the coefficients
of `U = 1 - L H` in degrees `0, 1, 2` are `1`, `-h_1`, `h_1² - h_2`. -/
theorem unit_prefix {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    (hs : 2 < m + 1) (h0 : coeff 0 H = 1) (hinv : IsPaddedInverse (mulMat m H) L C I)
    (hc3 : IsCut L 3) (hC1 : ∀ x : Fin (m + 1), (x : ℕ) = 1 → x ∈ C)
    (hC2 : ∀ x : Fin (m + 1), (x : ℕ) = 2 → x ∈ C) (hC0 : ∀ x : Fin (m + 1), (x : ℕ) = 0 → x ∉ C)
    (hI1 : ∀ x : Fin (m + 1), (x : ℕ) = 1 → x ∈ I)
    (hI2 : ∀ x : Fin (m + 1), (x : ℕ) = 2 → x ∈ I)
    (hI0 : ∀ x : Fin (m + 1), (x : ℕ) = 0 → x ∉ I) :
    coeff 0 (unitU m L H) = 1 ∧ coeff 1 (unitU m L H) = -coeff 1 H ∧
      coeff 2 (unitU m L H) = coeff 1 H ^ 2 - coeff 2 H := by
  obtain ⟨G0, g0⟩ : ∃ x : Fin (m + 1), (x : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨G1, g1⟩ : ∃ x : Fin (m + 1), (x : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨G2, g2⟩ : ∃ x : Fin (m + 1), (x : ℕ) = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have eL : ∀ (x y : Fin (m + 1)) (a b : ℕ), (x : ℕ) = a → (y : ℕ) = b → ext L a b = L x y := by
    intro x y a b ha hb; subst ha hb; exact ext_fin L x y
  have hc3' : ∀ (x y : Fin (m + 1)), (x : ℕ) < 3 → 3 ≤ (y : ℕ) → L x y = 0 := by
    intro x y hx hy
    have := hc3 x y hx hy
    rwa [eL x y _ _ rfl rfl] at this
  have hrow : ∀ c : Fin (m + 1), (c : ℕ) < 3 → ∀ j : Fin (m + 1),
      ¬ ((j : ℕ) = 1 ∨ (j : ℕ) = 2) → L c j = 0 := by
    intro c hc j hj
    by_cases hjI : j ∈ I
    · by_cases hj0 : (j : ℕ) = 0
      · exact absurd hjI (hI0 j hj0)
      · exact hc3' c j hc (by omega)
    · exact hinv.col_eq_zero c j hjI
  have hsum : ∀ c : Fin (m + 1), (c : ℕ) < 3 →
      ∑ j : Fin (m + 1), L c j * coeff (j : ℕ) H =
        L c G1 * coeff 1 H + L c G2 * coeff 2 H := by
    intro c hc
    have hsub : ({G1, G2} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
    have hz : ∀ x ∈ (Finset.univ : Finset (Fin (m + 1))), x ∉ ({G1, G2} : Finset (Fin (m + 1))) →
        L c x * coeff (x : ℕ) H = 0 := by
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, g1, g2, not_or] at hx
      rw [hrow c hc x (by omega), zero_mul]
    have n1 : G1 ∉ ({G2} : Finset (Fin (m + 1))) := by
      simp only [Finset.mem_singleton, Fin.ext_iff, g1, g2]; omega
    rw [← Finset.sum_subset hsub hz, Finset.sum_insert n1, Finset.sum_singleton, g1, g2]
  have hleft : ∀ c : Fin (m + 1), (c : ℕ) < 3 → ∀ c' : Fin (m + 1),
      ∑ i ∈ I, L c i * mulMat m H i c' = L c G1 * mulMat m H G1 c' + L c G2 * mulMat m H G2 c' := by
    intro c hc c'
    have hsub : ({G1, G2} : Finset (Fin (m + 1))) ⊆ I := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hI1 _ g1
      · exact hI2 _ g2
    have hz : ∀ x ∈ I, x ∉ ({G1, G2} : Finset (Fin (m + 1))) →
        L c x * mulMat m H x c' = 0 := by
      intro x hxI hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, g1, g2, not_or] at hx
      rw [hrow c hc x (by omega), zero_mul]
    have n1 : G1 ∉ ({G2} : Finset (Fin (m + 1))) := by
      simp only [Finset.mem_singleton, Fin.ext_iff, g1, g2]; omega
    rw [← Finset.sum_subset hsub hz, Finset.sum_insert n1, Finset.sum_singleton]
  have l11 := hinv.left G1 (hC1 _ g1) G1 (hC1 _ g1)
  have l12 := hinv.left G1 (hC1 _ g1) G2 (hC2 _ g2)
  have l21 := hinv.left G2 (hC2 _ g2) G1 (hC1 _ g1)
  have l22 := hinv.left G2 (hC2 _ g2) G2 (hC2 _ g2)
  rw [hleft G1 (by omega)] at l11 l12
  rw [hleft G2 (by omega)] at l21 l22
  have d12 : G1 ≠ G2 := fun h => by have := congrArg Fin.val h; omega
  simp only [mulMat_entry, g1, g2] at l11 l12 l21 l22
  norm_num [d12, d12.symm, h0] at l11 l12 l21 l22
  have u0 := coeff_unitU_fin (H := H) L G0
  have u1 := coeff_unitU_fin (H := H) L G1
  have u2 := coeff_unitU_fin (H := H) L G2
  rw [g0] at u0
  rw [g1] at u1
  rw [g2] at u2
  rw [hsum G1 (by omega)] at u1
  rw [hsum G2 (by omega)] at u2
  have z0 : ∑ j : Fin (m + 1), L G0 j * coeff (j : ℕ) H = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hinv.row_eq_zero G0 (hC0 _ g0) j, zero_mul]
  rw [z0] at u0
  have a12 : L G1 G2 = 0 := l12
  refine ⟨?_, ?_, ?_⟩
  · rw [u0]; simp
  · rw [u1, if_neg (by omega)]
    have : L G1 G1 = 1 := by linear_combination l11 - coeff 1 H * a12
    rw [this, a12]; ring
  · rw [u2, if_neg (by omega)]
    have : L G2 G1 = -coeff 1 H := by linear_combination l21 - coeff 1 H * l22
    rw [this, l22]; ring

/-- **The shape of a window of length five in a read.**  Cuts at `g` and `g + 5`, the columns
`g, …, g + 3` and the rows `g + 1, …, g + 4` selected, the row `g` and the column `g + 4` not. -/
structure WinShape (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (C I : Finset (Fin (m + 1)))
    (g : ℕ) : Prop where
  hs : g + 4 < m + 1
  cutL : IsCut L g
  cutR : IsCut L (g + 5)
  hC : ∀ i, i ≤ 3 → ∀ x : Fin (m + 1), (x : ℕ) = g + i → x ∈ C
  hI : ∀ i, 1 ≤ i → i ≤ 4 → ∀ x : Fin (m + 1), (x : ℕ) = g + i → x ∈ I
  hI0 : ∀ x : Fin (m + 1), (x : ℕ) = g → x ∉ I
  hC4 : ∀ x : Fin (m + 1), (x : ℕ) = g + 4 → x ∉ C

/-- **The shape of the start of a read below `p = 3`.**  A cut at `3`, the columns and rows `1, 2`
selected, the position `0` neither a column nor a row. -/
structure PreShape (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (C I : Finset (Fin (m + 1))) :
    Prop where
  hs : 2 < m + 1
  cut3 : IsCut L 3
  C1 : ∀ x : Fin (m + 1), (x : ℕ) = 1 → x ∈ C
  C2 : ∀ x : Fin (m + 1), (x : ℕ) = 2 → x ∈ C
  C0 : ∀ x : Fin (m + 1), (x : ℕ) = 0 → x ∉ C
  I1 : ∀ x : Fin (m + 1), (x : ℕ) = 1 → x ∈ I
  I2 : ∀ x : Fin (m + 1), (x : ℕ) = 2 → x ∈ I
  I0 : ∀ x : Fin (m + 1), (x : ℕ) = 0 → x ∉ I

theorem WinShape.window {g : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (W : WinShape L C I g) (h0 : coeff 0 H = 1)
    (hinv : IsPaddedInverse (mulMat m H) L C I) :
    ext L g (g + 4) ≠ 0 ∧ ext L (g + 1) (g + 4) = -coeff 1 H * ext L g (g + 4) ∧
      ext L (g + 2) (g + 4) = (coeff 1 H ^ 2 - coeff 2 H) * ext L g (g + 4) :=
  cell_window W.hs h0 hinv W.cutL W.cutR W.hC W.hI W.hI0

theorem PreShape.unit {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    (P : PreShape L C I) (h0 : coeff 0 H = 1) (hinv : IsPaddedInverse (mulMat m H) L C I) :
    coeff 0 (unitU m L H) = 1 ∧ coeff 1 (unitU m L H) = -coeff 1 H ∧
      coeff 2 (unitU m L H) = coeff 1 H ^ 2 - coeff 2 H :=
  unit_prefix P.hs h0 hinv P.cut3 P.C1 P.C2 P.C0 P.I1 P.I2 P.I0

section Read

open SkewRestorationClock.Domino SkewRestorationClock.Windows

variable {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
  {g y : Fin (m + 1)}

/-- **The cell input agrees with the unit below `p = 3`** for a cell of window length five. -/
theorem compU_agree_of (hcomp : CompData (toep (m + 1) H) L C I g y) (hy : (y : ℕ) = g + 4)
    (h0 : coeff 0 H = 1)
    (hw : ext L (g + 1) (g + 4) = -coeff 1 H * ext L g (g + 4) ∧
      ext L (g + 2) (g + 4) = (coeff 1 H ^ 2 - coeff 2 H) * ext L g (g + 4))
    (hinv : IsPaddedInverse (mulMat m H) L C I)
    (hu : coeff 0 (unitU m L H) = 1 ∧ coeff 1 (unitU m L H) = -coeff 1 H ∧
      coeff 2 (unitU m L H) = coeff 1 H ^ 2 - coeff 2 H) :
    ∀ k, k < 3 → coeff k (compU H L g y) = coeff k (uSer H L) := by
  have hne := hcomp.ne
  have eg : ext L g (g + 4) = L g y := by rw [← hy]; exact ext_fin L g y
  have e1 : ext L (g + 1) (g + 4) = L ⟨g + 1, by have := y.2; omega⟩ y := by
    rw [← hy]; exact ext_fin L ⟨g + 1, by have := y.2; omega⟩ y
  have e2 : ext L (g + 2) (g + 4) = L ⟨g + 2, by have := y.2; omega⟩ y := by
    rw [← hy]; exact ext_fin L ⟨g + 2, by have := y.2; omega⟩ y
  intro k hk
  rw [uSer_eq_unitU]
  interval_cases k
  · rw [coeff_compU_zero hcomp, hu.1]
  · rw [coeff_compU hcomp (m := 1) (by omega), hu.2.1]
    rw [← e1, hw.1, eg]
    field_simp
  · rw [coeff_compU hcomp (m := 2) (by omega), hu.2.2]
    rw [← e2, hw.2, eg]
    field_simp

/-- **A cell of window length five (`p = 3`, `w = 1`) as a `CellRead`**, from the shapes of the
window and of the start in the read and in the turned read. -/
theorem cellRead_five (hinv : IsPaddedInverse (mulMat m H) L C I) (h0 : coeff 0 H = 1)
    (zc : (0 : Fin (m + 1)) ∉ C) (lr : Fin.rev (0 : Fin (m + 1)) ∉ I) (hy : (y : ℕ) = g + 4)
    (W : WinShape L C I g)
    (Wt : WinShape (antiT L) (I.map Fin.revPerm.toEmbedding) (C.map Fin.revPerm.toEmbedding)
      (y.rev : ℕ))
    (P : PreShape L C I)
    (Pt : PreShape (antiT L) (I.map Fin.revPerm.toEmbedding) (C.map Fin.revPerm.toEmbedding)) :
    CellRead H L C I g y 3 1 (H * uSer H L * uSer H (antiT L)) := by
  have hinv' := isPaddedInverse_antiT hinv
  have hw := W.window h0 hinv
  have hwt := Wt.window h0 hinv'
  have eg : ext L g (g + 4) = L g y := by rw [← hy]; exact ext_fin L g y
  have hcomp : CompData (toep (m + 1) H) L C I g y := by
    rw [toep_eq_mulMat_gen]
    refine ⟨fun i c hic => ?_, hinv, fun x k hx hk => ?_, fun x k hx hk => ?_, ?_, ?_, ?_, ?_⟩
    · rw [mulMat_entry, if_neg (by have := Fin.lt_def.mp hic; omega)]
    · have := W.cutL x k (Fin.lt_def.mp hx) (Fin.le_def.mp hk)
      rwa [ext_fin] at this
    · have := W.cutR x k (by have := Fin.le_def.mp hx; omega)
        (by have := Fin.lt_def.mp hk; omega)
      rwa [ext_fin] at this
    · exact W.hC 0 (by omega) g (by simp)
    · exact W.hI 4 (by omega) le_rfl y (by omega)
    · exact Fin.le_def.mpr (by omega)
    · rw [← eg]; exact hw.1
  have hcomp' := compData_rev hcomp
  have hy' : (g.rev : ℕ) = (y.rev : ℕ) + 4 := by
    simp only [Fin.val_rev]; omega
  have hU : constantCoeff (uSer H L) ≠ 0 := by
    rw [constantCoeff_uSer (by rw [toep_eq_mulMat_gen]; exact hinv) zc]; exact one_ne_zero
  have hU' : constantCoeff (uSer H (antiT L)) ≠ 0 := by
    rw [constantCoeff_uSer (by rw [toep_eq_mulMat_gen]; exact hinv')
      (by
        intro hm
        obtain ⟨a, ha, hav⟩ := Finset.mem_map.mp hm
        apply lr
        have : a = Fin.rev 0 := by rw [← hav]; simp [Fin.revPerm]
        rwa [this] at ha)]
    exact one_ne_zero
  refine ⟨by rw [toep_eq_mulMat_gen]; exact hinv, zc, lr, ?_, hcomp, by omega, by omega, ?_, ?_,
    fun k _ => rfl⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, h0]; exact one_ne_zero
  · intro k hk1 hk2
    exact fw_of_agree (compU_agree_of hcomp hy h0 ⟨hw.2.1, hw.2.2⟩ hinv (P.unit h0 hinv)) hk1 hk2 hU
  · intro k hk1 hk2
    exact fw_of_agree (compU_agree_of hcomp' hy' h0 ⟨hwt.2.1, hwt.2.2⟩ hinv' (Pt.unit h0 hinv'))
      hk1 hk2 hU'

end Read

end SkewRestorationClock.Cell
