/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderMate.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.BorderWindow

/-!
# The borders of a mate as boards, with their selections

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): "Each factor is monic linear in `h_{k_i}` over the smaller letters" and the
division chain over the borders.

`border_board_sel` is `Windows.MateData.border_board` with the selection of the returned board
exposed: the border `i` of a mate `D` is the board `Z_i` of `M_H` of span `e_i - a_i` whose
selected columns are the positions `x` with `a_i + x` in `window D.Qc (a i) (e i + 1)` and whose
selected rows are those with `a_i + x` in `window D.Qr (a i) (e i + 1)`.
`matched_G_small_sel` is `Windows.matched_G_small` for these explicit boards.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows PowerSeries
  SkewRestorationClock.Ribbon

section Border

variable {f : Lambda} {s : ℕ}

/-- **The border board with its selection.** -/
theorem border_board_sel (D : MateData f s) {i : ℕ} (hi : i ≤ D.r) {m : ℕ}
    (hm : D.e i - D.a i = m) :
    ∃ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField, ∃ C I : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) L C I ∧
      (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C ↔
        D.a i + x ∈ window D.Qc (D.a i) (D.e i + 1)) ∧
      (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I ↔
        D.a i + x ∈ window D.Qr (D.a i) (D.e i + 1)) ∧
      coeff m (valueV m L jtSeries) * algebraMap Lambda LambdaField (D.cof i) =
        algebraMap Lambda LambdaField (zMinor toep D.Qr D.Qc D.a D.e i) := by
  have hlt := D.a_lt_e hi
  have hei : D.e i ∉ D.Qr := D.data.e_not_mem i hi
  have hai : D.a i ∉ D.Qc := D.data.a_not_mem i hi
  have hinner : innerMinor toep D.Qr D.Qc D.a D.e i ≠ 0 := fun h =>
    D.inner_ne i hi (h ▸ Ideal.zero_mem _)
  have he : ∀ w ∈ window D.Qr (D.a i) (D.e i + 1), w < D.e i := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hw.2) with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hei
  have ha : ∀ w ∈ window D.Qc (D.a i) (D.e i + 1), D.a i < w := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    rcases lt_or_eq_of_le hw.1.2 with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hai
  obtain ⟨L, C, I, hL, hC, hI, hdet⟩ := window_det_sel
    (W := window D.Qr (D.a i) (D.e i + 1)) (W' := window D.Qc (D.a i) (D.e i + 1)) rfl
    (D.window_card_eq hi).symm hm hlt.le
    (fun w hw => by simp only [window, above, Finset.mem_filter] at hw; exact hw.1.2)
    (fun w hw => by simp only [window, above, Finset.mem_filter] at hw; exact hw.1.2) he
    (fun w hw => by
      simp only [window, above, Finset.mem_filter] at hw; exact Nat.lt_succ_iff.1 hw.2) ha hinner
  refine ⟨L, C, I, hL, hC, hI, ?_⟩
  rw [D.zMinor_eq hi, hdet]
  unfold MateData.cof innerMinor
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

/-- **Matched borders have equal end-input products modulo `f`, for explicit boards.**  The boards
are those of `border_board_sel`, so their selections are known. -/
theorem matched_G_small_sel (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s)
    (D₁ D₂ : MateData f s) {i j : ℕ} (hi : i ≤ D₁.r) (hj : j ≤ D₂.r)
    (hrel : Border.Related f (D₁.border i) (D₂.border j)) {m : ℕ} (hm₁ : D₁.e i - D₁.a i = m)
    (hm₂ : D₂.e j - D₂.a j = m) :
    ∃ (L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))),
      IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁ ∧ IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂ ∧
      (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C₁ ↔
        D₁.a i + x ∈ window D₁.Qc (D₁.a i) (D₁.e i + 1)) ∧
      (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I₁ ↔
        D₁.a i + x ∈ window D₁.Qr (D₁.a i) (D₁.e i + 1)) ∧
      (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C₂ ↔
        D₂.a j + x ∈ window D₂.Qc (D₂.a j) (D₂.e j + 1)) ∧
      (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I₂ ↔
        D₂.a j + x ∈ window D₂.Qr (D₂.a j) (D₂.e j + 1)) ∧
      ∀ d, d < m → s < m - d →
        FSmall f (coeff d (gOf m jtSeries L₁) - coeff d (gOf m jtSeries L₂)) := by
  obtain ⟨L₁, C₁, I₁, hL₁, hC₁, hI₁, h₁⟩ := border_board_sel D₁ hi hm₁
  obtain ⟨L₂, C₂, I₂, hL₂, hC₂, hI₂, h₂⟩ := border_board_sel D₂ hj hm₂
  refine ⟨L₁, L₂, C₁, I₁, C₂, I₂, hL₁, hL₂, hC₁, hI₁, hC₂, hI₂, fun d hd hds => ?_⟩
  refine gOf_small hf hfs hL₁ hL₂ ?_ hd hds
  have hv₁ := D₁.valid_border hfs hi
  have hv₂ := D₂.valid_border hfs hj
  have hc₁ : D₁.cof i ∉ Ideal.span {f} := hv₁.c_ne
  have hc₂ : D₂.cof j ∉ Ideal.span {f} := hv₂.c_ne
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  have hform₁ : zMinor toep D₁.Qr D₁.Qc D₁.a D₁.e i =
      D₁.cof i * MvPolynomial.X (D₁.top i) + D₁.rest i :=
    (D₁.form_border i).symm
  have hform₂ : zMinor toep D₂.Qr D₂.Qc D₂.a D₂.e j =
      D₂.cof j * MvPolynomial.X (D₂.top j) + D₂.rest j :=
    (D₂.form_border j).symm
  have htop : D₁.top i = D₂.top j := hrel.1
  rw [hform₁] at h₁
  rw [hform₂, ← htop] at h₂
  refine ⟨D₁.rest i * D₂.cof j - D₂.rest j * D₁.cof i, D₁.cof i * D₂.cof j, hrel.2,
    fun h => (hprime.mem_or_mem h).elim hc₁ hc₂, ?_⟩
  simp only [map_add, map_mul, map_sub] at h₁ h₂ ⊢
  linear_combination (algebraMap Lambda LambdaField (D₂.cof j)) * h₁ -
    (algebraMap Lambda LambdaField (D₁.cof i)) * h₂

/-- **Every border of the second mate has a matched border of the first, with explicit boards.** -/
theorem mates_G_small_sel (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (D₁ D₂ : MateData f s)
    (hrel : Multiset.Rel (Border.Related f) D₁.borders D₂.borders) {j : ℕ} (hj : j ≤ D₂.r) :
    ∃ i ≤ D₁.r, ∃ m : ℕ, D₁.e i - D₁.a i = m ∧ D₂.e j - D₂.a j = m ∧
      ∃ (L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
        (C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))),
        IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁ ∧
        IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂ ∧
        (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C₁ ↔
          D₁.a i + x ∈ window D₁.Qc (D₁.a i) (D₁.e i + 1)) ∧
        (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I₁ ↔
          D₁.a i + x ∈ window D₁.Qr (D₁.a i) (D₁.e i + 1)) ∧
        (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C₂ ↔
          D₂.a j + x ∈ window D₂.Qc (D₂.a j) (D₂.e j + 1)) ∧
        (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I₂ ↔
          D₂.a j + x ∈ window D₂.Qr (D₂.a j) (D₂.e j + 1)) ∧
        ∀ d, d < m → s < m - d →
          FSmall f (coeff d (gOf m jtSeries L₁) - coeff d (gOf m jtSeries L₂)) := by
  have hmem : D₂.border j ∈ D₂.borders :=
    Multiset.mem_map.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩
  obtain ⟨t, ht, hr⟩ := rel_right_exists hrel hmem
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ht
  have hi' : i ≤ D₁.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have htop : D₁.top i = D₂.top j := hr.1
  have hm : D₁.e i - D₁.a i = D₂.e j - D₂.a j := by
    rw [← D₁.top_coe hi', ← D₂.top_coe hj, htop]
  obtain ⟨L₁, L₂, C₁, I₁, C₂, I₂, h1, h2, h3, h4, h5, h6, h7⟩ :=
    matched_G_small_sel hf hfs D₁ D₂ hi' hj hr rfl hm.symm
  exact ⟨i, hi', _, rfl, hm.symm, L₁, L₂, C₁, I₁, C₂, I₂, h1, h2, h3, h4, h5, h6, h7⟩

end Border

end SkewRestorationClock.Grid
