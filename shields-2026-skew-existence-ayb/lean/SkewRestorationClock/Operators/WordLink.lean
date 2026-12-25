/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/WordLink.lean (cited clock)
import SkewRestorationClock.Operators.Diagram
import SkewRestorationClock.Words.Basic
import SkewGluing.CellProfile

/-!
# The closed words of a diagram and its beta lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, the full matrix selects rows `X_B` and columns `Y_B`).

For the cell diagram `P.cells` of a profile `P` (contents `0, …, ξ_0 - 1`) the supports of the
closed words are the ranges of the beta lists: `wordX k = 1` exactly when `k = ξ_i` for some `i`,
and `wordY k = 1` exactly when `k = ζ_i` for some `i`, with both words `0` or `1` valued
(`wordX_cells_eq_one_iff`, `wordY_cells_eq_one_iff`).  Together with `Operators.Diagram` this
identifies the selected rows and columns of the Jacobi--Trudi matrix with `X_B`, `Y_B`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Words

namespace Prof

variable {n : ℕ} (P : Profile n)

/-- `ζ` extended to `ℕ` by `-i` beyond the last row. -/
def xz (i : ℕ) : ℤ := if h : i < n + 1 then P.zeta ⟨i, h⟩ else -(i : ℤ)

/-- `ξ` extended to `ℕ` by `-i` beyond the last row. -/
def xx (i : ℕ) : ℤ := if h : i < n + 1 then P.xi ⟨i, h⟩ else -(i : ℤ)

theorem xz_of_lt {i : ℕ} (h : i < n + 1) : xz P i = P.zeta ⟨i, h⟩ := by simp [xz, h]

theorem xx_of_lt {i : ℕ} (h : i < n + 1) : xx P i = P.xi ⟨i, h⟩ := by simp [xx, h]

theorem xz_of_ge {i : ℕ} (h : n + 1 ≤ i) : xz P i = -(i : ℤ) := by simp [xz, not_lt.mpr h]

theorem xx_of_ge {i : ℕ} (h : n + 1 ≤ i) : xx P i = -(i : ℤ) := by simp [xx, not_lt.mpr h]

theorem xz_nonneg {i : ℕ} (h : i < n + 1) : 0 ≤ xz P i := by
  rw [xz_of_lt P h]; exact P.zeta_nonneg _

theorem xx_pos {i : ℕ} (h : i < n + 1) : 0 < xx P i := by
  rw [xx_of_lt P h]; exact P.xi_pos _

theorem xz_strictAnti {i j : ℕ} (hij : i < j) : xz P j < xz P i := by
  by_cases hj : j < n + 1
  · have hi : i < n + 1 := by omega
    rw [xz_of_lt P hi, xz_of_lt P hj]
    exact P.zeta_strictAnti (show (⟨i, hi⟩ : Fin (n + 1)) < ⟨j, hj⟩ from hij)
  · rw [xz_of_ge P (not_lt.mp hj)]
    by_cases hi : i < n + 1
    · have := xz_nonneg P hi; omega
    · rw [xz_of_ge P (not_lt.mp hi)]; omega

theorem xx_strictAnti {i j : ℕ} (hij : i < j) : xx P j < xx P i := by
  by_cases hj : j < n + 1
  · have hi : i < n + 1 := by omega
    rw [xx_of_lt P hi, xx_of_lt P hj]
    exact P.xi_strictAnti (show (⟨i, hi⟩ : Fin (n + 1)) < ⟨j, hj⟩ from hij)
  · rw [xx_of_ge P (not_lt.mp hj)]
    by_cases hi : i < n + 1
    · have := xx_pos P hi; omega
    · rw [xx_of_ge P (not_lt.mp hi)]; omega

theorem xz_lt_xx {i : ℕ} (h : i < n + 1) : xz P i < xx P i := by
  rw [xz_of_lt P h, xx_of_lt P h]
  have := P.xi_sub_zeta ⟨i, h⟩
  have := P.r_pos ⟨i, h⟩
  omega

theorem xz_le_xx_succ {i : ℕ} (h : i < n) : xz P i ≤ xx P (i + 1) := by
  rw [xz_of_lt P (by omega), xx_of_lt P (by omega)]
  exact P.zeta_le_xi_succ ⟨i, h⟩

theorem xz_n : xz P n = 0 := by
  rw [xz_of_lt P (by omega)]; exact P.zeta_last

theorem xx_zero : xx P 0 = P.xi 0 := by rw [xx_of_lt P (by omega)]; rfl

/-- The rows of the diagonal of content `k` in the cell diagram. -/
theorem mem_diagRows_cells {k i : ℤ} :
    i ∈ diagRows P.cells k ↔
      ∃ j : ℕ, j ≤ n ∧ (j : ℤ) = i ∧ xz P j ≤ k ∧ k < xx P j := by
  rw [mem_diagRows, Profile.mem_cells]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    refine ⟨j, by omega, hj, ?_, ?_⟩
    · rw [xz_of_lt P (by omega)]; subst hj; simp at h1 ⊢; omega
    · rw [xx_of_lt P (by omega)]; subst hj; simp at h2 ⊢; omega
  · rintro ⟨j, hjn, rfl, h1, h2⟩
    refine ⟨⟨j, by omega⟩, rfl, ?_, ?_⟩
    · rw [xz_of_lt P (by omega)] at h1; simp; omega
    · rw [xx_of_lt P (by omega)] at h2; simp; omega

open Classical in
/-- The first row of the diagonal of content `k`: the least `i` with `ζ_i ≤ k`. -/
noncomputable def loIdx (k : ℤ) : ℕ := if h : ∃ i, xz P i ≤ k then Nat.find h else 0

/-- The last row of the diagonal of content `k`: the greatest `i ≤ n` with `k < ξ_i`. -/
noncomputable def hiIdx (k : ℤ) : ℕ := Nat.findGreatest (fun i => k < xx P i) n

variable {P}

theorem exists_lo {k : ℤ} (hk : 0 ≤ k) : ∃ i, xz P i ≤ k := ⟨n, by rw [xz_n]; exact hk⟩

theorem loIdx_spec {k : ℤ} (hk : 0 ≤ k) : xz P (loIdx P k) ≤ k := by
  classical
  unfold loIdx
  simp only [exists_lo hk, ↓reduceDIte]
  exact Nat.find_spec (exists_lo hk)

theorem loIdx_min {k : ℤ} (hk : 0 ≤ k) {i : ℕ} (hi : xz P i ≤ k) : loIdx P k ≤ i := by
  classical
  unfold loIdx
  simp only [exists_lo hk, ↓reduceDIte]
  exact Nat.find_min' _ hi

theorem loIdx_le {k : ℤ} (hk : 0 ≤ k) : loIdx P k ≤ n := loIdx_min hk (by rw [xz_n]; exact hk)

theorem lt_loIdx {k : ℤ} (hk : 0 ≤ k) {i : ℕ} (hi : i < loIdx P k) : k < xz P i := by
  by_contra h
  exact absurd (loIdx_min hk (not_lt.mp h)) (not_le.mpr hi)

theorem hiIdx_spec {k : ℤ} (hk : k < P.xi 0) : k < xx P (hiIdx P k) := by
  have h0 : k < xx P 0 := by rw [xx_zero]; exact hk
  exact Nat.findGreatest_spec (P := fun i => k < xx P i) (Nat.zero_le n) h0

theorem hiIdx_le (k : ℤ) : hiIdx P k ≤ n := Nat.findGreatest_le n

theorem le_hiIdx {k : ℤ} {i : ℕ} (hi : i ≤ n) (h : k < xx P i) : i ≤ hiIdx P k :=
  Nat.le_findGreatest hi h

theorem xx_le_of_gt_hiIdx {k : ℤ} {i : ℕ} (hi : i ≤ n) (h : hiIdx P k < i) : xx P i ≤ k := by
  by_contra hc
  exact absurd (le_hiIdx hi (not_le.mp hc)) (not_le.mpr h)

theorem xz_hiIdx_le {k : ℤ} (hk0 : 0 ≤ k) : xz P (hiIdx P k) ≤ k := by
  by_cases h : hiIdx P k = n
  · rw [h, xz_n]; exact hk0
  · have hlt : hiIdx P k < n := lt_of_le_of_ne (hiIdx_le k) h
    have h1 := xx_le_of_gt_hiIdx (P := P) (k := k) (i := hiIdx P k + 1) (by omega) (by omega)
    exact (xz_le_xx_succ P hlt).trans h1

theorem k_lt_xx_loIdx {k : ℤ} (hk : 0 ≤ k) (hk1 : k < P.xi 0) : k < xx P (loIdx P k) := by
  rcases Nat.eq_zero_or_pos (loIdx P k) with h | h
  · rw [h, xx_zero]; exact hk1
  · obtain ⟨c, hc⟩ : ∃ c, loIdx P k = c + 1 := ⟨loIdx P k - 1, by omega⟩
    have hcn : c < n := by have := loIdx_le (P := P) hk; omega
    have h1 := lt_loIdx hk (show c < loIdx P k by omega)
    rw [hc]
    exact lt_of_lt_of_le h1 (xz_le_xx_succ P hcn)

theorem diagLo_cells {k : ℤ} (hk : 0 ≤ k) (hk1 : k < P.xi 0) : diagLo P.cells k = loIdx P k := by
  have hmem : ((loIdx P k : ℕ) : ℤ) ∈ diagRows P.cells k :=
    (mem_diagRows_cells P).mpr ⟨loIdx P k, loIdx_le hk, rfl, loIdx_spec hk, k_lt_xx_loIdx hk hk1⟩
  have hne : (diagRows P.cells k).Nonempty := ⟨_, hmem⟩
  unfold diagLo
  simp only [hne, ↓reduceDIte]
  refine le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ fun y hy => ?_)
  obtain ⟨j, -, rfl, hj, -⟩ := (mem_diagRows_cells P).mp hy
  exact_mod_cast loIdx_min hk hj

theorem diagHi_cells {k : ℤ} (hk : 0 ≤ k) (hk1 : k < P.xi 0) : diagHi P.cells k = hiIdx P k := by
  have hmem : ((hiIdx P k : ℕ) : ℤ) ∈ diagRows P.cells k :=
    (mem_diagRows_cells P).mpr ⟨hiIdx P k, hiIdx_le k, rfl, xz_hiIdx_le hk, hiIdx_spec hk1⟩
  have hne : (diagRows P.cells k).Nonempty := ⟨_, hmem⟩
  unfold diagHi
  simp only [hne, ↓reduceDIte]
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy => ?_) (Finset.le_max' _ _ hmem)
  obtain ⟨j, hjn, rfl, -, hj⟩ := (mem_diagRows_cells P).mp hy
  exact_mod_cast le_hiIdx hjn hj

theorem contents_cells : contents P.cells = Finset.Ico 0 (P.xi 0) := by
  ext k
  rw [Finset.mem_Ico, mem_contents]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hjn, -, h1, h2⟩ := (mem_diagRows_cells P).mp hi
    have := xz_nonneg P (show j < n + 1 by omega)
    have h3 : xx P j ≤ xx P 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact le_rfl
      · exact (xx_strictAnti P hj).le
    rw [xx_zero] at h3
    omega
  · rintro ⟨hk, hk1⟩
    exact ⟨_, (mem_diagRows_cells P).mpr ⟨loIdx P k, loIdx_le hk, rfl, loIdx_spec hk,
      k_lt_xx_loIdx hk hk1⟩⟩

theorem minContent_cells : minContent P.cells = 0 := by
  have hne : (contents P.cells).Nonempty := by
    rw [contents_cells]; exact ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, P.xi_pos 0⟩⟩
  unfold minContent
  simp only [hne, ↓reduceDIte]
  refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun y hy => ?_)
  · rw [contents_cells]; exact Finset.mem_Ico.mpr ⟨le_rfl, P.xi_pos 0⟩
  · rw [contents_cells] at hy; exact (Finset.mem_Ico.mp hy).1

theorem span_cells : SkewGluing.span P.cells = (P.xi 0).toNat := by
  unfold SkewGluing.span
  rw [contents_cells, Int.card_Ico]
  simp

/-- The bit `Y(k) = ℓ_{k-1} - ℓ_k` is `1` exactly at the values of `ζ`. -/
theorem bitA_cells {k : ℤ} (hk : 1 ≤ k) (hk1 : k < P.xi 0) :
    bitA P.cells k = if ∃ j, j ≤ n ∧ xz P j = k then 1 else 0 := by
  unfold bitA
  rw [diagLo_cells (by omega) (by omega), diagLo_cells (by omega) hk1]
  have hc1 : loIdx P k ≤ loIdx P (k - 1) := loIdx_min (by omega) (by
    have := loIdx_spec (P := P) (k := k - 1) (by omega); omega)
  by_cases h : xz P (loIdx P k) = k
  · have hle : loIdx P (k - 1) ≤ loIdx P k + 1 := by
      refine loIdx_min (by omega) ?_
      have := xz_strictAnti P (show loIdx P k < loIdx P k + 1 by omega)
      omega
    have hne : loIdx P k ≠ loIdx P (k - 1) := by
      intro he
      have := loIdx_spec (P := P) (k := k - 1) (by omega)
      rw [← he] at this; omega
    rw [if_pos ⟨loIdx P k, loIdx_le (by omega), h⟩]
    omega
  · have hlt : xz P (loIdx P k) ≤ k - 1 := by
      have := loIdx_spec (P := P) (k := k) (by omega); omega
    have hle : loIdx P (k - 1) ≤ loIdx P k := loIdx_min (by omega) hlt
    rw [if_neg]
    · omega
    · rintro ⟨j, hjn, hj⟩
      have h1 := loIdx_min (P := P) (k := k) (by omega) hj.le
      rcases h1.lt_or_eq with h2 | h2
      · have := xz_strictAnti P h2
        have := loIdx_spec (P := P) (k := k) (by omega)
        omega
      · exact h (by rw [h2]; exact hj)

/-- The bit `X(k) = h_{k-1} - h_k` is `1` exactly at the values of `ξ`. -/
theorem bitB_cells {k : ℤ} (hk : 1 ≤ k) (hk1 : k < P.xi 0) :
    bitB P.cells k = if ∃ j, j ≤ n ∧ xx P j = k then 1 else 0 := by
  unfold bitB
  rw [diagHi_cells (by omega) (by omega), diagHi_cells (by omega) hk1]
  have hd : hiIdx P k ≤ hiIdx P (k - 1) :=
    le_hiIdx (hiIdx_le k) (by have := hiIdx_spec (P := P) hk1; omega)
  have hspec' := hiIdx_spec (P := P) (k := k - 1) (by omega)
  by_cases h : ∃ j, j ≤ n ∧ xx P j = k
  · obtain ⟨j, hjn, hj⟩ := h
    have hgt : hiIdx P k < j := by
      by_contra hc
      have : xx P (hiIdx P k) ≤ xx P j := by
        rcases (not_lt.mp hc).lt_or_eq with h2 | h2
        · exact (xx_strictAnti P h2).le
        · rw [h2]
      have := hiIdx_spec (P := P) hk1
      omega
    have hd1 : j ≤ hiIdx P (k - 1) := le_hiIdx hjn (by omega)
    have hd2 : hiIdx P (k - 1) ≤ hiIdx P k + 1 := by
      by_contra hc
      have h1 := xx_le_of_gt_hiIdx (P := P) (k := k) (i := hiIdx P k + 1) (by omega) (by omega)
      have h2 := xx_strictAnti P (show hiIdx P k + 1 < hiIdx P (k - 1) by omega)
      omega
    rw [if_pos ⟨j, hjn, hj⟩]
    omega
  · have : hiIdx P (k - 1) ≤ hiIdx P k := by
      by_contra hc
      have h1 := xx_le_of_gt_hiIdx (P := P) (k := k) (i := hiIdx P (k - 1)) (hiIdx_le _)
        (by omega)
      exact h ⟨hiIdx P (k - 1), hiIdx_le _, by omega⟩
    rw [if_neg h]
    omega

theorem exists_xz_iff (k : ℤ) : (∃ j, j ≤ n ∧ xz P j = k) ↔ ∃ i : Fin (n + 1), P.zeta i = k := by
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨⟨j, by omega⟩, by rw [← h, xz_of_lt P (by omega)]⟩
  · rintro ⟨i, h⟩
    exact ⟨i, by omega, by rw [xz_of_lt P i.2]; simpa using h⟩

theorem exists_xx_iff (k : ℤ) : (∃ j, j ≤ n ∧ xx P j = k) ↔ ∃ i : Fin (n + 1), P.xi i = k := by
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨⟨j, by omega⟩, by rw [← h, xx_of_lt P (by omega)]⟩
  · rintro ⟨i, h⟩
    exact ⟨i, by omega, by rw [xx_of_lt P i.2]; simpa using h⟩

/-- **The word `Y` of the cell diagram is the indicator of the range of `ζ`.** -/
theorem wordY_cells (k : ℕ) :
    wordY P.cells k = if ∃ i : Fin (n + 1), P.zeta i = k then 1 else 0 := by
  have hx0 := P.xi_pos 0
  unfold wordY
  rw [span_cells, minContent_cells]
  by_cases h0 : k = 0
  · subst h0
    rw [if_pos rfl, if_pos]
    exact ⟨Fin.last n, by simp [P.zeta_last]⟩
  · rw [if_neg h0]
    by_cases hk : k < (P.xi 0).toNat
    · rw [if_pos hk, zero_add, bitA_cells (by omega) (by omega)]
      by_cases hh : ∃ i : Fin (n + 1), P.zeta i = k
      · simp only [(exists_xz_iff _).mpr hh, hh, ↓reduceIte]
      · simp only [mt (exists_xz_iff _).mp hh, hh, ↓reduceIte]
    · rw [if_neg hk, if_neg]
      rintro ⟨i, hi⟩
      have h1 := P.xi_sub_zeta i
      have h2 := P.r_pos i
      have h3 : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
      omega

/-- **The word `X` of the cell diagram is the indicator of the range of `ξ`.** -/
theorem wordX_cells (k : ℕ) :
    wordX P.cells k = if ∃ i : Fin (n + 1), P.xi i = k then 1 else 0 := by
  have hx0 := P.xi_pos 0
  unfold wordX
  rw [span_cells, minContent_cells]
  by_cases h0 : k = 0
  · subst h0
    rw [if_pos rfl, if_neg]
    rintro ⟨i, hi⟩
    have := P.xi_pos i
    omega
  · rw [if_neg h0]
    by_cases hk : k < (P.xi 0).toNat
    · rw [if_pos hk, zero_add, bitB_cells (by omega) (by omega)]
      by_cases hh : ∃ i : Fin (n + 1), P.xi i = k
      · simp only [(exists_xx_iff _).mpr hh, hh, ↓reduceIte]
      · simp only [mt (exists_xx_iff _).mp hh, hh, ↓reduceIte]
    · rw [if_neg hk]
      by_cases hk2 : k = (P.xi 0).toNat
      · rw [if_pos hk2, if_pos]
        exact ⟨0, by omega⟩
      · rw [if_neg hk2, if_neg]
        rintro ⟨i, hi⟩
        have h3 : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
        omega

theorem wordY_cells_eq_one_iff (k : ℕ) :
    wordY P.cells k = 1 ↔ ∃ i : Fin (n + 1), P.zeta i = k := by
  rw [wordY_cells]; split_ifs with h <;> simp [h]

theorem wordX_cells_eq_one_iff (k : ℕ) :
    wordX P.cells k = 1 ↔ ∃ i : Fin (n + 1), P.xi i = k := by
  rw [wordX_cells]; split_ifs with h <;> simp [h]

end Prof

section Translate

variable {D : Diagram} (v : ℤ × ℤ)

theorem mem_diagRows_translate {k i : ℤ} :
    i ∈ diagRows (translate v D) (k + (v.2 - v.1)) ↔ i - v.1 ∈ diagRows D k := by
  rw [mem_diagRows, mem_diagRows, mem_translate]
  have : (i, i + (k + (v.2 - v.1))) - v = (i - v.1, i - v.1 + k) := by
    ext <;> simp <;> ring
  rw [this]

theorem diagLo_translate {k : ℤ} (h : (diagRows D k).Nonempty) :
    diagLo (translate v D) (k + (v.2 - v.1)) = diagLo D k + v.1 := by
  have hT : (diagRows (translate v D) (k + (v.2 - v.1))).Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i + v.1, (mem_diagRows_translate v).mpr (by simpa using hi)⟩
  unfold diagLo
  simp only [h, hT, ↓reduceDIte]
  refine le_antisymm (Finset.min'_le _ _ ?_) ?_
  · exact (mem_diagRows_translate v).mpr (by simpa using Finset.min'_mem _ h)
  · have := (mem_diagRows_translate v).mp (Finset.min'_mem _ hT)
    have := Finset.min'_le _ _ this
    omega

theorem diagHi_translate {k : ℤ} (h : (diagRows D k).Nonempty) :
    diagHi (translate v D) (k + (v.2 - v.1)) = diagHi D k + v.1 := by
  have hT : (diagRows (translate v D) (k + (v.2 - v.1))).Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i + v.1, (mem_diagRows_translate v).mpr (by simpa using hi)⟩
  unfold diagHi
  simp only [h, hT, ↓reduceDIte]
  refine le_antisymm ?_ (Finset.le_max' _ _ ?_)
  · have := (mem_diagRows_translate v).mp (Finset.max'_mem _ hT)
    have := Finset.le_max' _ _ this
    omega
  · exact (mem_diagRows_translate v).mpr (by simpa using Finset.max'_mem _ h)

theorem contents_translate : contents (translate v D) = (contents D).image (· + (v.2 - v.1)) := by
  ext k
  simp only [mem_contents, Finset.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨k - (v.2 - v.1), ?_, by ring⟩
    have hi' : i ∈ diagRows (translate v D) ((k - (v.2 - v.1)) + (v.2 - v.1)) := by
      rwa [sub_add_cancel]
    exact ⟨i - v.1, (mem_diagRows_translate v).mp hi'⟩
  · rintro ⟨k', ⟨i, hi⟩, rfl⟩
    exact ⟨i + v.1, (mem_diagRows_translate v).mpr (by simpa using hi)⟩

theorem span_translate : span (translate v D) = span D := by
  unfold SkewGluing.span
  rw [contents_translate, Finset.card_image_of_injective _ (add_left_injective _)]

theorem minContent_translate (hD : D.Nonempty) :
    minContent (translate v D) = minContent D + (v.2 - v.1) := by
  have hne : (contents D).Nonempty := hD.image _
  have hne' : (contents (translate v D)).Nonempty := by
    rw [contents_translate]; exact hne.image _
  unfold minContent
  simp only [hne, hne', ↓reduceDIte]
  refine le_antisymm (Finset.min'_le _ _ ?_) ?_
  · rw [contents_translate]
    exact Finset.mem_image.mpr ⟨_, Finset.min'_mem _ hne, rfl⟩
  · have hm : (contents (translate v D)).min' hne' ∈ (contents D).image (· + (v.2 - v.1)) := by
      rw [← contents_translate]; exact Finset.min'_mem _ hne'
    obtain ⟨k, hk, hk2⟩ := Finset.mem_image.mp hm
    have := Finset.min'_le _ _ hk
    omega

theorem nonempty_diagRows_of_lt (hD : IsConnectedSkew D) {j : ℕ} (hj : j < span D) :
    (diagRows D (minContent D + j)).Nonempty := by
  have h' := isConnectedSkew_iff_diagonal.mp hD
  have hs := span_eq_of_isConnectedSkew hD
  rw [← mem_contents, h'.contents_eq, Finset.mem_Icc]
  omega

theorem bitA_translate (hD : IsConnectedSkew D) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < span D) :
    bitA (translate v D) (minContent (translate v D) + j) = bitA D (minContent D + j) := by
  have hne := (isConnectedSkew_iff_diagonal.mp hD).1
  rw [minContent_translate v hne]
  unfold bitA
  have e1 : minContent D + (v.2 - v.1) + j - 1 = (minContent D + j - 1) + (v.2 - v.1) := by ring
  have e2 : minContent D + (v.2 - v.1) + j = (minContent D + j) + (v.2 - v.1) := by ring
  have h1 : (diagRows D (minContent D + j - 1)).Nonempty := by
    have := nonempty_diagRows_of_lt hD (show j - 1 < span D by omega)
    rwa [show minContent D + ((j - 1 : ℕ) : ℤ) = minContent D + j - 1 by push_cast [Nat.cast_sub hj1]; ring]
      at this
  rw [e1, e2, diagLo_translate v h1, diagLo_translate v (nonempty_diagRows_of_lt hD hj)]
  ring

theorem bitB_translate (hD : IsConnectedSkew D) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < span D) :
    bitB (translate v D) (minContent (translate v D) + j) = bitB D (minContent D + j) := by
  have hne := (isConnectedSkew_iff_diagonal.mp hD).1
  rw [minContent_translate v hne]
  unfold bitB
  have e1 : minContent D + (v.2 - v.1) + j - 1 = (minContent D + j - 1) + (v.2 - v.1) := by ring
  have e2 : minContent D + (v.2 - v.1) + j = (minContent D + j) + (v.2 - v.1) := by ring
  have h1 : (diagRows D (minContent D + j - 1)).Nonempty := by
    have := nonempty_diagRows_of_lt hD (show j - 1 < span D by omega)
    rwa [show minContent D + ((j - 1 : ℕ) : ℤ) = minContent D + j - 1 by push_cast [Nat.cast_sub hj1]; ring]
      at this
  rw [e1, e2, diagHi_translate v h1, diagHi_translate v (nonempty_diagRows_of_lt hD hj)]
  ring

theorem wordY_translate (hD : IsConnectedSkew D) (k : ℕ) :
    wordY (translate v D) k = wordY D k := by
  unfold wordY
  rw [span_translate]
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases hk : k < span D
    · simp only [h0, hk, ↓reduceIte]
      exact bitA_translate v hD (by omega) hk
    · simp [h0, hk]

theorem wordX_translate (hD : IsConnectedSkew D) (k : ℕ) :
    wordX (translate v D) k = wordX D k := by
  unfold wordX
  rw [span_translate]
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases hk : k < span D
    · simp only [h0, hk, ↓reduceIte]
      exact bitB_translate v hD (by omega) hk
    · simp [h0, hk]

end Translate

/-- **The supports of the closed words of a connected diagram are the ranges of the beta lists of
its profile.** -/
theorem wordX_eq_one_iff {B : Diagram} (hB : IsConnectedSkew B) (k : ℕ) :
    wordX B k = 1 ↔ ∃ i : Fin ((cellProfile B).1 + 1), ((cellProfile B).2).xi i = k := by
  obtain ⟨v, hv⟩ := hB.exists_translate_cells
  have : wordX B k = wordX ((cellProfile B).2.cells) k := by
    conv_lhs => rw [hv]
    exact wordX_translate v ((cellProfile B).2.isConnectedSkew_cells) k
  rw [this]
  exact Prof.wordX_cells_eq_one_iff k

theorem wordY_eq_one_iff {B : Diagram} (hB : IsConnectedSkew B) (k : ℕ) :
    wordY B k = 1 ↔ ∃ i : Fin ((cellProfile B).1 + 1), ((cellProfile B).2).zeta i = k := by
  obtain ⟨v, hv⟩ := hB.exists_translate_cells
  have : wordY B k = wordY ((cellProfile B).2.cells) k := by
    conv_lhs => rw [hv]
    exact wordY_translate v ((cellProfile B).2.isConnectedSkew_cells) k
  rw [this]
  exact Prof.wordY_cells_eq_one_iff k

namespace Prof

variable {n : ℕ} (P : Profile n)

/-- The selected rows of the full matrix are `X_B`. -/
theorem image_rowIdx_eq_wordX :
    Finset.univ.image (rowIdx P) =
      Finset.univ.filter (fun k : Fin (span P + 1) => wordX P.cells k = 1) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  rw [wordX_cells_eq_one_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, by simp [rowIdx]; exact (P.xi_pos i).le⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Fin.ext (by simp [rowIdx]; omega)⟩

/-- The selected columns of the full matrix are `Y_B`. -/
theorem image_colIdx_eq_wordY :
    Finset.univ.image (colIdx P) =
      Finset.univ.filter (fun k : Fin (span P + 1) => wordY P.cells k = 1) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  rw [wordY_cells_eq_one_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, by simp [colIdx]; exact P.zeta_nonneg i⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Fin.ext (by simp [colIdx]; omega)⟩

end Prof

namespace Prof

variable {n : ℕ} (P : Profile n)

/-- The cells of the interior `B^- = {x ∈ B : x + (1,1) ∈ B}`: row `i < n` occupies the columns
`[ζ_i + i, ξ_{i+1} + i)`, the row of the diagram with beta lists `ξ ∘ succ`, `ζ ∘ castSucc`. -/
noncomputable def interiorCells : Diagram :=
  Finset.univ.biUnion fun i : Fin n =>
    (Finset.Ico (P.zeta i.castSucc + i) (P.xi i.succ + i)).image fun j => ((i : ℤ), j)

theorem mem_interiorCells {a b : ℤ} :
    (a, b) ∈ interiorCells P ↔
      ∃ i : Fin n, (i : ℤ) = a ∧ P.zeta i.castSucc + i ≤ b ∧ b < P.xi i.succ + i := by
  simp only [interiorCells, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨i, j, hj, rfl, rfl⟩
    exact ⟨i, rfl, hj⟩
  · rintro ⟨i, rfl, hj⟩
    exact ⟨i, b, hj, rfl, rfl⟩

/-- **`B^- = {x ∈ B : x + (1,1) ∈ B}` is the diagram of the beta lists `ξ ∘ succ`, `ζ ∘ castSucc`**,
whose Jacobi--Trudi determinant is the corner determinant of the proper square. -/
theorem interior_eq_interiorCells :
    P.cells.filter (fun x => x + (1, 1) ∈ P.cells) = interiorCells P := by
  ext ⟨a, b⟩
  rw [Finset.mem_filter, mem_interiorCells, Profile.mem_cells]
  constructor
  · rintro ⟨⟨i, hia, h1, h2⟩, hmem⟩
    have hmem' : (a + 1, b + 1) ∈ P.cells := by simpa using hmem
    obtain ⟨i', hi', h3, h4⟩ := Profile.mem_cells.mp hmem'
    have hi'i : (i' : ℕ) = (i : ℕ) + 1 := by omega
    have hin : (i : ℕ) < n := by have := i'.2; omega
    refine ⟨⟨i, hin⟩, hia, ?_, ?_⟩
    · simpa using h1
    · have : (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1)) = i' := Fin.ext hi'i.symm
      have h5 : P.xi (⟨i, hin⟩ : Fin n).succ = P.xi i' := by
        congr 1
      rw [h5]; simp; omega
  · rintro ⟨j, hja, h1, h2⟩
    have hz := P.zeta_strictAnti (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
    have hx := P.xi_strictAnti (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
    refine ⟨⟨j.castSucc, hja, by simpa using h1, ?_⟩, ?_⟩
    · simp; omega
    · have : (((a, b) + (1, 1) : ℤ × ℤ)) ∈ P.cells :=
        Profile.mem_cells.mpr ⟨j.succ, by simp [← hja], ?_, ?_⟩
      · exact this
      · simp; omega
      · simp; omega

end Prof

end SkewRestorationClock.Operators
