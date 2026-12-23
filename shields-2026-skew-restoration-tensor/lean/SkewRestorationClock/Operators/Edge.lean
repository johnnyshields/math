/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Edge.lean (neutral strip)
import SkewRestorationClock.Operators.Motion

/-!
# Blocks of the motion between two intervals

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:edge`).

Matrices on `Fin (m+1)` are read through their extension by zero to `ℕ × ℕ` (`ext`), and a block
of a matrix on two windows of length `ℓ` is `blk`.  `block_mul` computes a block of a product
through an intermediate window outside which the products vanish.

Main result: `edge_block`.  Let `f = z^s u`, `T = M_u` and `Z` the multiplication by
`z^{-s} P f` on windows of length `ℓ`.  Under the three cut hypotheses
(`P f` starts at degree `s` or later; no output on a column of the first window precedes it; no
input to a row of the second window follows it) the block from the window `[a, a+ℓ)` to the window
`[a+s, a+s+ℓ)` of `[M_{Pf}, P] + P M_f (1 - P)` is
`B' T (1 - B) + Z B - B' Z`, where `B`, `B'` are the principal blocks of `P` on the two
windows.  This is `eq:edge`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

variable {K : Type*} [Field K] {m : ℕ}

/-- The extension by zero of a matrix on `Fin (m+1)` to `ℕ × ℕ`. -/
def ext (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i j : ℕ) : K :=
  if h : i < m + 1 ∧ j < m + 1 then X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem ext_fin (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i j : Fin (m + 1)) :
    ext X i j = X i j := by
  simp [ext, i.2, j.2]

theorem ext_of_ge_left (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {i : ℕ} (hi : m + 1 ≤ i)
    (j : ℕ) : ext X i j = 0 := by
  simp [ext, not_lt.mpr hi]

theorem ext_of_ge_right (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {j : ℕ} (hj : m + 1 ≤ j)
    (i : ℕ) : ext X i j = 0 := by
  simp [ext, not_lt.mpr hj]

theorem ext_mul (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i j : ℕ) :
    ext (X * Y) i j = ∑ k ∈ range (m + 1), ext X i k * ext Y k j := by
  by_cases h : i < m + 1 ∧ j < m + 1
  · rw [show ext (X * Y) i j = (X * Y) ⟨i, h.1⟩ ⟨j, h.2⟩ from ext_fin (X * Y) ⟨i, h.1⟩ ⟨j, h.2⟩,
      Matrix.mul_apply,
      ← Fin.sum_univ_eq_sum_range (fun k => ext X i k * ext Y k j) (m + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show ext X i k = X ⟨i, h.1⟩ k from ext_fin X ⟨i, h.1⟩ k,
      show ext Y k j = Y k ⟨j, h.2⟩ from ext_fin Y k ⟨j, h.2⟩]
  · rw [ext]
    simp only [h, dite_false]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    by_cases hi : i < m + 1
    · have hj : ¬ j < m + 1 := fun hj => h ⟨hi, hj⟩
      rw [ext_of_ge_right Y (not_lt.mp hj), mul_zero]
    · rw [ext_of_ge_left X (not_lt.mp hi), zero_mul]

/-- The block of `X` from the window starting at `a` to the window starting at `a'`. -/
def blk (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (a a' ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) K :=
  Matrix.of fun i j => ext X (a + i) (a' + j)

/-- A block of a product through the intermediate window `[c, c + ℓ)`, outside which the
products vanish. -/
theorem block_mul (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (a a' c ℓ : ℕ)
    (hc : c + ℓ ≤ m + 1)
    (h0 : ∀ i j : Fin ℓ, ∀ k, (k < c ∨ c + ℓ ≤ k) → ext X (a + i) k * ext Y k (a' + j) = 0) :
    blk (X * Y) a a' ℓ = blk X a c ℓ * blk Y c a' ℓ := by
  ext i j
  simp only [blk, Matrix.of_apply, Matrix.mul_apply]
  rw [ext_mul]
  have hsub : Finset.Ico c (c + ℓ) ⊆ range (m + 1) := fun k hk => by
    simp only [mem_Ico] at hk; simp only [mem_range]; omega
  rw [← Finset.sum_subset hsub (fun k _ hk => by
    simp only [mem_Ico, not_and_or, not_le, not_lt] at hk
    exact h0 i j k (by omega))]
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range (fun k => ext X (a + i) (c + k) * ext Y (c + k) (a' + j)) ℓ]

theorem ext_mulMat (g : K⟦X⟧) (i k : ℕ) :
    ext (mulMat m g) i k = if k ≤ i ∧ i < m + 1 then coeff (i - k) g else 0 := by
  by_cases h : k ≤ i ∧ i < m + 1
  · simp only [h, and_self, ↓reduceIte]
    rw [show ext (mulMat m g) i k = mulMat m g ⟨i, h.2⟩ ⟨k, by omega⟩ from
      ext_fin (mulMat m g) ⟨i, h.2⟩ ⟨k, by omega⟩, mulMat_apply]
    simp [h.1]
  · simp only [h, ↓reduceIte]
    by_cases hh : i < m + 1 ∧ k < m + 1
    · rw [show ext (mulMat m g) i k = mulMat m g ⟨i, hh.1⟩ ⟨k, hh.2⟩ from
        ext_fin (mulMat m g) ⟨i, hh.1⟩ ⟨k, hh.2⟩, mulMat_apply]
      have : ¬ k ≤ i := fun hk => h ⟨hk, hh.1⟩
      simp [this]
    · unfold ext
      simp only [hh, ↓reduceDIte]

section Edge

variable (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ a : ℕ)

/-- The series `P f` for `f = z^s u`. -/
noncomputable def drive : K⟦X⟧ := ofVec m (P *ᵥ coeffVec m ((X : K⟦X⟧) ^ s * u))

/-- `T = M_u` on windows of length `ℓ`. -/
noncomputable def Tmat : Matrix (Fin ℓ) (Fin ℓ) K :=
  Matrix.of fun i j => if (j : ℕ) ≤ i then coeff ((i : ℕ) - j) u else 0

/-- `Z`: multiplication by `z^{-s} P f` on windows of length `ℓ`. -/
noncomputable def Zmat : Matrix (Fin ℓ) (Fin ℓ) K :=
  Matrix.of fun i j => if (j : ℕ) ≤ i then coeff ((i : ℕ) - j + s) (drive P u s) else 0

/-- The cut hypotheses of `eq:edge`: `P f` starts at degree `s` or later; no output on a column of
the first window precedes it; no input to a row of the second window follows it. -/
structure EdgeCuts : Prop where
  start : ∀ n, n < s → coeff n (drive P u s) = 0
  col : ∀ k l, a ≤ l → l < a + ℓ → k < a → ext P k l = 0
  row : ∀ i k, a + s ≤ i → i < a + s + ℓ → a + s + ℓ ≤ k → ext P i k = 0

theorem coeff_shift_mul (n : ℕ) : coeff (n + s) ((X : K⟦X⟧) ^ s * u) = coeff n u := by
  rw [coeff_X_pow_mul']
  simp only [show s ≤ n + s by omega, ↓reduceIte, Nat.add_sub_cancel]

theorem coeff_lt_shift_mul {n : ℕ} (hn : n < s) : coeff n ((X : K⟦X⟧) ^ s * u) = 0 := by
  rw [coeff_X_pow_mul']
  simp only [show ¬ s ≤ n by omega, ↓reduceIte]

/-- The block of `M_g` between the two windows is the Toeplitz block of `z^{-s} g`. -/
theorem blk_mulMat_shift (g : K⟦X⟧) (hg : ∀ n, n < s → coeff n g = 0) (hw : a + s + ℓ ≤ m + 1) :
    blk (mulMat m g) (a + s) a ℓ =
      Matrix.of fun (i j : Fin ℓ) => if (j : ℕ) ≤ i then coeff ((i : ℕ) - j + s) g else 0 := by
  ext i j
  simp only [blk, Matrix.of_apply, ext_mulMat]
  have hi := i.2
  have hj := j.2
  by_cases h : (j : ℕ) ≤ i
  · simp only [show a + (j : ℕ) ≤ a + s + i ∧ a + s + (i : ℕ) < m + 1 by omega, and_self, h,
      ↓reduceIte, show a + s + (i : ℕ) - (a + j) = (i : ℕ) - j + s by omega]
  · simp only [h, ↓reduceIte]
    split_ifs with h2
    · exact hg _ (by omega)
    · rfl

theorem blk_mulMat_drive (hc : EdgeCuts P u s ℓ a) (hw : a + s + ℓ ≤ m + 1) :
    blk (mulMat m (drive P u s)) (a + s) a ℓ = Zmat P u s ℓ :=
  blk_mulMat_shift s ℓ a _ hc.start hw

theorem blk_mulMat_f (hw : a + s + ℓ ≤ m + 1) :
    blk (mulMat m ((X : K⟦X⟧) ^ s * u)) (a + s) a ℓ = Tmat u ℓ := by
  rw [blk_mulMat_shift s ℓ a _ (fun n hn => coeff_lt_shift_mul u s hn) hw]
  ext i j
  simp only [Matrix.of_apply, Tmat]
  split_ifs
  · exact coeff_shift_mul u s _
  · rfl

theorem ext_sub (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i j : ℕ) :
    ext (X - Y) i j = ext X i j - ext Y i j := by
  by_cases h : i < m + 1 ∧ j < m + 1
  · simp [ext, h]
  · unfold ext; simp only [h, ↓reduceDIte]; simp

theorem ext_add (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i j : ℕ) :
    ext (X + Y) i j = ext X i j + ext Y i j := by
  by_cases h : i < m + 1 ∧ j < m + 1
  · simp [ext, h]
  · unfold ext; simp only [h, ↓reduceDIte]; simp

theorem blk_sub (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (a a' ℓ : ℕ) :
    blk (X - Y) a a' ℓ = blk X a a' ℓ - blk Y a a' ℓ := by
  ext i j; simp [blk, ext_sub]

theorem blk_add (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (a a' ℓ : ℕ) :
    blk (X + Y) a a' ℓ = blk X a a' ℓ + blk Y a a' ℓ := by
  ext i j; simp [blk, ext_add]

variable {s ℓ a}

/-- `M_g P` on the two windows, for `g` starting at `s`. -/
theorem blk_mulMat_mul (hc : EdgeCuts P u s ℓ a) (g : K⟦X⟧) (hg : ∀ n, n < s → coeff n g = 0)
    (hw : a + s + ℓ ≤ m + 1) :
    blk (mulMat m g * P) (a + s) a ℓ = blk (mulMat m g) (a + s) a ℓ * blk P a a ℓ := by
  refine block_mul _ _ _ _ _ _ (by omega) fun i j k hk => ?_
  rcases hk with hk | hk
  · rw [hc.col k (a + j) (by omega) (by omega) hk, mul_zero]
  · rw [ext_mulMat]
    split_ifs with h
    · rw [hg _ (by omega), zero_mul]
    · rw [zero_mul]

/-- `P M_g` on the two windows, for `g` starting at `s`. -/
theorem blk_mul_mulMat (hc : EdgeCuts P u s ℓ a) (g : K⟦X⟧) (hg : ∀ n, n < s → coeff n g = 0)
    (hw : a + s + ℓ ≤ m + 1) :
    blk (P * mulMat m g) (a + s) a ℓ = blk P (a + s) (a + s) ℓ * blk (mulMat m g) (a + s) a ℓ := by
  refine block_mul _ _ _ _ _ _ hw fun i j k hk => ?_
  rcases hk with hk | hk
  · rw [ext_mulMat (g := g) k (a + j)]
    split_ifs with h
    · rw [hg _ (by omega), mul_zero]
    · rw [mul_zero]
  · rw [hc.row (a + s + i) k (by omega) (by omega) hk, zero_mul]

/-- `P M_g P` on the two windows, for `g` starting at `s`. -/
theorem blk_mul_mulMat_mul (hc : EdgeCuts P u s ℓ a) (g : K⟦X⟧)
    (hg : ∀ n, n < s → coeff n g = 0) (hw : a + s + ℓ ≤ m + 1) :
    blk (P * mulMat m g * P) (a + s) a ℓ =
      blk (P * mulMat m g) (a + s) a ℓ * blk P a a ℓ := by
  refine block_mul _ _ _ _ _ _ (by omega) fun i j k hk => ?_
  rcases hk with hk | hk
  · rw [hc.col k (a + j) (by omega) (by omega) hk, mul_zero]
  · have : ext (P * mulMat m g) (a + s + i) k = 0 := by
      rw [ext_mul]
      refine Finset.sum_eq_zero fun l hl => ?_
      by_cases hl2 : a + s + ℓ ≤ l
      · rw [hc.row (a + s + i) l (by omega) (by omega) hl2, zero_mul]
      · rw [ext_mulMat (g := g) l k]
        split_ifs with h
        · rw [hg _ (by omega), mul_zero]
        · rw [mul_zero]
    rw [this, zero_mul]

/-- **`eq:edge`**: the block from the window `[a, a + ℓ)` to the window `[a + s, a + s + ℓ)` of
`∂ P = [M_{P f}, P] + P M_f (1 - P)`, `f = z^s u`, is `B' T (1 - B) + Z B - B' Z`. -/
theorem edge_block (hc : EdgeCuts P u s ℓ a) (hw : a + s + ℓ ≤ m + 1) :
    blk (mulMat m (drive P u s) * P - P * mulMat m (drive P u s) +
        P * mulMat m ((X : K⟦X⟧) ^ s * u) * (1 - P)) (a + s) a ℓ =
      blk P (a + s) (a + s) ℓ * Tmat u ℓ * (1 - blk P a a ℓ) + Zmat P u s ℓ * blk P a a ℓ -
        blk P (a + s) (a + s) ℓ * Zmat P u s ℓ := by
  have hf : ∀ n, n < s → coeff n ((X : K⟦X⟧) ^ s * u) = 0 := fun n hn => coeff_lt_shift_mul u s hn
  rw [Matrix.mul_sub, Matrix.mul_one, blk_add, blk_sub, blk_sub,
    blk_mulMat_mul P u hc _ hc.start hw, blk_mul_mulMat P u hc _ hc.start hw,
    blk_mul_mulMat_mul P u hc _ hf hw, blk_mul_mulMat P u hc _ hf hw,
    blk_mulMat_drive P u s ℓ a hc hw, blk_mulMat_f u s ℓ a hw]
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- The cut hypotheses are satisfiable: `P = 1` satisfies them for every `u`, `s`, `ℓ`, `a`. -/
theorem edgeCuts_one : EdgeCuts (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) u s ℓ a where
  start n hn := by
    rw [drive, Matrix.one_mulVec]
    by_cases h : n < m + 1
    · rw [coeff_ofVec_of_lt _ h]
      simp only [coeffVec]
      exact coeff_lt_shift_mul u s hn
    · exact coeff_ofVec_of_not_lt _ h
  col k l hal hla hk := by
    unfold ext
    by_cases h : k < m + 1 ∧ l < m + 1
    · simp only [h, and_self, ↓reduceDIte]
      rw [Matrix.one_apply_ne]
      intro hh
      have := congrArg Fin.val hh
      simp at this
      omega
    · simp only [h, ↓reduceDIte]
  row i k hai hia hk := by
    unfold ext
    by_cases h : i < m + 1 ∧ k < m + 1
    · simp only [h, and_self, ↓reduceDIte]
      rw [Matrix.one_apply_ne]
      intro hh
      have := congrArg Fin.val hh
      simp at this
      omega
    · simp only [h, ↓reduceDIte]

end Edge

end SkewRestorationClock.Operators
