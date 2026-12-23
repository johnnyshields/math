/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from SkewRestorationBash/OrdinaryStrideProjection.lean (private
-- `stride_window_sum`).
import SkewRestorationBash.Exit.MultipleResidueRun
import SkewRestorationBash.MaximalPacketProjection

/-!
# The first-order response to a spectator on a central window

For the embedded negative inverse `P` of an embedded profile with true square cuts at `a` and
`a + len`, the creation column `g = e₀ + P H e₀` of the Toeplitz raw matrix `H = T(raw)` and a
derivation `D` that moves the single raw letter `raw (a + d)` among the letters below `a + len`
(`D (raw m) = [m = a + d]`; the letters from `a + len` on may move arbitrarily), the response of `g`
and of the residual `H g` on the window is

* `(D g)|_J = Q G e_d`, and
* `(D (H g))|_J = (1 + H_J Q) G e_d`,

with `Q = P|_J`, `H_J = H|_J` and `G = T(g)|_J`.  Both follow from the creation-column derivative
`D g = P (∂H) g` and the two cuts: the cut at `a` makes the columns below `a` invisible to a
spectator at `d ≥ a`, and the cut at `a + len` makes the later letters invisible to the window.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Shields

section Window

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K] {N : ℕ}

/-- A function on `Fin N` vanishing off a window sums over the window. -/
theorem multiple_sum_over_window {a len : ℕ} (h : a + len ≤ N) (f : Fin N → K)
    (hz : ∀ i : Fin N, i.val < a ∨ a + len ≤ i.val → f i = 0) :
    ∑ i, f i = ∑ j : Fin len, f (strideWindow h j) := by
  have hinj : Function.Injective (strideWindow h : Fin len → Fin N) := by
    intro i j hij
    apply Fin.ext
    have he := congrArg Fin.val hij
    change a + i.val = a + j.val at he
    omega
  calc
    _ = ∑ i ∈ (Finset.univ : Finset (Fin len)).image (strideWindow h), f i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hz i ?_
      by_contra hn
      have hx : i.val - a < len := by omega
      apply hi
      refine Finset.mem_image.mpr ⟨⟨i.val - a, hx⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      change a + (i.val - a) = i.val
      omega
    _ = _ := Finset.sum_image hinj.injOn

/-- The shift column: the raw matrix differentiated by a derivation moving the letter at `a + d`
acts on a column as that column shifted by `a + d`. -/
theorem multiple_raw_shift_column (D : Derivation R K K) (raw : ℕ → K) (a len : ℕ) (dd : ℕ)
    (hraw : ∀ m < a + len, D (raw m) = if m = dd then 1 else 0) (g : Fin N → K)
    (k : Fin N) (hk : k.val < a + len) :
    (matrixDerivative D (toeplitzLower raw N) *ᵥ g) k =
      if h : dd ≤ k.val then columnCoefficients g (k.val - dd) else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hdd : dd ≤ k.val
  · rw [dif_pos hdd]
    have hl : k.val - dd < N := by have := k.isLt; omega
    rw [Finset.sum_eq_single (⟨k.val - dd, hl⟩ : Fin N)]
    · have : matrixDerivative D (toeplitzLower raw N) k ⟨k.val - dd, hl⟩ = 1 := by
        change D (toeplitzLower raw N k ⟨k.val - dd, hl⟩) = 1
        rw [toeplitzLower_apply, ite_eq_left (by change k.val - dd ≤ k.val; omega)]
        rw [hraw _ (by change k.val - (k.val - dd) < a + len; omega)]
        simp only
        rw [if_pos (by omega)]
      rw [this, one_mul]
      simp only [columnCoefficients, hl, dif_pos]
    · intro l _ hl
      have : matrixDerivative D (toeplitzLower raw N) k l = 0 := by
        change D (toeplitzLower raw N k l) = 0
        rw [toeplitzLower_apply]
        split_ifs with hle
        · rw [hraw _ (by omega)]
          rw [if_neg]
          intro he
          apply hl
          apply Fin.ext
          change l.val = k.val - dd
          omega
        · exact map_zero D
      rw [this, zero_mul]
    · simp
  · rw [dif_neg hdd]
    refine Finset.sum_eq_zero fun l _ => ?_
    have : matrixDerivative D (toeplitzLower raw N) k l = 0 := by
      change D (toeplitzLower raw N k l) = 0
      rw [toeplitzLower_apply]
      split_ifs with hle
      · rw [hraw _ (by omega)]
        rw [if_neg]
        omega
      · exact map_zero D
    rw [this, zero_mul]

section Formula

variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- **The spectator-derivative formulas on a central window.**  For `i` in the window `[a, a+len)`
and the spectator at `a + d`:
`D (g_i) = (Q G)_{i d}` and `D ((H g)_i) = ((1 + H_J Q) G)_{i d}`. -/
theorem spectator_window_formulas [NeZero N] (D : Derivation R K K) (raw : ℕ → K)
    (rows : I ↪ Fin N) (cols : C ↪ Fin N) (B : Matrix C I K)
    (hAB : (toeplitzLower raw N).submatrix rows cols * B = 1)
    (hBA : B * (toeplitzLower raw N).submatrix rows cols = 1)
    {a len : ℕ} (h : a + len ≤ N) (dd : Fin len)
    (hL : HasPhysicalInverseCut (embeddedNegativeInverse rows cols B) a)
    (hR : HasPhysicalInverseCut (embeddedNegativeInverse rows cols B) (a + len))
    (hraw : ∀ m < a + len, D (raw m) = if m = a + dd.val then 1 else 0) (i : Fin len) :
    let H := toeplitzLower raw N
    let P := embeddedNegativeInverse rows cols B
    let g := creationColumn P H (Pi.single 0 1)
    let G := toeplitzLower (columnCoefficients g) len
    let Q := P.submatrix (strideWindow h) (strideWindow h)
    D (g (strideWindow h i)) = (Q * G) i dd ∧
      D ((H *ᵥ g) (strideWindow h i)) =
        ((1 + H.submatrix (strideWindow h) (strideWindow h) * Q) * G) i dd := by
  intro H P g G Q
  have hP := embedded_negative_inverse_derivative D rows cols H B hAB hBA
  have hd := creation_column_derivative D P H (Pi.single 0 1) (column_derivative_basis D 0) hP
  set y : Fin N → K := matrixDerivative D H *ᵥ g with hy
  have hyk (k : Fin N) (hk : k.val < a + len) :
      y k = if hh : a + dd.val ≤ k.val then columnCoefficients g (k.val - (a + dd.val)) else 0 :=
    multiple_raw_shift_column D raw a len (a + dd.val) hraw g k hk
  have hyz (k : Fin N) (hk : k.val < a + dd.val) : y k = 0 := by
    rw [hyk k (by have := dd.isLt; omega), dif_neg (by omega)]
  have hyw (j : Fin len) : y (strideWindow h j) = G j dd := by
    rw [hyk _ (by have := j.isLt; change a + j.val < a + len; omega)]
    change _ = toeplitzLower (columnCoefficients g) len j dd
    rw [toeplitzLower_apply]
    by_cases hj : dd.val ≤ j.val
    · rw [dif_pos (by change a + dd.val ≤ a + j.val; omega), ite_eq_left hj]
      congr 1
      change a + j.val - (a + dd.val) = j.val - dd.val
      omega
    · rw [dif_neg (by change ¬ a + dd.val ≤ a + j.val; omega), ite_eq_right hj]
  -- the response of the creation column
  have hPy (l : Fin N) (hl : l.val < a + len) : (P *ᵥ y) l =
      ∑ j : Fin len, P l (strideWindow h j) * y (strideWindow h j) := by
    rw [Matrix.mulVec, dotProduct]
    apply multiple_sum_over_window h
    intro k hk
    rcases hk with hk | hk
    · rw [hyz k (by have := dd.isLt; omega), mul_zero]
    · rw [show P l k = 0 from hR l k hl hk, zero_mul]
  have hz0 (l : Fin N) (hl : l.val < a) : (P *ᵥ y) l = 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.val < a + dd.val
    · rw [hyz k hk, mul_zero]
    · rw [show P l k = 0 from hL l k hl (by omega), zero_mul]
  have hrow (j : Fin len) : (P *ᵥ y) (strideWindow h j) = (Q * G) j dd := by
    rw [hPy _ (by have := j.isLt; change a + j.val < a + len; omega)]
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j' _ => by rw [hyw]; rfl
  constructor
  · have he := congrFun hd (strideWindow h i)
    change D (g (strideWindow h i)) = (P *ᵥ y) (strideWindow h i) at he
    rw [he, hrow]
  · have hmv := column_derivative_mulVec D H g
    have he := congrFun hmv (strideWindow h i)
    have hdg : columnDerivative D g = P *ᵥ y := hd
    change D ((H *ᵥ g) (strideWindow h i)) =
      (matrixDerivative D H *ᵥ g + H *ᵥ columnDerivative D g) (strideWindow h i) at he
    rw [he, hdg, Pi.add_apply]
    have h1 : (matrixDerivative D H *ᵥ g) (strideWindow h i) = G i dd := hyw i
    have h2 : (H *ᵥ (P *ᵥ y)) (strideWindow h i) =
        (H.submatrix (strideWindow h) (strideWindow h) * (Q * G)) i dd := by
      rw [Matrix.mulVec, dotProduct]
      rw [multiple_sum_over_window h]
      · rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hrow j]
        rfl
      · intro l hl
        rcases hl with hl | hl
        · rw [hz0 l hl, mul_zero]
        · have : H (strideWindow h i) l = 0 := by
            change toeplitzLower raw N _ _ = 0
            rw [toeplitzLower_apply, ite_eq_right]
            change ¬ l.val ≤ a + i.val
            have := i.isLt
            omega
          rw [this, zero_mul]
    rw [h1, h2, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.add_apply]

end Formula

end Window


end SkewRestorationBash
