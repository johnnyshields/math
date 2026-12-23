/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyFreeHead.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyWire
import SkewRestorationClock.Cell.CopyHeadAction
import SkewRestorationClock.Grid.LetterFreeSolve
import SkewRestorationClock.Operators.HeadBlocks
import SkewRestorationClock.Ribbon.WindowHH

/-!
# Head blocks at a free head have entries free of the pole letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`): "the free and terminal matrices and the basis `e_j - ρ(e_j) e_w`
use letters only through `w < S`."

For a padded inverse `L` of `M_𝓗` of span `m` with the cuts `IsCut L a` and `IsCut L (a + w + 1)` of
a head `[a, a + w]` and `w < S`:

* `letterFree_jt`: the coefficients of `𝓗` through `w` are free of `h_S`;
* `letterFree_padded`: every entry of a padded inverse of `M_𝓗` of span `w < S` is free of `h_S`;
* `head_block_letterFree`: the head block `P[J, J]` of `P = T(1/U) L T(𝓗 U)` has entries free of
  `h_S` provided `U` has coefficients through `w` free of `h_S` (`LowCoeffs S w U`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Grid SkewRestorationClock.Ribbon
  Matrix Finset PowerSeries

theorem letterFree_jt {S : ℕ+} {i : ℕ} (hi : i < (S : ℕ)) : LetterFree S (coeff i jtSeries) := by
  have h := hh_free_of_lt (t := (i : ℤ)) (b := S) (by exact_mod_cast hi)
  refine ⟨hh (i : ℤ), 1, h, by simp, one_ne_zero, ?_⟩
  simp [jtSeries, coeff_mk]

theorem lowCoeffs_jt {S : ℕ+} {w : ℕ} (hw : w < (S : ℕ)) : LowCoeffs S w jtSeries :=
  fun j hj => letterFree_jt (by omega)

/-- **Entries of a padded inverse of a small square are free of the pole letter.** -/
theorem letterFree_padded {S : ℕ+} {w : ℕ} (hw : w < (S : ℕ))
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C I : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I) (x y : Fin (w + 1)) :
    LetterFree S (L x y) := by
  classical
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ I
    · let M : Matrix I C LambdaField := Matrix.of fun i c => mulMat w jtSeries i c
      let N : Matrix C I LambdaField := Matrix.of fun c i => L c i
      have hNM : N * M = 1 := by
        ext c c'
        rw [Matrix.mul_apply, Matrix.one_apply]
        have := hL.left c c.2 c' c'.2
        rw [← Finset.sum_coe_sort I] at this
        simp only [N, M, Matrix.of_apply]
        rw [this]
        have e : ((c : Fin (w + 1)) = c') ↔ c = c' := Subtype.ext_iff.symm
        simp only [e]
      have hinj : Function.Injective M.mulVec := by
        intro v v' h
        have := congrArg N.mulVec h
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec,
          Matrix.one_mulVec] at this
      have hM : ∀ e i, LetterFree S (M e i) := by
        intro e i
        simp only [M, Matrix.of_apply, mulMat_apply]
        split_ifs with h
        · exact letterFree_jt (by have := (e : Fin (w + 1)).2; omega)
        · exact LetterFree.zero
      have hb : ∀ e : I, LetterFree S ((fun e : I => if (e : Fin (w + 1)) = y then (1 : LambdaField)
          else 0) e) := fun e => by
        simp only; split_ifs
        · exact LetterFree.one
        · exact LetterFree.zero
      have key := LetterFree.solution (S := S) M hM hinj (b := fun e : I =>
          if (e : Fin (w + 1)) = y then (1 : LambdaField) else 0) hb
        (x := fun c : C => L c y) (by
          funext e
          simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
          have := hL.right e e.2 y hy
          rw [← Finset.sum_coe_sort C] at this
          exact this) ⟨x, hx⟩
      exact key
    · rw [hL.col_eq_zero x y hy]; exact LetterFree.zero
  · rw [hL.row_eq_zero x hx y]; exact LetterFree.zero

theorem letterFree_mulMat {S : ℕ+} {w : ℕ} {g : PowerSeries LambdaField} (hg : LowCoeffs S w g)
    (i j : Fin (w + 1)) : LetterFree S (mulMat w g i j) := by
  rw [mulMat_apply]
  split_ifs with h
  · exact hg _ (by have := i.2; omega)
  · exact LetterFree.zero

theorem letterFree_matmul {S : ℕ+} {n : ℕ} {A B : Matrix (Fin n) (Fin n) LambdaField}
    (hA : ∀ i j, LetterFree S (A i j)) (hB : ∀ i j, LetterFree S (B i j)) (i j : Fin n) :
    LetterFree S ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact LetterFree.sum _ _ fun k _ => LetterFree.mul (hA i k) (hB k j)

/-- **The head block at a free head has entries free of the pole letter.**  `L` is a padded
inverse of `M_𝓗` with the cuts at both ends of the head `[a, a + w]`, `w < S`, and `U` has
coefficients through `w` free of `h_S` with `U(0) = 1`. -/
theorem head_block_letterFree {S : ℕ+} {m a w : ℕ} (hw : w < (S : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hwin : a + (w + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) {U : PowerSeries LambdaField}
    (hU : LowCoeffs S w U) (hU0 : constantCoeff U = 1) (i j : Fin (w + 1)) :
    LetterFree S (Operators.blk (projOpOf L jtSeries U) a a (w + 1) i j) := by
  rw [blk_projOpOf L jtSeries U hwin hc1 hc2]
  have hLb := isPaddedInverse_blk hL hwin hc1 hc2
  have h1 : ∀ x y, LetterFree S (mulMat w U⁻¹ x y) := letterFree_mulMat (LowCoeffs.inv hU hU0)
  have h2 : ∀ x y, LetterFree S (Operators.blk L a a (w + 1) x y) := fun x y => letterFree_padded hw hLb x y
  have h3 : ∀ x y, LetterFree S (mulMat w (jtSeries * U) x y) :=
    letterFree_mulMat (LowCoeffs.mul (lowCoeffs_jt hw) hU)
  exact letterFree_matmul (letterFree_matmul h1 h2) h3 i j

theorem isCut_of_lt {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {d : ℕ}
    (h : ∀ x z : Fin (m + 1), (x : ℕ) < d → d ≤ (z : ℕ) → L x z = 0) : IsCut L d := by
  intro k l hk hl
  unfold Operators.ext
  split_ifs with hkl
  · exact h _ _ hk hl
  · rfl

/-- **The head block of the board's projection at a free head** (cuts at `a` and `a + w + 1`) is
free of the pole letter: `Cell.blk (bigP 𝓗 L) a` with `bigP 𝓗 L = projOp m L 𝓗`. -/
theorem bigP_head_letterFree {S : ℕ+} {m a w : ℕ} (hw : w < (S : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hwin : a + w < m + 1)
    (hc1 : ∀ x z : Fin (m + 1), (x : ℕ) < a → a ≤ (z : ℕ) → L x z = 0)
    (hc2 : ∀ x z : Fin (m + 1), (x : ℕ) < a + (w + 1) → a + (w + 1) ≤ (z : ℕ) → L x z = 0)
    (hU : LowCoeffs S w (unitU m L jtSeries)) (h0 : (0 : Fin (m + 1)) ∉ C) (i j : Fin (w + 1)) :
    LetterFree S (blk (w := w) (bigP jtSeries L) a hwin i j) := by
  have hU0 : constantCoeff (unitU m L jtSeries) = 1 := constantCoeff_unitU L jtSeries (hL.row_eq_zero 0 h0)
  have h := head_block_letterFree hw hL (by omega : a + (w + 1) ≤ m + 1) (isCut_of_lt hc1)
    (isCut_of_lt hc2) hU hU0 i j
  rw [bigP_eq_projOp]
  unfold projOp
  convert h using 1
  have ha : (i : ℕ) < w + 1 := i.2
  have hb : (j : ℕ) < w + 1 := j.2
  simp only [blk, Matrix.of_apply, Operators.blk, Operators.ext]
  rw [dif_pos ⟨by omega, by omega⟩]

/-- **The coefficients `ρ_j / ρ_w` of the basis of `R_0` are free of the pole letter** when `W` has
coefficients through `w` free of `h_S`. -/
theorem letterFree_rho_ratio {S : ℕ+} {w : ℕ} {W : PowerSeries LambdaField} (hW : LowCoeffs S w W)
    (j : Fin (w + 1)) :
    LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)) := by
  rw [div_eq_mul_inv]
  refine LetterFree.mul (hW _ (by omega)) (LetterFree.inv (hW _ (by omega)))

end SkewRestorationClock.Cell
