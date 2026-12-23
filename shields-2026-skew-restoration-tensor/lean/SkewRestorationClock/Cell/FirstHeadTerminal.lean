/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FirstHeadTerminal.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cell.AdmitBoard

/-!
# The terminal inclusion in the first head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `prop:admission`): "The terminal containment in that head follows from `eq:free-first`
by the two tests `e_i/g, e_i/v` in `lem:admit-test`, using the first head instead of the initial
one."

Let `B_a` and `T` be the blocks of `projOp m L H` at a window `a` (cuts at `a` and `a + w + 1`)
and at the terminal window `b = m - w`, and suppose `B_a x = T x` for `x ∈ R_0` (`eq:free-first`).

* `terminal_col_in_head`: a selected terminal column `b + i` gives a selected column `a + i`.
* `terminal_row_out_head`: an unselected terminal row `b + i` (`i < w`) gives an unselected row
  `a + i`.

These are the two tests of `lem:admit-test` run at the window `a`; with the exact equality
`B_a x = T x` the constants of `admit_board_cols` and `admit_board_rows` do not appear.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {m : ℕ}

section Terminal

variable {a b w : ℕ} {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
  {C I : Finset (Fin (m + 1))}

/-- **A selected terminal column is a selected column of the first head.** -/
theorem terminal_col_in_head (hbm : b + w = m)
    (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) (hwa : a + (w + 1) ≤ m + 1)
    (ca : IsCut L a) (caw : IsCut L (a + (w + 1))) (cb : IsCut L b)
    (hfree : ∀ x, rhoRow w (boardW m L H) ⬝ᵥ x = 0 →
      blk (projOp m L H) a a (w + 1) *ᵥ x = blk (projOp m L H) b b (w + 1) *ᵥ x)
    {i : ℕ} (hi : i ≤ w) (hbi : (⟨b + i, by omega⟩ : Fin (m + 1)) ∈ C) :
    (⟨a + i, by omega⟩ : Fin (m + 1)) ∈ C := by
  have hwb : b + (w + 1) ≤ m + 1 := by omega
  obtain ⟨hL', h0', hlast'⟩ := Ribbon.board_antiT hL h0 hlast
  have hU0 : constantCoeff (unitU m L H) = 1 := constantCoeff_unitU L H (hL.row_eq_zero 0 h0)
  have hU : constantCoeff (unitU m L H) ≠ 0 := by rw [hU0]; exact one_ne_zero
  have hUU : unitU m L H * (unitU m L H)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hU
  set U := unitU m L H with hUdef
  set x : Fin (w + 1) → K := coeffVec w ((X : K⟦X⟧) ^ i * U⁻¹) with hx
  have hx0 : rhoRow w (boardW m L H) ⬝ᵥ x = 0 := by
    rw [hx, rhoRow_dot_coeffVec]
    have e1 : boardW m L H * ((X : K⟦X⟧) ^ i * U⁻¹) = (X : K⟦X⟧) ^ i * valueV m (antiT L) H := by
      unfold boardW wOf valueV
      calc H * (unitU m L H * unitU m (antiT L) H) * ((X : K⟦X⟧) ^ i * U⁻¹)
          = (U * U⁻¹) * ((X : K⟦X⟧) ^ i * (H * unitU m (antiT L) H)) := by rw [hUdef]; ring
        _ = _ := by rw [hUU, one_mul]
    rw [e1, coeff_X_pow_mul', if_pos hi]
    have hmem : (⟨w - i, by omega⟩ : Fin (m + 1)) ∈ C.map Fin.revPerm.toEmbedding := by
      rw [Finset.mem_map_equiv]
      convert hbi using 1
      apply Fin.ext
      simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
      omega
    have := coeff_valueV_of_mem hL' hmem
    simpa [coeffVec] using this
  have hcutb : IsCut L (b + (w + 1)) := by
    have : b + (w + 1) = m + 1 := by omega
    rw [this]; exact isCut_top L
  have hAx := head_apply (w := w) H L hwa ca caw ((X : K⟦X⟧) ^ i * U⁻¹)
  have hTx := head_apply (w := w) H L hwb cb hcutb ((X : K⟦X⟧) ^ i * U⁻¹)
  have hcancel : U * ((X : K⟦X⟧) ^ i * U⁻¹) = (X : K⟦X⟧) ^ i := by
    calc U * ((X : K⟦X⟧) ^ i * U⁻¹) = (U * U⁻¹) * (X : K⟦X⟧) ^ i := by ring
      _ = _ := by rw [hUU, one_mul]
  rw [hcancel, mono_eq_coeffVec_X_pow] at hAx hTx
  have hLM : ∀ (c : ℕ) (hwc : c + (w + 1) ≤ m + 1) (j i' : Fin (w + 1)),
      blk (L * mulMat m H) c c (w + 1) j i' =
        (L * mulMat m H) (winEmb c w hwc j) (winEmb c w hwc i') := fun c hwc j i' =>
    blk_apply_win _ hwc j i'
  have hTv : blk (L * mulMat m H) b b (w + 1) *ᵥ mono w i = mono w i := by
    funext j
    rw [mulVec_mono _ hi, hLM b hwb]
    have hci : winEmb b w hwb ⟨i, by omega⟩ ∈ C := hbi
    rw [hL.mul_apply_left]
    by_cases hj : winEmb b w hwb j ∈ C
    · rw [hL.left _ hj _ hci]
      simp only [mono, winEmb, Fin.mk.injEq]
      by_cases hji : (j : ℕ) = i
      · simp [hji]
      · simp [hji]
    · rw [Finset.sum_eq_zero fun l _ => by rw [hL.row_eq_zero _ hj l, zero_mul]]
      have : (j : ℕ) ≠ i := fun h => hj (by
        have : winEmb b w hwb j = winEmb b w hwb ⟨i, by omega⟩ := Fin.ext (by simp [winEmb, h])
        rw [this]; exact hci)
      simp [mono, this]
  rw [hTv] at hTx
  have h1 := hfree x hx0
  rw [hAx, hTx] at h1
  have hUi : ∀ v : Fin (w + 1) → K, mulMat w U *ᵥ (mulMat w U⁻¹ *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← mulMat_mul, hUU, mulMat_one, Matrix.one_mulVec]
  have h2 : blk (L * mulMat m H) a a (w + 1) *ᵥ mono w i = mono w i := by
    have := congrArg (fun v => mulMat w U *ᵥ v) h1
    beta_reduce at this
    rw [hUi, hUi] at this
    exact this
  have hcoord := congrFun h2 ⟨i, by omega⟩
  rw [mulVec_mono _ hi, hLM a hwa] at hcoord
  have hwi : winEmb a w hwa ⟨i, by omega⟩ = (⟨a + i, by omega⟩ : Fin (m + 1)) :=
    Fin.ext (by simp [winEmb])
  rw [hwi, hL.flags_left] at hcoord
  by_contra hnot
  simp [mono, hnot] at hcoord

/-- **An unselected terminal row is an unselected row of the first head.** -/
theorem terminal_row_out_head (hbm : b + w = m) (hH : constantCoeff H ≠ 0)
    (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) (hwa : a + (w + 1) ≤ m + 1)
    (ca : IsCut L a) (caw : IsCut L (a + (w + 1))) (cb : IsCut L b)
    (hfree : ∀ x, rhoRow w (boardW m L H) ⬝ᵥ x = 0 →
      blk (projOp m L H) a a (w + 1) *ᵥ x = blk (projOp m L H) b b (w + 1) *ᵥ x)
    {i : ℕ} (hi : i < w) (hbi : (⟨b + i, by omega⟩ : Fin (m + 1)) ∉ I) :
    (⟨a + i, by omega⟩ : Fin (m + 1)) ∉ I := by
  intro hI
  have hwb : b + (w + 1) ≤ m + 1 := by omega
  obtain ⟨hL', h0', hlast'⟩ := Ribbon.board_antiT hL h0 hlast
  have hU0 : constantCoeff (unitU m L H) = 1 := constantCoeff_unitU L H (hL.row_eq_zero 0 h0)
  have hU : constantCoeff (unitU m L H) ≠ 0 := by rw [hU0]; exact one_ne_zero
  have hV : constantCoeff (H * unitU m L H) ≠ 0 := by
    rw [map_mul, hU0, mul_one]; exact hH
  have hVV : (H * unitU m L H) * (H * unitU m L H)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hV
  have hUU : unitU m L H * (unitU m L H)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hU
  set U := unitU m L H with hUdef
  set V := H * U with hVdef
  set y : Fin (w + 1) → K := coeffVec w ((X : K⟦X⟧) ^ i * V⁻¹) with hy
  have hy0 : rhoRow w (boardW m L H) ⬝ᵥ y = 0 := by
    rw [hy, rhoRow_dot_coeffVec]
    have e1 : boardW m L H * ((X : K⟦X⟧) ^ i * V⁻¹) = (X : K⟦X⟧) ^ i * unitU m (antiT L) H := by
      unfold boardW wOf
      calc H * (unitU m L H * unitU m (antiT L) H) * ((X : K⟦X⟧) ^ i * V⁻¹)
          = (V * V⁻¹) * ((X : K⟦X⟧) ^ i * unitU m (antiT L) H) := by rw [hVdef, hUdef]; ring
        _ = _ := by rw [hVV, one_mul]
    rw [e1, coeff_X_pow_mul', if_pos hi.le]
    have hnm : (⟨w - i, by omega⟩ : Fin (m + 1)) ∉ I.map Fin.revPerm.toEmbedding := by
      rw [Finset.mem_map_equiv]
      intro h
      apply hbi
      convert h using 1
      apply Fin.ext
      simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
      omega
    exact coeff_unitU_of_notMem (antiT L) H (by omega) (by omega)
      (fun l => hL'.row_eq_zero _ hnm l)
  have hcutb : IsCut L (b + (w + 1)) := by
    have : b + (w + 1) = m + 1 := by omega
    rw [this]; exact isCut_top L
  have hAy := head_apply_L (w := w) H L hwa ca caw ((X : K⟦X⟧) ^ i * V⁻¹)
  have hTy := head_apply_L (w := w) H L hwb cb hcutb ((X : K⟦X⟧) ^ i * V⁻¹)
  have hcancel : V * ((X : K⟦X⟧) ^ i * V⁻¹) = (X : K⟦X⟧) ^ i := by
    calc V * ((X : K⟦X⟧) ^ i * V⁻¹) = (V * V⁻¹) * (X : K⟦X⟧) ^ i := by ring
      _ = _ := by rw [hVV, one_mul]
  rw [hcancel, mono_eq_coeffVec_X_pow] at hAy hTy
  have hT0 : blk L b b (w + 1) *ᵥ mono w i = 0 := by
    funext j
    rw [mulVec_mono _ hi.le, blk_apply_win L hwb]
    exact hL.col_eq_zero _ _ hbi
  rw [hT0, Matrix.mulVec_zero] at hTy
  have h1 := hfree y hy0
  rw [hAy, hTy] at h1
  have hUi : ∀ v : Fin (w + 1) → K, mulMat w U *ᵥ (mulMat w U⁻¹ *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← mulMat_mul, hUU, mulMat_one, Matrix.one_mulVec]
  have h2 : blk L a a (w + 1) *ᵥ mono w i = 0 := by
    have := congrArg (fun v => mulMat w U *ᵥ v) h1
    beta_reduce at this
    rw [hUi, Matrix.mulVec_zero] at this
    exact this
  -- the column `a + i` of `L` vanishes on the window, and above it by the cut
  have hcol : ∀ j : Fin (m + 1), (j : ℕ) ≤ a + i → L j ⟨a + i, by omega⟩ = 0 := by
    intro j hj
    by_cases hja : (j : ℕ) < a
    · have := ca j (a + i) hja (by omega)
      have e := Operators.ext_fin L j ⟨a + i, by omega⟩
      rw [← e]; exact this
    · have h := congrFun h2 ⟨(j : ℕ) - a, by omega⟩
      rw [mulVec_mono _ hi.le, blk_apply_win L hwa] at h
      have e1 : winEmb a w hwa ⟨(j : ℕ) - a, by omega⟩ = j := Fin.ext (by simp [winEmb]; omega)
      have e2 : winEmb a w hwa ⟨i, by omega⟩ = (⟨a + i, by omega⟩ : Fin (m + 1)) :=
        Fin.ext (by simp [winEmb])
      rw [e1, e2] at h
      simpa using h
  have hflag := hL.flags_right ⟨a + i, by omega⟩
  rw [if_pos hI, hL.mul_apply_right] at hflag
  have hsum : ∑ c ∈ C, mulMat m H ⟨a + i, by omega⟩ c * L c ⟨a + i, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hci : (c : ℕ) ≤ a + i
    · rw [hcol c hci, mul_zero]
    · rw [mulMat_apply, if_neg hci, zero_mul]
  rw [hsum] at hflag
  exact zero_ne_one hflag

end Terminal

end SkewRestorationClock.Cell
