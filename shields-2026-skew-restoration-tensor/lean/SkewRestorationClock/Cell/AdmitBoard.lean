/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmitBoard.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Cell.FreeStop
import SkewRestorationClock.Operators.EnterHyps

/-!
# `lem:admit-test`, first sentence, on a board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:admit-test`): "The condition `π Δ_+|_{R_0} = 0` implies that the actual terminal
support pair is contained in the initial pair.  [...] At a terminal `Y` seat `i`, `e_i/g ∈ R_0` by
the complementary zero in the opposite output.  The selected inverse gives `T_+(e_i/g) = e_i/g`.
Thus `A_+` fixes it modulo constants.  The image of `A_+` multiplied by `g`, and `g` itself, are
supported on initial `Y`.  At a terminal `1 - X` seat use `e_i/v ∈ R_0` and `T_+(e_i/v) = 0`.  The
kernel of `A_+` multiplied by `v` is supported on initial `1 - X`."

The board is a padded inverse `L` of `M_H` (selection `(C, I)`, `0 ∉ C`, last position `∉ I`) of
span `m = p + w`, with cuts at `w + 1` and at `p`.  `A = B_0`, `T = B_1` are the head blocks of
`projOp m L H` at `0` and `p`, and `W = H U^+ U^-` with `U^- = unitU m (antiT L) H`.

* `admit_board_cols`: if `π (A - T)|_{R_0} = 0` and the column `p + i` is selected, then the column
  `i` is selected or `i = 0`.
* `admit_board_rows`: if `π (A - T)|_{R_0} = 0`, `i < w` and the row `i` is selected, then the row
  `p + i` is selected.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {m : ℕ}

theorem mono_eq_coeffVec_X_pow {w : ℕ} (i : ℕ) :
    coeffVec w ((X : K⟦X⟧) ^ i) = mono w i := by
  ext j
  simp [coeffVec_apply, coeff_X_pow, mono]

theorem mulVec_mono {w : ℕ} (M : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {i : ℕ} (hi : i ≤ w)
    (j : Fin (w + 1)) : (M *ᵥ mono w i) j = M j ⟨i, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, mono, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (w + 1))]
  · simp
  · intro l _ hl
    have : (l : ℕ) ≠ i := fun h => hl (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Field K] in
theorem isCut_top {R : Type*} [Field R] {n : ℕ} (L : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    IsCut L (n + 1) := fun _ _ _ hl => ext_of_ge_right L hl _

theorem isCut_zero (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : IsCut L 0 :=
  fun _ _ hk _ => absurd hk (Nat.not_lt_zero _)

/-- `ρ` of a vector of coefficients: `ρ(f) = [z^w] W f`. -/
theorem rhoRow_dot_coeffVec {w : ℕ} (W f : K⟦X⟧) :
    rhoRow w W ⬝ᵥ coeffVec w f = coeff w (W * f) := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [dotProduct, rhoRow, coeffVec_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun k => coeff k f * coeff (w - k) W) (w + 1)]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The head block applied to `g` is `M_{1/U}` times the block of `L` applied to `H U g`. -/
theorem head_apply_L {w a : ℕ} (H : K⟦X⟧) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (g : K⟦X⟧) :
    blk (projOp m L H) a a (w + 1) *ᵥ coeffVec w g =
      mulMat w (unitU m L H)⁻¹ *ᵥ (blk L a a (w + 1) *ᵥ coeffVec w (H * unitU m L H * g)) := by
  calc blk (projOp m L H) a a (w + 1) *ᵥ coeffVec w g
      = (mulMat w (unitU m L H)⁻¹ * blk L a a (w + 1) * mulMat w (H * unitU m L H)) *ᵥ
          coeffVec w g := by
        unfold projOp; rw [blk_projOpOf L H _ hw hc1 hc2]
    _ = _ := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulMat_mulVec]

theorem coeff_unitU_of_notMem (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧)
    {k : ℕ} (hk : k < m + 1) (hk0 : k ≠ 0)
    (hrow : ∀ l, L ⟨k, hk⟩ l = 0) : coeff k (unitU m L H) = 0 := by
  simp only [unitU, map_sub, coeff_one, hk0, ite_false, zero_sub, neg_eq_zero]
  rw [coeff_ofVec_of_lt _ hk]
  simp [Matrix.mulVec, dotProduct, hrow]

/-- **The head blocks act through the product block `L M_H`**: for a window `a` with the cut
`L_{a+i, k} = 0` for `k ≥ a + w + 1`, and the cuts at `a` and `a + w + 1`, the head block applied
to `g` is `M_{1/U}` times the block of `L M_H` applied to `U g`. -/
theorem head_apply {w a : ℕ} (H : K⟦X⟧) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (g : K⟦X⟧) :
    blk (projOp m L H) a a (w + 1) *ᵥ coeffVec w g =
      mulMat w (unitU m L H)⁻¹ *ᵥ
        (blk (L * mulMat m H) a a (w + 1) *ᵥ coeffVec w (unitU m L H * g)) := by
  have hprod : blk L a a (w + 1) * mulMat w H = blk (L * mulMat m H) a a (w + 1) := by
    symm
    rw [block_mul L (mulMat m H) a a a (w + 1) hw, blk_mulMat_diag H hw]
    intro i j k hk
    rcases hk with hk | hk
    · rw [ext_mulMat (g := H) k (a + j)]
      have : ¬ (a + (j : ℕ) ≤ k ∧ k < m + 1) := by omega
      rw [if_neg this, mul_zero]
    · rw [hc2 (a + i) k (by omega) hk, zero_mul]
  calc blk (projOp m L H) a a (w + 1) *ᵥ coeffVec w g
      = (mulMat w (unitU m L H)⁻¹ * blk L a a (w + 1) * mulMat w (H * unitU m L H)) *ᵥ
          coeffVec w g := by
        unfold projOp; rw [blk_projOpOf L H _ hw hc1 hc2]
    _ = mulMat w (unitU m L H)⁻¹ *ᵥ (blk L a a (w + 1) *ᵥ
          (mulMat w (H * unitU m L H) *ᵥ coeffVec w g)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = mulMat w (unitU m L H)⁻¹ *ᵥ (blk L a a (w + 1) *ᵥ
          (mulMat w H *ᵥ coeffVec w (unitU m L H * g))) := by
        rw [mulMat_mulVec, mulMat_mulVec, mul_assoc]
    _ = _ := by rw [Matrix.mulVec_mulVec (coeffVec w (unitU m L H * g)) (blk L a a (w + 1)), hprod]

section Board

variable {p w : ℕ} {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
  {C I : Finset (Fin (m + 1))}

/-- The series `W = H U^+ U^-` of the board. -/
noncomputable def boardW (m : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) : K⟦X⟧ :=
  wOf H (unitU m L H) (unitU m (antiT L) H)

/-- **The heads `A = B_0^+` and `T = B_1^+`** of the plus reading are the blocks of `projOp m L H`
at `0` and `p`. -/
noncomputable def headA (m w : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K := blk (projOp m L H) 0 0 (w + 1)

/-- The block of `projOp m L H` at `p`. -/
noncomputable def headT (m w p : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K := blk (projOp m L H) p p (w + 1)

/-- **A terminal column seat is an initial column seat** (`lem:admit-test`, `Y` labels). -/
theorem admit_board_cols (hm : p + w = m)
    (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) (c0 : IsCut L (w + 1)) (cp : IsCut L p)
    (hop : ∀ x, rhoRow w (boardW m L H) ⬝ᵥ x = 0 →
      InKe w ((headA m w L H - headT m w p L H) *ᵥ x))
    {i : ℕ} (hi : i ≤ w) (hpi : (⟨p + i, by omega⟩ : Fin (m + 1)) ∈ C) :
    (⟨i, by omega⟩ : Fin (m + 1)) ∈ C ∨ i = 0 := by
  have hw0 : 0 + (w + 1) ≤ m + 1 := by omega
  have hwp : p + (w + 1) ≤ m + 1 := by omega
  obtain ⟨hL', h0', hlast'⟩ := Ribbon.board_antiT hL h0 hlast
  have hU0 : constantCoeff (unitU m L H) = 1 := constantCoeff_unitU L H (hL.row_eq_zero 0 h0)
  have hU : constantCoeff (unitU m L H) ≠ 0 := by rw [hU0]; exact one_ne_zero
  have hUU : unitU m L H * (unitU m L H)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hU
  set U := unitU m L H with hUdef
  set x : Fin (w + 1) → K := coeffVec w ((X : K⟦X⟧) ^ i * U⁻¹) with hx
  -- `x ∈ R_0`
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
      convert hpi using 1
      apply Fin.ext
      simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
      omega
    have := coeff_valueV_of_mem hL' hmem
    simpa [coeffVec] using this
  obtain ⟨c, hc⟩ := hop x hx0
  have hcut1 : IsCut L (0 + (w + 1)) := by simpa using c0
  have hcut2 : IsCut L (p + (w + 1)) := by
    have : p + (w + 1) = m + 1 := by omega
    rw [this]; exact isCut_top L
  have hAx := head_apply (w := w) H L hw0 (isCut_zero L) hcut1 ((X : K⟦X⟧) ^ i * U⁻¹)
  have hTx := head_apply (w := w) H L hwp cp hcut2 ((X : K⟦X⟧) ^ i * U⁻¹)
  have hcancel : U * ((X : K⟦X⟧) ^ i * U⁻¹) = (X : K⟦X⟧) ^ i := by
    calc U * ((X : K⟦X⟧) ^ i * U⁻¹) = (U * U⁻¹) * (X : K⟦X⟧) ^ i := by ring
      _ = _ := by rw [hUU, one_mul]
  rw [hcancel, mono_eq_coeffVec_X_pow] at hAx hTx
  -- the terminal block fixes `e_i`
  have hLM : ∀ (a : ℕ) (hwa : a + (w + 1) ≤ m + 1) (j i' : Fin (w + 1)),
      blk (L * mulMat m H) a a (w + 1) j i' =
        (L * mulMat m H) (winEmb a w hwa j) (winEmb a w hwa i') := fun a hwa j i' =>
    blk_apply_win _ hwa j i'
  have hTv : blk (L * mulMat m H) p p (w + 1) *ᵥ mono w i = mono w i := by
    funext j
    rw [mulVec_mono _ hi, hLM p hwp]
    have hci : winEmb p w hwp ⟨i, by omega⟩ ∈ C := hpi
    rw [hL.mul_apply_left]
    by_cases hj : winEmb p w hwp j ∈ C
    · rw [hL.left _ hj _ hci]
      simp only [mono, winEmb, Fin.mk.injEq]
      by_cases hji : (j : ℕ) = i
      · simp [hji]
      · simp [hji]
    · rw [Finset.sum_eq_zero fun l _ => by rw [hL.row_eq_zero _ hj l, zero_mul]]
      have : (j : ℕ) ≠ i := fun h => hj (by
        have : winEmb p w hwp j = winEmb p w hwp ⟨i, by omega⟩ := Fin.ext (by simp [winEmb, h])
        rw [this]; exact hci)
      simp [mono, this]
  rw [hTv] at hTx
  -- `A x = x + c e`
  have hxM : x = mulMat w U⁻¹ *ᵥ mono w i := by
    rw [hx, ← mono_eq_coeffVec_X_pow, mulMat_mulVec, mul_comm]
  have hAxc : mulMat w U⁻¹ *ᵥ (blk (L * mulMat m H) 0 0 (w + 1) *ᵥ mono w i) =
      mulMat w U⁻¹ *ᵥ mono w i + c • e0 w := by
    have h1 : headA m w L H *ᵥ x - headT m w p L H *ᵥ x = c • e0 w := by
      rw [← Matrix.sub_mulVec]; exact hc
    have h2 : headA m w L H *ᵥ x = headA m w L H *ᵥ x := rfl
    unfold headA headT at h1
    rw [hAx, hTx, ← hxM] at h1
    rw [hxM] at h1
    exact (sub_eq_iff_eq_add.mp h1).trans (add_comm _ _)
  have hUi : mulMat w U *ᵥ (mulMat w U⁻¹ *ᵥ (blk (L * mulMat m H) 0 0 (w + 1) *ᵥ mono w i)) =
      blk (L * mulMat m H) 0 0 (w + 1) *ᵥ mono w i := by
    rw [Matrix.mulVec_mulVec, ← mulMat_mul, hUU, mulMat_one, Matrix.one_mulVec]
  have hUi2 : mulMat w U *ᵥ (mulMat w U⁻¹ *ᵥ mono w i) = mono w i := by
    rw [Matrix.mulVec_mulVec, ← mulMat_mul, hUU, mulMat_one, Matrix.one_mulVec]
  have hv : blk (L * mulMat m H) 0 0 (w + 1) *ᵥ mono w i = mono w i + c • coeffVec w U := by
    rw [← hUi, hAxc, Matrix.mulVec_add, Matrix.mulVec_smul, hUi2, mulMat_mulVec_e0]
  -- the coordinate `i`
  have hcoord := congrFun hv ⟨i, by omega⟩
  rw [mulVec_mono _ hi, hLM 0 hw0] at hcoord
  have hwi : winEmb 0 w hw0 ⟨i, by omega⟩ = (⟨i, by omega⟩ : Fin (m + 1)) :=
    Fin.ext (by simp [winEmb])
  rw [hwi, hL.flags_left] at hcoord
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mono, coeffVec_apply, ite_true] at hcoord
  by_cases hi0 : i = 0
  · exact Or.inr hi0
  · by_contra hnot
    have hnC : (⟨i, by omega⟩ : Fin (m + 1)) ∉ C := fun h => hnot (Or.inl h)
    have hz : coeff i U = 0 :=
      coeff_unitU_of_notMem L H (by omega) hi0 (fun l => hL.row_eq_zero _ hnC l)
    simp only [hnC, ite_false, hz, mul_zero, add_zero] at hcoord
    exact zero_ne_one hcoord

/-- **An initial row seat is a terminal row seat** (`lem:admit-test`, `1 - X` labels): for a
selected row `i < w` of the initial head, the row `p + i` is selected. -/
theorem admit_board_rows (hm : p + w = m) (hH : constantCoeff H ≠ 0)
    (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) (c0 : IsCut L (w + 1)) (cp : IsCut L p)
    (hop : ∀ x, rhoRow w (boardW m L H) ⬝ᵥ x = 0 →
      InKe w ((headA m w L H - headT m w p L H) *ᵥ x))
    {i : ℕ} (hi : i < w) (hI : (⟨i, by omega⟩ : Fin (m + 1)) ∈ I) :
    (⟨p + i, by omega⟩ : Fin (m + 1)) ∈ I := by
  by_contra hnot
  have hw0 : 0 + (w + 1) ≤ m + 1 := by omega
  have hwp : p + (w + 1) ≤ m + 1 := by omega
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
  -- `y ∈ R_0`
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
      apply hnot
      convert h using 1
      apply Fin.ext
      simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
      omega
    exact coeff_unitU_of_notMem (antiT L) H (by omega) (by omega)
      (fun l => hL'.row_eq_zero _ hnm l)
  obtain ⟨c, hc⟩ := hop y hy0
  have hcut1 : IsCut L (0 + (w + 1)) := by simpa using c0
  have hcut2 : IsCut L (p + (w + 1)) := by
    have : p + (w + 1) = m + 1 := by omega
    rw [this]; exact isCut_top L
  have hAy := head_apply_L (w := w) H L hw0 (isCut_zero L) hcut1 ((X : K⟦X⟧) ^ i * V⁻¹)
  have hTy := head_apply_L (w := w) H L hwp cp hcut2 ((X : K⟦X⟧) ^ i * V⁻¹)
  have hcancel : V * ((X : K⟦X⟧) ^ i * V⁻¹) = (X : K⟦X⟧) ^ i := by
    calc V * ((X : K⟦X⟧) ^ i * V⁻¹) = (V * V⁻¹) * (X : K⟦X⟧) ^ i := by ring
      _ = _ := by rw [hVV, one_mul]
  rw [hcancel, mono_eq_coeffVec_X_pow] at hAy hTy
  have hnotp : (⟨p + i, by omega⟩ : Fin (m + 1)) ∉ I := hnot
  have hT0 : blk L p p (w + 1) *ᵥ mono w i = 0 := by
    funext j
    rw [mulVec_mono _ hi.le, blk_apply_win L hwp]
    exact hL.col_eq_zero _ _ hnotp
  rw [hT0, Matrix.mulVec_zero] at hTy
  have hAyc : mulMat w U⁻¹ *ᵥ (blk L 0 0 (w + 1) *ᵥ mono w i) = c • e0 w := by
    have h1 : headA m w L H *ᵥ y - headT m w p L H *ᵥ y = c • e0 w := by
      rw [← Matrix.sub_mulVec]; exact hc
    unfold headA headT at h1
    rw [hAy, hTy, sub_zero] at h1
    exact h1
  have hv : blk L 0 0 (w + 1) *ᵥ mono w i = c • coeffVec w U := by
    have : mulMat w U *ᵥ (mulMat w U⁻¹ *ᵥ (blk L 0 0 (w + 1) *ᵥ mono w i)) =
        blk L 0 0 (w + 1) *ᵥ mono w i := by
      rw [Matrix.mulVec_mulVec, ← mulMat_mul, hUU, mulMat_one, Matrix.one_mulVec]
    rw [← this, hAyc, Matrix.mulVec_smul, mulMat_mulVec_e0]
  -- coordinate `0`
  have hc0 : c = 0 := by
    have h := congrFun hv 0
    rw [mulVec_mono _ hi.le, blk_apply_win L hw0] at h
    have hr : L (winEmb 0 w hw0 0) (winEmb 0 w hw0 ⟨i, by omega⟩) = 0 := by
      have : winEmb 0 w hw0 0 = (0 : Fin (m + 1)) := Fin.ext (by simp [winEmb])
      rw [this]; exact hL.row_eq_zero 0 h0 _
    rw [hr] at h
    simpa [coeffVec_apply, hU0] using h.symm
  subst hc0
  rw [zero_smul] at hv
  -- the column `i` of the initial block vanishes, against `(M L)_{ii} = 1`
  have hcol : ∀ j : Fin (m + 1), (j : ℕ) ≤ i → L j ⟨i, by omega⟩ = 0 := by
    intro j hj
    have h := congrFun hv ⟨j, by omega⟩
    rw [mulVec_mono _ hi.le, blk_apply_win L hw0] at h
    have e1 : winEmb 0 w hw0 ⟨(j : ℕ), by omega⟩ = j := Fin.ext (by simp [winEmb])
    have e2 : winEmb 0 w hw0 ⟨i, by omega⟩ = (⟨i, by omega⟩ : Fin (m + 1)) :=
      Fin.ext (by simp [winEmb])
    rw [e1, e2] at h
    simpa using h
  have hflag := hL.flags_right ⟨i, by omega⟩
  rw [if_pos hI, hL.mul_apply_right] at hflag
  have hsum : ∑ c ∈ C, mulMat m H ⟨i, by omega⟩ c * L c ⟨i, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hci : (c : ℕ) ≤ i
    · rw [hcol c hci, mul_zero]
    · rw [mulMat_apply, if_neg hci, zero_mul]
  rw [hsum] at hflag
  exact zero_ne_one hflag

end Board

end SkewRestorationClock.Cell
