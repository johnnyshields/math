/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.OneOneSplice.Prefix

/-!
# The numerator flags and the normalized cofactor of the combined cap

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-numerator-flags`, `sc:11-normalized-cofactor`), in the proof of `sc:11-two-cap`.  For the
combined prefix cap `K̃` (`prefixCap`) of `K ⋆ B` at the next row `t`, with next strict block `E`
of `B` translated by `b0`:

* the proper matrix of `K̃` is block triangular, so
  `κ_{K̃} = (-1)^{p+k} det T_K det P` (`cornerOf_prefixCap`), with `p = q` the number of
  prefix rows and `P` the leading `q × q` block of `T_B` (`prefixBlock`);
* the numerator is the `00`-splice `K̃ ◁ E`, and its row and column flags, translated by `b0`,
  are `X_K ∪ X_P ∪ (X_E ∖ {t})` and `Y_K ∪ Y_P ∪ Y_E` (`numerator_rows`, `numerator_cols`);
* the block quantity is `β̃ = (-1)^{p+k+1} s_U / (det T_K det P s_E)` with `s_U = s_{K̃ ◁ E}`
  (`betaCap_mul_block`, `betaCap_eq_cofactor`).

Sorry-free.
-/

namespace SkewCoframeRigidity.OneOneSplice

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial
open scoped Polynomial Matrix

variable {a k n : ℕ} {K : RightCap a k} {B : BetaDiagram (n + 1)}

/-- The leading `q × q` block `P` of the proper matrix of `B`: the prefix rows against the
prefix columns. -/
noncomputable def prefixBlock (B : BetaDiagram (n + 1)) (q : ℕ) (hq : q ≤ n) :
    Matrix (Fin q) (Fin q) CohField :=
  Matrix.of fun i j => properMatrixOf cohLetters B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

section Det

variable (hB : B.row 0 = a) (hBn : IsNorm B)
include hB hBn

/-- **The proper matrix of a combined cap is block triangular**: `det T_{K̃} = det T_K · det P`.
The entries of the first `k` rows and columns are those of `T_K`, the entries below them in
the cap columns vanish, and the last `q` rows and columns are those of `P`. -/
theorem properDet_of_matches {q t : ℕ} (hq : q ≤ n) {Kt : BetaDiagram (k + q + 1)}
    (hm : CapMatches (splice K B hB) (by omega : k + q ≤ k + n) (t : ℤ) Kt) :
    (properMatrixOf cohLetters Kt).det =
      (properMatrixOf cohLetters K.diagram).det * (prefixBlock B q hq).det := by
  classical
  have hDn := splice_norm K hB hBn
  set M := properMatrixOf cohLetters Kt with hM
  have htl : ∀ (i j : Fin k), M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      properMatrixOf cohLetters K.diagram i j := by
    intro i j
    rw [hM, capMatches_properMatrix hDn hm, K.properMatrixOf_diagram]
    simp only [properMatrixOf, Matrix.of_apply]
    rw [splice_row_cap K hB _ (by simp only [Fin.val_succ]; omega),
      splice_col_cap K hB _ (by simp only [Fin.val_castSucc]; omega)]
    rfl
  have hbl : ∀ (i : Fin q) (j : Fin k),
      M ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
    intro i j
    rw [hM, capMatches_properMatrix hDn hm]
    simp only [properMatrixOf, Matrix.of_apply]
    rw [splice_row_B K hB _ (by simp only [Fin.val_succ]; omega),
      splice_col_cap K hB _ (by simp only [Fin.val_castSucc]; omega)]
    apply letterOf_neg_eq
    have h1 := row_lt_of_pos hB (i := ⟨(⟨k + i.val, by omega⟩ : Fin (k + n)).succ.val - k,
      by simp only [Fin.val_succ]; omega⟩) (by simp only [Fin.val_succ]; omega)
    have h2 := K.col_ge ⟨(⟨j.val, by omega⟩ : Fin (k + n)).castSucc.val, by
      simp only [Fin.val_castSucc]; omega⟩
    omega
  have hbr : ∀ (i j : Fin q), M ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩ =
      prefixBlock B q hq i j := by
    intro i j
    rw [hM, capMatches_properMatrix hDn hm]
    simp only [properMatrixOf, Matrix.of_apply, prefixBlock]
    rw [splice_row_B K hB _ (by simp only [Fin.val_succ]; omega),
      splice_col_B K hB _ (by simp only [Fin.val_castSucc]; omega)]
    refine congrArg₂ (fun x y => letterOf cohLetters (x - y)) (congrArg B.row ?_)
      (congrArg B.col ?_) <;> exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have : M.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (properMatrixOf cohLetters K.diagram)
        (Matrix.of fun (i : Fin k) (j : Fin q) => M ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩) 0
        (prefixBlock B q hq) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · exact htl i j
    · rfl
    · exact hbl i j
    · exact hbr i j
  rw [this, Matrix.det_fromBlocks_zero₂₁]

/-- **The signed proper corner of the combined cap**:
`κ_{K̃} = (-1)^{k+q} det T_K det P`. -/
theorem cornerOf_prefixCap {q t : ℕ} (hq : q ≤ n) {Kt : BetaDiagram (k + q + 1)}
    (hm : CapMatches (splice K B hB) (by omega : k + q ≤ k + n) (t : ℤ) Kt) :
    cornerOf cohLetters Kt =
      (-1) ^ (k + q) * (properMatrixOf cohLetters K.diagram).det * (prefixBlock B q hq).det := by
  unfold cornerOf
  rw [properDet_of_matches hB hBn hq hm]
  ring

end Det

section Block

variable (hB : B.row 0 = a) (hBn : IsNorm B)

/-- A strict block of `B` is a strict block of `K ⋆ B` further down. -/
theorem blockRel_splice {q m0 : ℕ} {E : BetaDiagram (m0 + 1)} {b0 : ℤ}
    (hrel : BlockRel B q m0 E b0) : BlockRel (splice K B hB) (k + q) m0 E b0 := by
  have hr := hrel.hr
  refine ⟨by omega, fun i => ?_, fun i => ?_⟩
  · rw [hrel.row i, splice_row_B K hB _ (by simp only; omega)]
    exact congrArg B.row (Fin.ext (by simp only; omega))
  · rw [hrel.col i, splice_col_B K hB _ (by simp only; omega)]
    exact congrArg B.col (Fin.ext (by simp only; omega))

include hBn in
/-- **The block quantity of the combined cap is the numerator over the denominator.**
`β̃ · (κ_{K̃} s_E) = -s_{K̃ ◁ E}`, the `00`-splice of the combined cap onto the next strict block
`E` of `B`. -/
theorem betaCap_mul_block {q m0 : ℕ} {b0 : ℤ} {t : ℕ} (hqn : q < n) (hBc : B.Connected)
    (hcut : CutAt B q) (ht : B.row ⟨q + 1, by omega⟩ = t) {E : BetaDiagram (m0 + 1)}
    (hEn : IsNorm E) (hEc : E.Connected) (hrel : BlockRel B q m0 E b0)
    (hcr : CutAt B (q + m0 + 1)) :
    betaCap (leftCoframe (prefixCap hB (K := K) hqn hcut ht)) K.terminal.toNat t q B *
        (cornerOf cohLetters (prefixCap hB (K := K) hqn hcut ht) * schurOf cohLetters E) =
      -schurOf cohLetters (SkewCoframeRigidity.splice (prefixCap hB (K := K) hqn hcut ht) E
        (prefixCap_isNorm hB hqn hcut ht) hEn) := by
  have hKn := prefixCap_isNorm hB (K := K) hqn hcut ht
  have hKc := prefixCap_connected hB (K := K) hqn hcut ht hBc
  have hm := prefixCap_matches hB (K := K) hqn hcut ht
  have hrel' := blockRel_splice (K := K) hB hrel
  have hcq' := (cutAt_splice_iff (K := K) hB q).2 hcut
  have hcr' : CutAt (splice K B hB) (k + q + m0 + 1) := by
    have := (cutAt_splice_iff (K := K) hB (q + m0 + 1)).2 hcr
    rwa [show k + (q + m0 + 1) = k + q + m0 + 1 by omega] at this
  have ht' : (splice K B hB).row ⟨k + q + 1, by omega⟩ = t := by
    rw [splice_row_next K hB q hqn]; exact ht
  have h := betaOf_block hKc hKn (splice_connected K hB hBc) (splice_norm K hB hBn) hm hEn hEc
    hrel' hcq' hcr' ht'
  unfold betaOf at h
  rw [mid_splice K hB hBn hBc, span_splice K hB hBn] at h
  exact h

include hBn in
/-- **The normalized cofactor** (`sc:11-normalized-cofactor`): with `p = q` prefix rows,
`β̃ = (-1)^{p+k+1} s_U / (det T_K det P s_E)`, where `U = K̃ ◁ E` is the numerator. -/
theorem betaCap_eq_cofactor {q m0 : ℕ} {b0 : ℤ} {t : ℕ} (hqn : q < n) (hBc : B.Connected)
    (hcut : CutAt B q) (ht : B.row ⟨q + 1, by omega⟩ = t) {E : BetaDiagram (m0 + 1)}
    (hEn : IsNorm E) (hEc : E.Connected) (hrel : BlockRel B q m0 E b0)
    (hcr : CutAt B (q + m0 + 1)) :
    betaCap (leftCoframe (prefixCap hB (K := K) hqn hcut ht)) K.terminal.toNat t q B =
      (-1) ^ (q + k + 1) *
        schurOf cohLetters (SkewCoframeRigidity.splice (prefixCap hB (K := K) hqn hcut ht) E
          (prefixCap_isNorm hB hqn hcut ht) hEn) /
        ((properMatrixOf cohLetters K.diagram).det * (prefixBlock B q hqn.le).det *
          schurOf cohLetters E) := by
  have h := betaCap_mul_block (K := K) hB hBn hqn hBc hcut ht hEn hEc hrel hcr
  have hm := prefixCap_matches hB (K := K) hqn hcut ht
  have hKc := prefixCap_connected hB (K := K) hqn hcut ht hBc
  rw [cornerOf_prefixCap hB hBn hqn.le hm] at h
  have hdet : (properMatrixOf cohLetters (prefixCap hB (K := K) hqn hcut ht)).det ≠ 0 :=
    properDet_cohLetters_ne_zero hKc
  rw [properDet_of_matches hB hBn hqn.le hm] at hdet
  have hTK := left_ne_zero_of_mul hdet
  have hP := right_ne_zero_of_mul hdet
  have hs := schurOf_cohLetters_ne_zero E
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hTK hP) hs)]
  have e1 : ((-1 : CohField) ^ (q + k + 1)) = -((-1) ^ (k + q)) := by
    rw [show q + k + 1 = (k + q) + 1 by omega, pow_succ]; ring
  have hε : ((-1 : CohField) ^ (k + q)) * (-1) ^ (k + q) = 1 := by
    rw [← mul_pow]; simp
  rw [e1]
  generalize betaCap (leftCoframe (prefixCap hB (K := K) hqn hcut ht)) K.terminal.toNat t q B = β
    at h ⊢
  linear_combination ((-1 : CohField) ^ (k + q)) * h -
    (β * ((properMatrixOf cohLetters K.diagram).det * (prefixBlock B q hqn.le).det *
      schurOf cohLetters E)) * hε

end Block

/-- The top row of the block translated by `b0` is the next row `t`. -/
theorem blockRel_row_zero {n : ℕ} {B : BetaDiagram (n + 1)} {q m0 t : ℕ} (hqn : q < n) {E : BetaDiagram (m0 + 1)} {b0 : ℤ}
    (hrel : BlockRel B q m0 E b0) (ht : B.row ⟨q + 1, by omega⟩ = t) : E.row 0 + b0 = t := by
  have := hrel.row 0
  rw [← ht]
  rw [this]
  rfl

section Flags

variable (hB : B.row 0 = a) (hBn : IsNorm B)

/-- **The rows of the numerator** (`sc:11-numerator-flags`): translated by `b0`, the row flags of
`K̃ ◁ E` are `X_K ∪ X_P ∪ (X_E ∖ {t})`: the cap rows, the first `q` proper rows of `B`, and the
rows of the next strict block below its top row `t`. -/
theorem numerator_rows {q m0 : ℕ} {b0 : ℤ} {t : ℕ} (hqn : q < n)
    (hcut : CutAt B q) (ht : B.row ⟨q + 1, by omega⟩ = t) {E : BetaDiagram (m0 + 1)}
    (hEn : IsNorm E) (hrel : BlockRel B q m0 E b0) :
    (fun x => x + b0) ''
        Set.range (SkewCoframeRigidity.splice (prefixCap hB (K := K) hqn hcut ht) E
          (prefixCap_isNorm hB hqn hcut ht) hEn).row =
      Set.range K.row ∪ Set.range (fun i : Fin q => B.row ⟨i.val + 1, by omega⟩) ∪
        Set.range (fun j : Fin m0 => E.row j.succ + b0) := by
  have hEt := blockRel_row_zero hqn hrel ht
  have top : ∀ i : Fin (k + q + m0 + 1), ∀ h : i.val < k + q + 1,
      (SkewCoframeRigidity.splice (prefixCap hB (K := K) hqn hcut ht) E
        (prefixCap_isNorm hB hqn hcut ht) hEn).row i + b0 =
        (splice K B hB).row ⟨i.val, by omega⟩ := by
    intro i h
    change SkewCoframeRigidity.spliceRow _ E i + b0 = _
    rw [SkewCoframeRigidity.spliceRow_top _ E i h]
    simp only [prefixCap, capOf_row]
    have : E.row 0 + ((splice K B hB).row (Fin.castLE (by omega) ⟨i.val, h⟩) - t) + b0 =
        (splice K B hB).row (Fin.castLE (by omega) ⟨i.val, h⟩) := by omega
    rw [this]
    rfl
  ext z
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    show (SkewCoframeRigidity.splice _ E _ hEn).row i + b0 ∈ _
    by_cases h1 : i.val < k + q + 1
    · rw [top i h1]
      by_cases h2 : i.val < k + 1
      · left; left
        rw [splice_row_cap K hB _ h2]
        exact ⟨_, rfl⟩
      · left; right
        rw [splice_row_B K hB _ (by simp only; omega)]
        exact ⟨⟨i.val - k - 1, by omega⟩, congrArg B.row (Fin.ext (by simp only; omega))⟩
    · right
      change SkewCoframeRigidity.spliceRow _ E i + b0 ∈ _
      rw [SkewCoframeRigidity.spliceRow_bot _ E i h1]
      exact ⟨⟨i.val - (k + q) - 1, by omega⟩,
        congrArg (fun x => x + b0) (congrArg E.row (Fin.ext (by simp only [Fin.val_succ]; omega)))⟩
  · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · refine ⟨_, ⟨⟨i.val, by omega⟩, rfl⟩, ?_⟩
      show (SkewCoframeRigidity.splice _ E _ hEn).row ⟨i.val, by omega⟩ + b0 = K.row i
      rw [top ⟨i.val, by omega⟩ (by simp only; omega),
        splice_row_cap K hB _ (by simp only; omega)]
    · refine ⟨_, ⟨⟨k + 1 + i.val, by omega⟩, rfl⟩, ?_⟩
      show (SkewCoframeRigidity.splice _ E _ hEn).row ⟨k + 1 + i.val, by omega⟩ + b0 = _
      rw [top ⟨k + 1 + i.val, by omega⟩ (by simp only; omega),
        splice_row_B K hB _ (by simp only; omega)]
      exact congrArg B.row (Fin.ext (by simp only; omega))
    · refine ⟨_, ⟨⟨k + q + 1 + j.val, by omega⟩, rfl⟩, ?_⟩
      show SkewCoframeRigidity.spliceRow _ E ⟨k + q + 1 + j.val, by omega⟩ + b0 = _
      rw [SkewCoframeRigidity.spliceRow_bot _ E _ (by simp only; omega)]
      exact congrArg (fun x => x + b0) (congrArg E.row (Fin.ext (by simp only [Fin.val_succ]; omega)))

/-- **The columns of the numerator** (`sc:11-numerator-flags`): translated by `b0`, the column flags
of `K̃ ◁ E` are `Y_K ∪ Y_P ∪ Y_E`: the cap columns, the first `q` proper columns of `B`, and the
columns of the next strict block. -/
theorem numerator_cols {q m0 : ℕ} {b0 : ℤ} {t : ℕ} (hqn : q < n)
    (hcut : CutAt B q) (ht : B.row ⟨q + 1, by omega⟩ = t) {E : BetaDiagram (m0 + 1)}
    (hEn : IsNorm E) (hrel : BlockRel B q m0 E b0) :
    (fun x => x + b0) ''
        Set.range (SkewCoframeRigidity.splice (prefixCap hB (K := K) hqn hcut ht) E
          (prefixCap_isNorm hB hqn hcut ht) hEn).col =
      Set.range K.col ∪ Set.range (fun j : Fin q => B.col ⟨j.val, by omega⟩) ∪
        Set.range (fun i : Fin (m0 + 1) => E.col i + b0) := by
  have hEt := blockRel_row_zero hqn hrel ht
  have top : ∀ i : Fin (k + q + m0 + 1), ∀ h : i.val < k + q,
      (SkewCoframeRigidity.splice (prefixCap hB (K := K) hqn hcut ht) E
        (prefixCap_isNorm hB hqn hcut ht) hEn).col i + b0 =
        (splice K B hB).col ⟨i.val, by omega⟩ := by
    intro i h
    change SkewCoframeRigidity.spliceCol _ E i + b0 = _
    rw [SkewCoframeRigidity.spliceCol_top _ E i h]
    simp only [prefixCap]
    rw [capOf_col_of_lt _ _ _ _ _ _ ⟨i.val, by omega⟩ h]
    show E.row 0 + ((splice K B hB).col ⟨i.val, by omega⟩ - t) + b0 =
      (splice K B hB).col ⟨i.val, by omega⟩
    omega
  ext z
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    show (SkewCoframeRigidity.splice _ E _ hEn).col i + b0 ∈ _
    by_cases h1 : i.val < k + q
    · rw [top i h1]
      by_cases h2 : i.val < k
      · left; left
        rw [splice_col_cap K hB _ h2]
        exact ⟨_, rfl⟩
      · left; right
        rw [splice_col_B K hB _ (by simp only; omega)]
        exact ⟨⟨i.val - k, by omega⟩, rfl⟩
    · right
      change SkewCoframeRigidity.spliceCol _ E i + b0 ∈ _
      rw [SkewCoframeRigidity.spliceCol_bot _ E i h1]
      exact ⟨⟨i.val - (k + q), by omega⟩, rfl⟩
  · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · refine ⟨_, ⟨⟨i.val, by omega⟩, rfl⟩, ?_⟩
      show (SkewCoframeRigidity.splice _ E _ hEn).col ⟨i.val, by omega⟩ + b0 = K.col i
      rw [top ⟨i.val, by omega⟩ (by simp only; omega),
        splice_col_cap K hB _ (by simp only; omega)]
    · refine ⟨_, ⟨⟨k + i.val, by omega⟩, rfl⟩, ?_⟩
      show (SkewCoframeRigidity.splice _ E _ hEn).col ⟨k + i.val, by omega⟩ + b0 = _
      rw [top ⟨k + i.val, by omega⟩ (by simp only; omega),
        splice_col_B K hB _ (by simp only; omega)]
      exact congrArg B.col (Fin.ext (by simp only; omega))
    · refine ⟨_, ⟨⟨k + q + j.val, by omega⟩, rfl⟩, ?_⟩
      show SkewCoframeRigidity.spliceCol _ E ⟨k + q + j.val, by omega⟩ + b0 = _
      rw [SkewCoframeRigidity.spliceCol_bot _ E _ (by simp only; omega)]
      exact congrArg (fun x => x + b0) (congrArg E.col (Fin.ext (by simp only; omega)))

end Flags

section Response

/-- The series with the prescribed coefficients `u j` at the column positions of `B`. -/
noncomputable def colSeries (B : BetaDiagram (n + 1)) (u : Fin n → CohField) :
    PowerSeries CohField :=
  PowerSeries.mk fun s => ∑ j, if colPos B j = s then u j else 0

theorem coeff_colSeries (B : BetaDiagram (n + 1)) (u : Fin n → CohField) (j : Fin n) :
    PowerSeries.coeff (colPos B j) (colSeries B u) = u j := by
  classical
  unfold colSeries
  rw [PowerSeries.coeff_mk, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [if_neg (fun he => hi (colPos_injective B he))]
  · simp

theorem suppCols_colSeries (B : BetaDiagram (n + 1)) (u : Fin n → CohField) :
    SuppCols B (fun _ => True) (colSeries B u) := by
  intro s hs
  unfold colSeries
  rw [PowerSeries.coeff_mk]
  exact Finset.sum_eq_zero fun j _ => by rw [if_neg (hs j trivial)]

/-- **The response of the coframe to the right-hand side at one row** (`U_{B,t}`): the series
`-∑_j (T_B⁻¹)_{j, i₀} z^{y_j}` supported on the proper columns, the derivative of `G_B` in the
entry of the right-hand side at the row index `i₀`. -/
noncomputable def rhsResponse (B : BetaDiagram (n + 1)) (i₀ : Fin n) : PowerSeries CohField :=
  colSeries B fun j => -((properMatrixOf cohLetters B)⁻¹ j i₀)

/-- The row equations of the response: `[z^{x_i}] H U_{B,t} = -δ_{i, i₀}`. -/
theorem coeff_rowPos_rhsResponse (hBc : B.Connected) (i₀ i : Fin n) :
    PowerSeries.coeff (rowPos B i) (letterSeries * rhsResponse B i₀) =
      -(if i = i₀ then 1 else 0) := by
  classical
  unfold rhsResponse
  rw [coeff_rowPos_supp B (suppCols_colSeries B _)]
  have hu : (fun j => PowerSeries.coeff (colPos B j)
      (colSeries B fun j => -((properMatrixOf cohLetters B)⁻¹ j i₀))) =
      fun j => -((properMatrixOf cohLetters B)⁻¹ j i₀) := funext fun j =>
    coeff_colSeries B _ j
  rw [hu]
  have hT : IsUnit (properMatrixOf cohLetters B).det :=
    isUnit_iff_ne_zero.2 (properDet_cohLetters_ne_zero hBc)
  have : (properMatrixOf cohLetters B) *ᵥ (fun j => -((properMatrixOf cohLetters B)⁻¹ j i₀)) =
      -(fun i => if i = i₀ then (1 : CohField) else 0) := by
    funext i
    have h1 : ((properMatrixOf cohLetters B) * (properMatrixOf cohLetters B)⁻¹) i i₀ =
        if i = i₀ then 1 else 0 := by
      rw [Matrix.mul_nonsing_inv _ hT, Matrix.one_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [← Matrix.mul_apply, h1]
  rw [this]
  rfl

end Response

section ResponseBeta

variable (hB : B.row 0 = a) (hBn : IsNorm B)
include hB hBn

/-- **The paper's block quantity equals the response read through `W_K`**, for any cap `Kt`
that is the prefix of `K ⋆ B`:
`[z^e] H W_K U_{B,t} = β̃`, where `U_{B,t}` is the response of the coframe to the right-hand side
at the row `t`.  Together with `betaCap_eq_cofactor` this is the displayed identity of
`sc:11-normalized-cofactor`,
`[z^{m_2}] H W_2 U_{B,t} = (-1)^{p+k+1} s_U / (det T_K det P s_E)`. -/
theorem coeff_W_rhsResponse_of_matches {q t : ℕ} (hqn : q < n) (hBc : B.Connected)
    (hcut : CutAt B q) (ht : B.row ⟨q + 1, by omega⟩ = t) {Kt : BetaDiagram (k + q + 1)}
    (hKc : Kt.Connected)
    (hm : CapMatches (splice K B hB) (by omega : k + q ≤ k + n) (t : ℤ) Kt) :
    PowerSeries.coeff K.terminal.toNat (letterSeries * (K.W : PowerSeries CohField) *
        rhsResponse B ⟨q, hqn⟩) =
      betaCap (leftCoframe Kt) K.terminal.toNat t q B := by
  set U := rhsResponse B ⟨q, hqn⟩ with hU
  rw [coeff_W_series hB hBn hqn.le hKc hm U]
  have hzero : ∑ i : Fin q, leftVecOf cohLetters Kt
      ⟨k + i.val, by omega⟩ * PowerSeries.coeff (rowPos B ⟨i.val, by omega⟩)
        (letterSeries * U) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hU, coeff_rowPos_rhsResponse hBc, if_neg (fun h => by
      have := congrArg Fin.val h
      simp only at this
      have := i.2
      omega)]
    simp
  rw [hzero, sub_zero]
  unfold betaCap
  congr 2
  -- both series on the columns beyond the prefix solve the same equations
  have hUs : SuppCols B (fun _ => True) U := suppCols_colSeries B _
  have hDs := suppCols_dCoframe t B
  have hMU := suppCols_sub_mask (D := B) q n hUs (fun j hj => by omega)
  have hMD := suppCols_sub_mask (D := B) q n hDs (fun j hj => by omega)
  have hrowU : ∀ i : Fin n, q ≤ i.val →
      PowerSeries.coeff (rowPos B i) (letterSeries * (U - maskCols B (fun j => j.val < q) U)) =
        -(if i = ⟨q, hqn⟩ then 1 else 0) := by
    intro i hi
    have hpre : PowerSeries.coeff (rowPos B i) (letterSeries *
        maskCols B (fun j => j.val < q) U) = 0 := by
      rw [coeff_rowPos_supp B ((suppCols_maskCols B _ _).mono fun _ _ => trivial)]
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.val < q
      · rw [lowerZero_of_cutAt hcut i j hi hj, zero_mul]
      · rw [(suppCols_maskCols B (fun j => j.val < q) _).apply_not hj, mul_zero]
    rw [mul_sub, map_sub, hpre, sub_zero, hU, coeff_rowPos_rhsResponse hBc]
  have heq : U - maskCols B (fun j => j.val < q) U =
      dCoframe t B - maskCols B (fun j => j.val < q) (dCoframe t B) := by
    refine sub_eq_zero.1 (trail_inj_series hBc hcut (U := (U - maskCols B (fun j => j.val < q) U) -
      (dCoframe t B - maskCols B (fun j => j.val < q) (dCoframe t B))) ?_ ?_)
    · intro s hs
      rw [map_sub, hMU.mono (fun j hj => hj.1) s hs, hMD.mono (fun j hj => hj.1) s hs, sub_zero]
    · intro i hi
      rw [mul_sub, map_sub, hrowU i hi, mid_rows hBc hcut t i hi]
      by_cases hiq : i = ⟨q, hqn⟩
      · have hrq := rowPos_eq_of_row hBn hqn ht
        have : rowPos B i = t := by rw [hiq]; exact hrq
        rw [if_pos hiq, if_pos (by omega), this, Nat.sub_self, coframe_coeff_zero]
        ring
      · have hlt := rowPos_lt_of_lt hBn hqn ht i (by
          have : i.val ≠ q := fun h => hiq (Fin.ext h)
          omega)
        rw [if_neg hiq, if_neg (not_le.2 hlt)]
        ring
  rw [heq]

/-- **The paper's block quantity equals the response read through `W_K`** for the combined cap
`K̃ = prefixCap`: `[z^e] H W_K U_{B,t} = β̃`. -/
theorem coeff_W_rhsResponse {q t : ℕ} (hqn : q < n) (hBc : B.Connected) (hcut : CutAt B q)
    (ht : B.row ⟨q + 1, by omega⟩ = t) :
    PowerSeries.coeff K.terminal.toNat (letterSeries * (K.W : PowerSeries CohField) *
        rhsResponse B ⟨q, hqn⟩) =
      betaCap (leftCoframe (prefixCap hB (K := K) hqn hcut ht)) K.terminal.toNat t q B :=
  coeff_W_rhsResponse_of_matches hB hBn hqn hBc hcut ht
    (prefixCap_connected hB (K := K) hqn hcut ht hBc) (prefixCap_matches hB (K := K) hqn hcut ht)

/-- **The normalized cofactor, as displayed** (`sc:11-normalized-cofactor`): with `p = q` prefix
rows, the cap `K = K₂`, the response `U_{B,t}` of the coframe to the right-hand side at the row
`t`, the next strict block `E` of `B`, and the numerator `U = K̃ ◁ E`,
`[z^{m_2}] H W_2 U_{B,t} = (-1)^{p+k+1} s_U / (det T_{K_2} det P s_E)`. -/
theorem normalized_cofactor {q m0 : ℕ} {b0 : ℤ} {t : ℕ} (hqn : q < n) (hBc : B.Connected)
    (hcut : CutAt B q) (ht : B.row ⟨q + 1, by omega⟩ = t) {E : BetaDiagram (m0 + 1)}
    (hEn : IsNorm E) (hEc : E.Connected) (hrel : BlockRel B q m0 E b0)
    (hcr : CutAt B (q + m0 + 1)) :
    PowerSeries.coeff K.terminal.toNat (letterSeries * (K.W : PowerSeries CohField) *
        rhsResponse B ⟨q, hqn⟩) =
      (-1) ^ (q + k + 1) *
        schurOf cohLetters (SkewCoframeRigidity.splice (prefixCap hB (K := K) hqn hcut ht) E
          (prefixCap_isNorm hB hqn hcut ht) hEn) /
        ((properMatrixOf cohLetters K.diagram).det * (prefixBlock B q hqn.le).det *
          schurOf cohLetters E) := by
  rw [coeff_W_rhsResponse hB hBn hqn hBc hcut ht]
  exact betaCap_eq_cofactor hB hBn hqn hBc hcut ht hEn hEc hrel hcr

end ResponseBeta

end SkewCoframeRigidity.OneOneSplice
